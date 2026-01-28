#!/usr/bin/env python3
"""
Polymarket Market Analyzer v2.0
================================
Расширенный инструмент для сбора и анализа данных hourly рынков.

НОВЫЕ ФУНКЦИИ v2.0:
- PONR (Point of No Return) - определение точки невозврата
- Reversal tracking - статистика разворотов из dust
- Momentum/Velocity - скорость изменения цен
- Streak tracking - серии UP/DOWN часов
- Correlation matrix - корреляции между монетами
- Hour outcomes - результаты прошлых часов
- Dust conversion rate - конверсия dust в победителя
- Price extremes - мин/макс за час
- Extended dust levels (<1%, <2%, <3%, <5%, <10%, <15%, <20%)

Запуск:
    python market_analyzer_v2.py              # Сбор данных + UI
    python market_analyzer_v2.py --no-ui      # Только сбор (для сервера)
    python market_analyzer_v2.py --stats-only # Только показ статистики из файла
"""

import os
import sys
import json
import time
import signal
import argparse
import requests
from datetime import datetime, timezone, timedelta
from zoneinfo import ZoneInfo
from typing import Dict, List, Optional, Tuple, Any
from dataclasses import dataclass, field, asdict
from collections import defaultdict, deque
from pathlib import Path
import statistics
import math

# Конфигурация
ET = ZoneInfo("America/New_York")
GAMMA_HOST = "https://gamma-api.polymarket.com"
CLOB_HOST = "https://clob.polymarket.com"
HTTP_TIMEOUT = 10

# Rate limiting
API_REQUEST_DELAY = 0.3
PRICE_UPDATE_INTERVAL = 3

COINS = {
    "Bitcoin": "bitcoin",
    "Ethereum": "ethereum",
    "Solana": "solana",
    "XRP": "xrp",
}

MONTHS = [
    "january", "february", "march", "april", "may", "june",
    "july", "august", "september", "october", "november", "december"
]

# Временные интервалы для анализа (минуты с начала часа)
TIME_BUCKETS = [
    (0, 10, "0-10 мин"),
    (10, 20, "10-20 мин"),
    (20, 30, "20-30 мин"),
    (30, 40, "30-40 мин"),
    (40, 50, "40-50 мин"),
    (50, 60, "50-60 мин"),
]

# Расширенные уровни dust
DUST_LEVELS = [0.01, 0.02, 0.03, 0.05, 0.10, 0.15, 0.20]

# PONR пороги (цена для определения "точки невозврата")
PONR_THRESHOLDS = [0.70, 0.75, 0.80, 0.85, 0.90, 0.95]


# ANSI цвета
class Colors:
    RESET = "\033[0m"
    BOLD = "\033[1m"
    DIM = "\033[2m"
    UNDERLINE = "\033[4m"
    RED = "\033[31m"
    GREEN = "\033[32m"
    YELLOW = "\033[33m"
    BLUE = "\033[34m"
    CYAN = "\033[36m"
    WHITE = "\033[37m"
    BRIGHT_RED = "\033[91m"
    BRIGHT_GREEN = "\033[92m"
    BRIGHT_YELLOW = "\033[93m"
    BRIGHT_CYAN = "\033[96m"
    MAGENTA = "\033[35m"
    BRIGHT_MAGENTA = "\033[95m"


@dataclass
class PriceRecord:
    """Расширенная запись о ценах."""
    timestamp: float
    coin: str
    minutes_since_start: float
    yes_price: float
    no_price: float
    yes_bid: Optional[float]
    yes_ask: Optional[float]
    no_bid: Optional[float]
    no_ask: Optional[float]
    spread: float
    hour_id: str
    
    # Новые поля v2.0
    price_velocity: float = 0.0  # Скорость изменения цены (за последние 30 сек)
    momentum: float = 0.0  # Направление тренда (-1 to 1)
    yes_min_so_far: float = 1.0  # Минимум YES за этот час
    yes_max_so_far: float = 0.0  # Максимум YES за этот час
    no_min_so_far: float = 1.0  # Минимум NO за этот час
    no_max_so_far: float = 0.0  # Максимум NO за этот час
    dominant_side: str = "NONE"  # UP, DOWN, или NONE


@dataclass 
class HourOutcome:
    """Результат часа."""
    hour_id: str
    coin: str
    winner: str  # "UP" или "DOWN"
    final_yes_price: float
    final_no_price: float
    yes_min: float
    yes_max: float
    no_min: float
    no_max: float
    had_dust_yes: bool  # Был ли YES < 10%
    had_dust_no: bool   # Был ли NO < 10%
    dust_converted: bool  # Выиграла ли сторона, которая была в dust
    ponr_time: Optional[float]  # Время когда достигли PONR (мин с начала)
    ponr_price: Optional[float]  # Цена при достижении PONR


@dataclass
class PONRStats:
    """Статистика Point of No Return."""
    threshold: float  # Порог (0.70, 0.75, etc.)
    
    # Сколько раз достигли этого порога
    times_reached: int = 0
    
    # Сколько раз после достижения порога сторона выиграла
    times_held: int = 0
    
    # Сколько раз был reversal после достижения порога
    times_reversed: int = 0
    
    # Среднее время (мин) когда достигается порог
    avg_time_reached: float = 0.0
    time_reached_samples: List[float] = field(default_factory=list)
    
    @property
    def hold_rate(self) -> float:
        """Вероятность что после достижения порога сторона выиграет."""
        if self.times_reached == 0:
            return 0.0
        return self.times_held / self.times_reached * 100
    
    @property 
    def reversal_rate(self) -> float:
        """Вероятность разворота после достижения порога."""
        if self.times_reached == 0:
            return 0.0
        return self.times_reversed / self.times_reached * 100


@dataclass
class ReversalStats:
    """Статистика разворотов из dust."""
    dust_threshold: float  # Порог dust (0.10, 0.05, etc.)
    
    # Сколько раз цена падала до dust
    times_in_dust: int = 0
    
    # Сколько раз dust сторона в итоге выиграла
    times_dust_won: int = 0
    
    # Времена когда dust конвертировался (мин с начала часа)
    conversion_times: List[float] = field(default_factory=list)
    
    @property
    def conversion_rate(self) -> float:
        """Вероятность что dust сторона выиграет."""
        if self.times_in_dust == 0:
            return 0.0
        return self.times_dust_won / self.times_in_dust * 100


@dataclass
class BucketStats:
    """Расширенная статистика для временного интервала."""
    bucket_name: str
    count: int = 0
    yes_prices: List[float] = field(default_factory=list)
    no_prices: List[float] = field(default_factory=list)
    spreads: List[float] = field(default_factory=list)
    velocities: List[float] = field(default_factory=list)
    momentums: List[float] = field(default_factory=list)
    
    # Расширенные dust counters
    dust_counts: Dict[float, int] = field(default_factory=lambda: {lvl: 0 for lvl in DUST_LEVELS})
    
    # PONR статистика по порогам
    ponr_reached: Dict[float, int] = field(default_factory=lambda: {thr: 0 for thr in PONR_THRESHOLDS})
    
    def add_record(self, yes_price: float, no_price: float, spread: float, 
                   velocity: float = 0.0, momentum: float = 0.0):
        self.count += 1
        self.yes_prices.append(yes_price)
        self.no_prices.append(no_price)
        self.spreads.append(spread)
        self.velocities.append(velocity)
        self.momentums.append(momentum)
        
        min_price = min(yes_price, no_price)
        max_price = max(yes_price, no_price)
        
        # Dust tracking
        for lvl in DUST_LEVELS:
            if min_price < lvl:
                self.dust_counts[lvl] += 1
        
        # PONR tracking
        for thr in PONR_THRESHOLDS:
            if max_price >= thr:
                self.ponr_reached[thr] += 1
    
    @property
    def avg_yes(self) -> float:
        return statistics.mean(self.yes_prices) if self.yes_prices else 0.0
    
    @property
    def avg_no(self) -> float:
        return statistics.mean(self.no_prices) if self.no_prices else 0.0
    
    @property
    def avg_spread(self) -> float:
        return statistics.mean(self.spreads) if self.spreads else 0.0
    
    @property
    def yes_volatility(self) -> float:
        return statistics.stdev(self.yes_prices) if len(self.yes_prices) > 1 else 0.0
    
    @property
    def no_volatility(self) -> float:
        return statistics.stdev(self.no_prices) if len(self.no_prices) > 1 else 0.0
    
    @property
    def avg_velocity(self) -> float:
        return statistics.mean(self.velocities) if self.velocities else 0.0
    
    @property
    def avg_momentum(self) -> float:
        return statistics.mean(self.momentums) if self.momentums else 0.0
    
    def dust_rate(self, level: float) -> float:
        if self.count == 0:
            return 0.0
        return self.dust_counts.get(level, 0) / self.count * 100
    
    def ponr_rate(self, threshold: float) -> float:
        if self.count == 0:
            return 0.0
        return self.ponr_reached.get(threshold, 0) / self.count * 100


@dataclass
class StreakData:
    """Данные о серии UP/DOWN."""
    coin: str
    current_streak: int = 0  # Положительный = UP streak, отрицательный = DOWN
    streak_history: List[int] = field(default_factory=list)  # История стриков
    last_outcomes: List[str] = field(default_factory=list)  # Последние 24 результата
    
    def add_outcome(self, outcome: str):
        """Добавить результат часа (UP или DOWN)."""
        self.last_outcomes.append(outcome)
        if len(self.last_outcomes) > 24:
            self.last_outcomes.pop(0)
        
        if outcome == "UP":
            if self.current_streak >= 0:
                self.current_streak += 1
            else:
                self.streak_history.append(self.current_streak)
                self.current_streak = 1
        else:  # DOWN
            if self.current_streak <= 0:
                self.current_streak -= 1
            else:
                self.streak_history.append(self.current_streak)
                self.current_streak = -1
    
    @property
    def up_rate_last_24(self) -> float:
        """% часов с UP за последние 24."""
        if not self.last_outcomes:
            return 50.0
        return sum(1 for o in self.last_outcomes if o == "UP") / len(self.last_outcomes) * 100
    
    @property
    def max_up_streak(self) -> int:
        all_streaks = self.streak_history + [self.current_streak]
        return max([s for s in all_streaks if s > 0], default=0)
    
    @property
    def max_down_streak(self) -> int:
        all_streaks = self.streak_history + [self.current_streak]
        return abs(min([s for s in all_streaks if s < 0], default=0))


@dataclass
class CorrelationTracker:
    """Отслеживание корреляций между монетами."""
    # Буферы цен для расчёта корреляции (последние N записей)
    price_buffers: Dict[str, deque] = field(default_factory=dict)
    buffer_size: int = 60  # ~3 минуты при интервале 3 сек
    
    def __post_init__(self):
        for coin in COINS.keys():
            self.price_buffers[coin] = deque(maxlen=self.buffer_size)
    
    def add_price(self, coin: str, yes_price: float):
        if coin in self.price_buffers:
            self.price_buffers[coin].append(yes_price)
    
    def calculate_correlation(self, coin1: str, coin2: str) -> Optional[float]:
        """Расчёт корреляции между двумя монетами."""
        buf1 = list(self.price_buffers.get(coin1, []))
        buf2 = list(self.price_buffers.get(coin2, []))
        
        if len(buf1) < 10 or len(buf2) < 10:
            return None
        
        # Берём одинаковую длину
        min_len = min(len(buf1), len(buf2))
        buf1 = buf1[-min_len:]
        buf2 = buf2[-min_len:]
        
        try:
            mean1 = statistics.mean(buf1)
            mean2 = statistics.mean(buf2)
            std1 = statistics.stdev(buf1)
            std2 = statistics.stdev(buf2)
            
            if std1 == 0 or std2 == 0:
                return None
            
            covariance = sum((a - mean1) * (b - mean2) for a, b in zip(buf1, buf2)) / (min_len - 1)
            correlation = covariance / (std1 * std2)
            return max(-1, min(1, correlation))
        except:
            return None
    
    def get_all_correlations(self) -> Dict[Tuple[str, str], float]:
        """Получить корреляции всех пар."""
        correlations = {}
        coins_list = list(COINS.keys())
        
        for i, coin1 in enumerate(coins_list):
            for coin2 in coins_list[i+1:]:
                corr = self.calculate_correlation(coin1, coin2)
                if corr is not None:
                    correlations[(coin1, coin2)] = corr
        
        return correlations


@dataclass
class MarketData:
    """Данные рынка для анализа."""
    coin_name: str
    slug: str
    condition_id: str
    yes_token_id: str
    no_token_id: str
    end_timestamp: float
    hour_start: float
    polymarket_url: str
    
    cached_yes_price: float = 0.5
    cached_no_price: float = 0.5
    last_price_update: float = 0.0
    
    # Новые поля v2.0
    yes_min: float = 1.0
    yes_max: float = 0.0
    no_min: float = 1.0
    no_max: float = 0.0
    price_history: deque = field(default_factory=lambda: deque(maxlen=120))  # ~6 мин истории
    ponr_reached_time: Optional[float] = None
    ponr_reached_side: Optional[str] = None
    ponr_reached_price: Optional[float] = None
    
    @property
    def minutes_since_start(self) -> float:
        now = datetime.now(timezone.utc).timestamp()
        return (now - self.hour_start) / 60
    
    @property
    def time_to_expiry_minutes(self) -> float:
        now = datetime.now(timezone.utc).timestamp()
        return max(0, (self.end_timestamp - now) / 60)
    
    @property
    def is_active(self) -> bool:
        return self.time_to_expiry_minutes > 0
    
    @property
    def seconds_since_update(self) -> float:
        if self.last_price_update == 0:
            return float('inf')
        return time.time() - self.last_price_update
    
    def update_extremes(self, yes_price: float, no_price: float):
        """Обновить экстремумы."""
        self.yes_min = min(self.yes_min, yes_price)
        self.yes_max = max(self.yes_max, yes_price)
        self.no_min = min(self.no_min, no_price)
        self.no_max = max(self.no_max, no_price)
    
    def add_to_history(self, yes_price: float, timestamp: float):
        """Добавить в историю для расчёта velocity."""
        self.price_history.append((timestamp, yes_price))
    
    def get_velocity(self, window_seconds: float = 30.0) -> float:
        """Скорость изменения цены (% в секунду)."""
        if len(self.price_history) < 2:
            return 0.0
        
        now = time.time()
        recent = [(t, p) for t, p in self.price_history if now - t <= window_seconds]
        
        if len(recent) < 2:
            return 0.0
        
        first_t, first_p = recent[0]
        last_t, last_p = recent[-1]
        
        if last_t == first_t:
            return 0.0
        
        return (last_p - first_p) / (last_t - first_t)
    
    def get_momentum(self, window_samples: int = 10) -> float:
        """Momentum от -1 (сильный DOWN тренд) до +1 (сильный UP тренд)."""
        if len(self.price_history) < window_samples:
            return 0.0
        
        recent_prices = [p for _, p in list(self.price_history)[-window_samples:]]
        
        # Считаем направление изменений
        changes = [recent_prices[i+1] - recent_prices[i] for i in range(len(recent_prices)-1)]
        
        if not changes:
            return 0.0
        
        positive = sum(1 for c in changes if c > 0)
        negative = sum(1 for c in changes if c < 0)
        total = len(changes)
        
        return (positive - negative) / total
    
    def check_ponr(self, yes_price: float, no_price: float, threshold: float = 0.80) -> Optional[str]:
        """Проверить достижение PONR. Возвращает 'UP' или 'DOWN' или None."""
        if self.ponr_reached_time is not None:
            return None  # Уже достигнут
        
        if yes_price >= threshold:
            self.ponr_reached_time = self.minutes_since_start
            self.ponr_reached_side = "UP"
            self.ponr_reached_price = yes_price
            return "UP"
        elif no_price >= threshold:
            self.ponr_reached_time = self.minutes_since_start
            self.ponr_reached_side = "DOWN"
            self.ponr_reached_price = no_price
            return "DOWN"
        
        return None


class MarketDiscovery:
    """Поиск рынков и получение цен через Gamma API."""
    
    def __init__(self):
        self.markets: Dict[str, MarketData] = {}
        self._session: Optional[requests.Session] = None
        self._last_request_time: float = 0
        self._error_count: int = 0
        self._last_successful_update: float = 0
        
        self.stats = {
            "requests_made": 0,
            "requests_failed": 0,
            "last_error": None,
        }
    
    def _get_session(self) -> requests.Session:
        if self._session is None or self._error_count > 5:
            if self._session:
                try:
                    self._session.close()
                except:
                    pass
            
            self._session = requests.Session()
            self._session.headers.update({
                'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36',
                'Accept': 'application/json',
            })
            self._error_count = 0
        
        return self._session
    def _rate_limited_request(
        self,
        url: str,
        params: dict = None,
        json_body: Any = None,
        method: str = "GET",
        retries: int = 2,
        headers: dict = None,
    ) -> Optional[requests.Response]:
        """Единая точка запросов с rate-limit + ретраями (GET/POST).

        Важно: используется и для Gamma (GET), и для CLOB (POST /prices).
        """
        elapsed = time.time() - self._last_request_time
        if elapsed < API_REQUEST_DELAY:
            time.sleep(API_REQUEST_DELAY - elapsed)

        self._last_request_time = time.time()
        self.stats["requests_made"] += 1

        session = self._get_session()

        for attempt in range(retries + 1):
            try:
                resp = session.request(
                    method=method,
                    url=url,
                    params=params,
                    json=json_body,
                    headers=headers,
                    timeout=HTTP_TIMEOUT,
                )

                if resp.status_code == 200:
                    self._error_count = 0
                    return resp
                elif resp.status_code == 429:
                    self.stats["last_error"] = "Rate limited (429)"
                    time.sleep(2 ** attempt)
                    continue
                elif resp.status_code == 404:
                    return resp
                else:
                    self.stats["last_error"] = f"HTTP {resp.status_code}"
                    self._error_count += 1

            except requests.exceptions.Timeout:
                self.stats["last_error"] = "Timeout"
                self._error_count += 1
            except requests.exceptions.ConnectionError:
                self.stats["last_error"] = "Connection error"
                self._error_count += 1
            except Exception as e:
                self.stats["last_error"] = str(e)[:50]
                self._error_count += 1

            if attempt < retries:
                time.sleep(0.5 * (attempt + 1))

        self.stats["requests_failed"] += 1
        return None

    def _hour_slug_part(self, dt_et: datetime) -> str:
        month = MONTHS[dt_et.month - 1]
        day = dt_et.day
        h24 = dt_et.hour
        
        if h24 == 0:
            hour12, ampm = 12, "am"
        elif 1 <= h24 <= 11:
            hour12, ampm = h24, "am"
        elif h24 == 12:
            hour12, ampm = 12, "pm"
        else:
            hour12, ampm = h24 - 12, "pm"
        
        return f"{month}-{day}-{hour12}{ampm}-et"
    
    def _get_current_slot_et(self) -> datetime:
        now_utc = datetime.now(timezone.utc)
        now_et = now_utc.astimezone(ET)
        return now_et.replace(minute=0, second=0, microsecond=0)
    
    def _parse_token_ids(self, x: Any) -> List[str]:
        if x is None:
            return []
        if isinstance(x, list):
            return [str(t) for t in x]
        if isinstance(x, str):
            s = x.strip()
            if s.startswith("["):
                try:
                    return [str(t) for t in json.loads(s)]
                except:
                    pass
            if "," in s:
                return [p.strip() for p in s.split(",") if p.strip()]
            return [s] if s else []
        return []
    
    def _parse_outcome_prices(self, x: Any) -> List[float]:
        if x is None:
            return []
        if isinstance(x, list):
            try:
                return [float(p) for p in x]
            except:
                return []
        if isinstance(x, str):
            s = x.strip()
            if s.startswith("["):
                try:
                    return [float(p) for p in json.loads(s)]
                except:
                    pass
            if "," in s:
                try:
                    return [float(p.strip()) for p in s.split(",") if p.strip()]
                except:
                    pass
        return []
    
    def discover_markets(self) -> Dict[str, MarketData]:
        slot_et = self._get_current_slot_et()
        new_markets = {}
        
        print(f"[*] Поиск рынков для {slot_et.strftime('%Y-%m-%d %H:%M')} ET...")
        
        for coin_name, coin_slug in COINS.items():
            slug = f"{coin_slug}-up-or-down-{self._hour_slug_part(slot_et)}"
            polymarket_url = f"https://polymarket.com/event/{slug}"
            
            url = f"{GAMMA_HOST}/events/slug/{slug}"
            resp = self._rate_limited_request(url)
            
            if resp is None:
                print(f"[!] Ошибка запроса: {coin_name}")
                continue
            
            if resp.status_code == 404:
                next_slot = slot_et + timedelta(hours=1)
                slug = f"{coin_slug}-up-or-down-{self._hour_slug_part(next_slot)}"
                polymarket_url = f"https://polymarket.com/event/{slug}"
                url = f"{GAMMA_HOST}/events/slug/{slug}"
                resp = self._rate_limited_request(url)
                
                if resp is None or resp.status_code == 404:
                    print(f"[!] Рынок не найден: {coin_name}")
                    continue
            
            try:
                event = resp.json()
            except:
                print(f"[!] Ошибка парсинга JSON: {coin_name}")
                continue
            
            markets_list = event.get("markets") or []
            if not markets_list:
                print(f"[!] Нет markets в ответе: {coin_name}")
                continue
            
            mkt = markets_list[0]
            token_ids = self._parse_token_ids(mkt.get("clobTokenIds"))
            
            if len(token_ids) < 2:
                print(f"[!] Недостаточно token_ids: {coin_name}")
                continue
            
            condition_id = mkt.get("conditionId", "")
            outcome_prices = self._parse_outcome_prices(mkt.get("outcomePrices"))
            yes_price = outcome_prices[0] if len(outcome_prices) > 0 else 0.5
            no_price = outcome_prices[1] if len(outcome_prices) > 1 else 0.5
            
            end_date_str = mkt.get("endDate", "")
            if end_date_str:
                try:
                    end_dt = datetime.fromisoformat(end_date_str.replace("Z", "+00:00"))
                    end_timestamp = end_dt.timestamp()
                except:
                    end_timestamp = slot_et.timestamp() + 3600
            else:
                end_timestamp = slot_et.timestamp() + 3600
            
            hour_start = slot_et.astimezone(timezone.utc).timestamp()
            
            new_markets[coin_name] = MarketData(
                coin_name=coin_name,
                slug=slug,
                condition_id=condition_id,
                yes_token_id=token_ids[0],
                no_token_id=token_ids[1],
                end_timestamp=end_timestamp,
                hour_start=hour_start,
                polymarket_url=polymarket_url,
                cached_yes_price=yes_price,
                cached_no_price=no_price,
                last_price_update=time.time(),
            )
            
            # Инициализируем extremes
            new_markets[coin_name].update_extremes(yes_price, no_price)
            
            ttl = new_markets[coin_name].time_to_expiry_minutes
            print(f"[+] {coin_name}: UP={yes_price*100:.1f}% DOWN={no_price*100:.1f}% TTL={ttl:.0f}m")
        
        self.markets = new_markets
        print(f"[*] Найдено рынков: {len(new_markets)}")
        return new_markets

    def refresh_prices(self) -> Dict[str, Tuple[float, float]]:
        """Обновляет цены.

        Важно: Gamma API часто отдаёт кешированные outcomePrices (обновление может быть раз в минуты).
        Для частых обновлений используем CLOB pricing endpoint (https://clob.polymarket.com/prices)
        по token_id, а Gamma оставляем как fallback.
        """
        prices: Dict[str, Tuple[float, float]] = {}
        updated_count = 0

        # Берём только активные рынки
        active_markets = {c: m for c, m in self.markets.items() if m.is_active}
        if not active_markets:
            return prices

        def _to_float(x) -> Optional[float]:
            try:
                return float(x)
            except:
                return None

        def _mid_from_quotes(q: Any) -> Optional[float]:
            """q: {"BUY": "0.51", "SELL": "0.50"} -> (0.51+0.50)/2"""
            if not isinstance(q, dict):
                return None
            buy = q.get("BUY") if "BUY" in q else q.get("buy")
            sell = q.get("SELL") if "SELL" in q else q.get("sell")
            buy_f = _to_float(buy)
            sell_f = _to_float(sell)
            if buy_f is not None and sell_f is not None:
                return (buy_f + sell_f) / 2.0
            return buy_f if buy_f is not None else sell_f

        def _fetch_gamma_prices(market: MarketData) -> Optional[Tuple[float, float]]:
            """Fallback на Gamma outcomePrices (может быть кеширован)."""
            url = f"{GAMMA_HOST}/events/slug/{market.slug}"
            resp = self._rate_limited_request(url, retries=1)
            if resp is None or resp.status_code != 200:
                return None
            try:
                event = resp.json()
                markets_list = event.get("markets") or []
                if not markets_list:
                    return None
                mkt = markets_list[0]
                outcome_prices = self._parse_outcome_prices(mkt.get("outcomePrices"))
                if len(outcome_prices) >= 2:
                    return (outcome_prices[0], outcome_prices[1])
            except Exception as e:
                self.stats["last_error"] = f"Parse: {str(e)[:30]}"
            return None

        # === 1) Основной путь: CLOB /prices (батч одним запросом) ===
        token_reqs: List[dict] = []
        for m in active_markets.values():
            if m.yes_token_id:
                token_id = str(m.yes_token_id)
                token_reqs.append({"token_id": token_id, "side": "BUY"})
                token_reqs.append({"token_id": token_id, "side": "SELL"})
            if m.no_token_id:
                token_id = str(m.no_token_id)
                token_reqs.append({"token_id": token_id, "side": "BUY"})
                token_reqs.append({"token_id": token_id, "side": "SELL"})

        quotes: Dict[str, Any] = {}
        if token_reqs:
            url = f"{CLOB_HOST}/prices"
            resp = self._rate_limited_request(
                url,
                method="POST",
                json_body=token_reqs,
                retries=1,
                headers={"Content-Type": "application/json"},
            )

            if resp is not None and resp.status_code == 200:
                try:
                    data = resp.json()
                    if isinstance(data, dict):
                        quotes = data
                    else:
                        self.stats["last_error"] = "Bad CLOB response"
                except Exception as e:
                    self.stats["last_error"] = f"CLOB parse: {str(e)[:30]}"
            else:
                if resp is not None and resp.status_code is not None:
                    self.stats["last_error"] = f"CLOB HTTP {resp.status_code}"
        # === 2) Собираем цены по рынкам + fallback на Gamma при необходимости ===
        for coin_name, market in active_markets.items():
            yes_price: Optional[float] = None
            no_price: Optional[float] = None
            yes_mid: Optional[float] = None
            no_mid: Optional[float] = None
            gamma_prices: Optional[Tuple[float, float]] = None

            # CLOB midpoint из BUY/SELL
            if quotes:
                yes_mid = _mid_from_quotes(quotes.get(str(market.yes_token_id)))
                no_mid = _mid_from_quotes(quotes.get(str(market.no_token_id)))
                yes_price = yes_mid
                no_price = no_mid

            # Если CLOB не дал цену (или запрос упал), пробуем Gamma для этого рынка
            if yes_price is None or no_price is None:
                gamma_prices = _fetch_gamma_prices(market)
                if gamma_prices is not None:
                    gy, gn = gamma_prices
                    if yes_price is None:
                        yes_price = gy
                    if no_price is None:
                        no_price = gn

            # Если и так не получилось — возвращаем кеш
            if yes_price is None:
                yes_price = market.cached_yes_price
            if no_price is None:
                no_price = market.cached_no_price

            # Обновляем кеш/историю если получили данные из CLOB или Gamma (не из кеша)
            got_update = False
            now_ts = time.time()

            if yes_mid is not None:
                market.cached_yes_price = yes_price
                got_update = True
            if no_mid is not None:
                market.cached_no_price = no_price
                got_update = True

            if (not got_update) and (gamma_prices is not None):
                # Gamma fallback
                market.cached_yes_price = yes_price
                market.cached_no_price = no_price
                got_update = True

            if got_update:
                market.last_price_update = now_ts
                market.update_extremes(market.cached_yes_price, market.cached_no_price)
                market.add_to_history(market.cached_yes_price, now_ts)
                updated_count += 1

            prices[coin_name] = (yes_price, no_price)

        if updated_count > 0:
            self._last_successful_update = time.time()

        return prices

    def get_status(self) -> dict:
        return {
            "requests_made": self.stats["requests_made"],
            "requests_failed": self.stats["requests_failed"],
            "last_error": self.stats["last_error"],
            "error_count": self._error_count,
            "last_update": self._last_successful_update,
        }


class DataCollector:
    """Расширенный сборщик данных."""
    
    def __init__(self, data_dir: str = "analyzer_data"):
        self.data_dir = Path(data_dir)
        self.data_dir.mkdir(exist_ok=True)
        
        self.discovery = MarketDiscovery()
        
        # Статистика по временным интервалам
        self.stats_by_coin: Dict[str, Dict[str, BucketStats]] = defaultdict(
            lambda: {name: BucketStats(bucket_name=name) for _, _, name in TIME_BUCKETS}
        )
        
        # v2.0: Расширенные данные
        self.streaks: Dict[str, StreakData] = {coin: StreakData(coin=coin) for coin in COINS.keys()}
        self.correlation_tracker = CorrelationTracker()
        
        # PONR статистика по монетам и порогам
        self.ponr_stats: Dict[str, Dict[float, PONRStats]] = defaultdict(
            lambda: {thr: PONRStats(threshold=thr) for thr in PONR_THRESHOLDS}
        )
        
        # Reversal статистика
        self.reversal_stats: Dict[str, Dict[float, ReversalStats]] = defaultdict(
            lambda: {lvl: ReversalStats(dust_threshold=lvl) for lvl in DUST_LEVELS}
        )
        
        # История исходов часов
        self.hour_outcomes: List[HourOutcome] = []
        
        # Текущий час данные для отслеживания dust
        self.current_hour_dust: Dict[str, Dict[str, bool]] = defaultdict(
            lambda: {"yes_was_dust": False, "no_was_dust": False}
        )
        self.current_hour_id: Optional[str] = None
        
        self.total_records = 0
        self._last_price_fetch = 0
        
        self._load_existing_data()
    
    def _get_data_file(self) -> Path:
        return self.data_dir / "market_data_v2.jsonl"
    
    def _get_stats_file(self) -> Path:
        return self.data_dir / "stats_summary_v2.json"
    
    def _get_outcomes_file(self) -> Path:
        return self.data_dir / "hour_outcomes.jsonl"
    
    def _get_ponr_file(self) -> Path:
        return self.data_dir / "ponr_stats.json"
    
    def _load_existing_data(self):
        """Загружает статистику из существующих данных."""
        data_file = self._get_data_file()
        if data_file.exists():
            print(f"[*] Загрузка: {data_file}")
            valid_records = 0
            try:
                with open(data_file, "r", encoding="utf-8") as f:
                    for line in f:
                        try:
                            record = json.loads(line.strip())
                            if record.get("yes_price") == 0.5 and record.get("no_price") == 0.5:
                                continue
                            self._add_to_stats(record)
                            valid_records += 1
                        except:
                            pass
                
                self.total_records = valid_records
                print(f"[+] Загружено записей: {valid_records}")
            except Exception as e:
                print(f"[!] Ошибка загрузки: {e}")
        
        # Загрузка outcomes
        outcomes_file = self._get_outcomes_file()
        if outcomes_file.exists():
            try:
                with open(outcomes_file, "r", encoding="utf-8") as f:
                    for line in f:
                        try:
                            data = json.loads(line.strip())
                            outcome = HourOutcome(**data)
                            self.hour_outcomes.append(outcome)
                            
                            # Обновляем streaks
                            if outcome.coin in self.streaks:
                                self.streaks[outcome.coin].add_outcome(outcome.winner)
                            
                            # Обновляем reversal stats
                            self._update_reversal_stats(outcome)
                            
                            # Обновляем PONR stats
                            self._update_ponr_stats_from_outcome(outcome)
                        except:
                            pass
                print(f"[+] Загружено исходов: {len(self.hour_outcomes)}")
            except:
                pass
    
    def _update_reversal_stats(self, outcome: HourOutcome):
        """Обновить статистику разворотов на основе исхода."""
        coin = outcome.coin
        
        # Проверяем dust для YES
        for lvl in DUST_LEVELS:
            if outcome.yes_min < lvl:
                self.reversal_stats[coin][lvl].times_in_dust += 1
                if outcome.winner == "UP":
                    self.reversal_stats[coin][lvl].times_dust_won += 1
            
            if outcome.no_min < lvl:
                self.reversal_stats[coin][lvl].times_in_dust += 1
                if outcome.winner == "DOWN":
                    self.reversal_stats[coin][lvl].times_dust_won += 1
    
    def _update_ponr_stats_from_outcome(self, outcome: HourOutcome):
        """Обновить PONR статистику из outcome."""
        if outcome.ponr_time is None:
            return
        
        coin = outcome.coin
        ponr_price = outcome.ponr_price or 0.8
        
        # Определяем какой порог был достигнут
        for thr in sorted(PONR_THRESHOLDS, reverse=True):
            if ponr_price >= thr:
                self.ponr_stats[coin][thr].times_reached += 1
                self.ponr_stats[coin][thr].time_reached_samples.append(outcome.ponr_time)
                
                # Определяем удержалось ли
                ponr_side = "UP" if outcome.yes_max >= thr else "DOWN"
                if outcome.winner == ponr_side:
                    self.ponr_stats[coin][thr].times_held += 1
                else:
                    self.ponr_stats[coin][thr].times_reversed += 1
                break
    
    def _add_to_stats(self, record: dict):
        """Добавляет запись в статистику."""
        coin = record.get("coin", "")
        minutes = record.get("minutes_since_start", 0)
        yes_price = record.get("yes_price", 0.5)
        no_price = record.get("no_price", 0.5)
        spread = record.get("spread", 0)
        velocity = record.get("price_velocity", 0)
        momentum = record.get("momentum", 0)
        
        for start, end, name in TIME_BUCKETS:
            if start <= minutes < end:
                self.stats_by_coin[coin][name].add_record(
                    yes_price, no_price, spread, velocity, momentum
                )
                break
    
    def collect_once(self) -> List[PriceRecord]:
        """Собирает данные один раз."""
        records = []
        now = datetime.now(timezone.utc)
        hour_id = now.strftime("%Y%m%d_%H")
        
        # Проверка смены часа
        if self.current_hour_id is not None and self.current_hour_id != hour_id:
            self._finalize_hour(self.current_hour_id)
        
        self.current_hour_id = hour_id
        
        if time.time() - self._last_price_fetch < PRICE_UPDATE_INTERVAL:
            return records
        
        self._last_price_fetch = time.time()
        prices = self.discovery.refresh_prices()
        
        for coin_name, market in self.discovery.markets.items():
            if not market.is_active:
                continue
            
            if coin_name not in prices:
                continue
            
            yes_price, no_price = prices[coin_name]
            
            if yes_price == 0.5 and no_price == 0.5:
                continue
            
            spread = yes_price + no_price - 1.0
            
            # Расчёт velocity и momentum
            velocity = market.get_velocity()
            momentum = market.get_momentum()
            
            # Определяем доминирующую сторону
            if yes_price > 0.55:
                dominant = "UP"
            elif no_price > 0.55:
                dominant = "DOWN"
            else:
                dominant = "NONE"
            
            # Проверяем PONR
            market.check_ponr(yes_price, no_price, threshold=0.80)
            
            # Отслеживаем dust
            if yes_price < 0.10:
                self.current_hour_dust[coin_name]["yes_was_dust"] = True
            if no_price < 0.10:
                self.current_hour_dust[coin_name]["no_was_dust"] = True
            
            # Обновляем correlation tracker
            self.correlation_tracker.add_price(coin_name, yes_price)
            
            record = PriceRecord(
                timestamp=now.timestamp(),
                coin=coin_name,
                minutes_since_start=market.minutes_since_start,
                yes_price=yes_price,
                no_price=no_price,
                yes_bid=None,
                yes_ask=None,
                no_bid=None,
                no_ask=None,
                spread=spread,
                hour_id=hour_id,
                price_velocity=velocity,
                momentum=momentum,
                yes_min_so_far=market.yes_min,
                yes_max_so_far=market.yes_max,
                no_min_so_far=market.no_min,
                no_max_so_far=market.no_max,
                dominant_side=dominant
            )
            
            records.append(record)
            self._add_to_stats(asdict(record))
        
        return records
    
    def _finalize_hour(self, hour_id: str):
        """Финализировать данные часа при смене."""
        print(f"\n[*] Финализация часа: {hour_id}")
        
        for coin_name, market in self.discovery.markets.items():
            # Определяем победителя по финальной цене
            if market.cached_yes_price > market.cached_no_price:
                winner = "UP"
            else:
                winner = "DOWN"
            
            dust_data = self.current_hour_dust.get(coin_name, {})
            had_dust_yes = dust_data.get("yes_was_dust", False)
            had_dust_no = dust_data.get("no_was_dust", False)
            
            # Определяем конвертировался ли dust
            dust_converted = (had_dust_yes and winner == "UP") or (had_dust_no and winner == "DOWN")
            
            outcome = HourOutcome(
                hour_id=hour_id,
                coin=coin_name,
                winner=winner,
                final_yes_price=market.cached_yes_price,
                final_no_price=market.cached_no_price,
                yes_min=market.yes_min,
                yes_max=market.yes_max,
                no_min=market.no_min,
                no_max=market.no_max,
                had_dust_yes=had_dust_yes,
                had_dust_no=had_dust_no,
                dust_converted=dust_converted,
                ponr_time=market.ponr_reached_time,
                ponr_price=market.ponr_reached_price
            )
            
            self.hour_outcomes.append(outcome)
            self._save_outcome(outcome)
            
            # Обновляем статистику
            self.streaks[coin_name].add_outcome(winner)
            self._update_reversal_stats(outcome)
            self._update_ponr_stats_from_outcome(outcome)
            
            print(f"    {coin_name}: {winner} | Dust conv: {dust_converted}")
        
        # Сбрасываем данные текущего часа
        self.current_hour_dust.clear()
    
    def _save_outcome(self, outcome: HourOutcome):
        """Сохранить outcome в файл."""
        outcomes_file = self._get_outcomes_file()
        with open(outcomes_file, "a", encoding="utf-8") as f:
            # Конвертируем в словарь вручную
            data = {
                "hour_id": outcome.hour_id,
                "coin": outcome.coin,
                "winner": outcome.winner,
                "final_yes_price": outcome.final_yes_price,
                "final_no_price": outcome.final_no_price,
                "yes_min": outcome.yes_min,
                "yes_max": outcome.yes_max,
                "no_min": outcome.no_min,
                "no_max": outcome.no_max,
                "had_dust_yes": outcome.had_dust_yes,
                "had_dust_no": outcome.had_dust_no,
                "dust_converted": outcome.dust_converted,
                "ponr_time": outcome.ponr_time,
                "ponr_price": outcome.ponr_price
            }
            f.write(json.dumps(data, ensure_ascii=False) + "\n")
    
    def save_records(self, records: List[PriceRecord]):
        if not records:
            return
            
        data_file = self._get_data_file()
        
        with open(data_file, "a", encoding="utf-8") as f:
            for record in records:
                f.write(json.dumps(asdict(record), ensure_ascii=False) + "\n")
        
        self.total_records += len(records)
    
    def save_stats(self):
        """Сохраняет расширенную статистику."""
        stats_file = self._get_stats_file()
        
        summary = {
            "updated_at": datetime.now(timezone.utc).isoformat(),
            "total_records": self.total_records,
            "total_hours": len(self.hour_outcomes),
            "coins": {},
            "streaks": {},
            "ponr_stats": {},
            "reversal_stats": {},
        }
        
        # Базовая статистика по монетам
        for coin, buckets in self.stats_by_coin.items():
            summary["coins"][coin] = {}
            for bucket_name, stats in buckets.items():
                dust_rates = {f"dust_{int(lvl*100)}pct": round(stats.dust_rate(lvl), 2) for lvl in DUST_LEVELS}
                ponr_rates = {f"ponr_{int(thr*100)}pct": round(stats.ponr_rate(thr), 2) for thr in PONR_THRESHOLDS}
                
                summary["coins"][coin][bucket_name] = {
                    "count": stats.count,
                    "avg_yes": round(stats.avg_yes, 4),
                    "avg_no": round(stats.avg_no, 4),
                    "avg_spread": round(stats.avg_spread, 6),
                    "yes_volatility": round(stats.yes_volatility, 4),
                    "no_volatility": round(stats.no_volatility, 4),
                    "avg_velocity": round(stats.avg_velocity * 1000, 4),  # в % за сек * 1000
                    "avg_momentum": round(stats.avg_momentum, 4),
                    **dust_rates,
                    **ponr_rates,
                }
        
        # Streak статистика
        for coin, streak in self.streaks.items():
            summary["streaks"][coin] = {
                "current_streak": streak.current_streak,
                "up_rate_24h": round(streak.up_rate_last_24, 1),
                "max_up_streak": streak.max_up_streak,
                "max_down_streak": streak.max_down_streak,
                "last_outcomes": streak.last_outcomes[-10:],
            }
        
        # PONR статистика
        for coin, thresholds in self.ponr_stats.items():
            summary["ponr_stats"][coin] = {}
            for thr, ponr in thresholds.items():
                avg_time = statistics.mean(ponr.time_reached_samples) if ponr.time_reached_samples else 0
                summary["ponr_stats"][coin][f"{int(thr*100)}pct"] = {
                    "times_reached": ponr.times_reached,
                    "hold_rate": round(ponr.hold_rate, 1),
                    "reversal_rate": round(ponr.reversal_rate, 1),
                    "avg_time_reached": round(avg_time, 1),
                }
        
        # Reversal статистика
        for coin, levels in self.reversal_stats.items():
            summary["reversal_stats"][coin] = {}
            for lvl, rev in levels.items():
                summary["reversal_stats"][coin][f"dust_{int(lvl*100)}pct"] = {
                    "times_in_dust": rev.times_in_dust,
                    "times_won": rev.times_dust_won,
                    "conversion_rate": round(rev.conversion_rate, 1),
                }
        
        with open(stats_file, "w", encoding="utf-8") as f:
            json.dump(summary, f, indent=2, ensure_ascii=False)


class AnalyzerUI:
    """Расширенный терминальный интерфейс."""
    
    def __init__(self, collector: DataCollector):
        self.collector = collector
        self._colors_enabled = sys.stdout.isatty()
        self.current_prices: Dict[str, dict] = {}
    
    def _c(self, color: str) -> str:
        return color if self._colors_enabled else ""
    
    def update_current_prices(self, records: List[PriceRecord]):
        for record in records:
            market = self.collector.discovery.markets.get(record.coin)
            self.current_prices[record.coin] = {
                "yes": record.yes_price,
                "no": record.no_price,
                "minutes": record.minutes_since_start,
                "spread": record.spread,
                "timestamp": record.timestamp,
                "velocity": record.price_velocity,
                "momentum": record.momentum,
                "yes_min": record.yes_min_so_far,
                "yes_max": record.yes_max_so_far,
                "no_min": record.no_min_so_far,
                "no_max": record.no_max_so_far,
                "dominant": record.dominant_side,
                "ponr_time": market.ponr_reached_time if market else None,
                "ponr_side": market.ponr_reached_side if market else None,
            }
    
    def render(self) -> str:
        c = self._c
        lines = []
        
        now = datetime.now(timezone.utc)
        now_str = now.strftime("%Y-%m-%d %H:%M:%S UTC")
        
        status = self.collector.discovery.get_status()
        last_upd = status["last_update"]
        if last_upd > 0:
            age = int(time.time() - last_upd)
            upd_str = f"{age}s ago"
            upd_color = Colors.GREEN if age < 10 else (Colors.YELLOW if age < 30 else Colors.RED)
        else:
            upd_str = "never"
            upd_color = Colors.RED
        
        # Заголовок
        lines.append("")
        lines.append(f"{c(Colors.BRIGHT_CYAN)}{'═' * 120}{c(Colors.RESET)}")
        lines.append(f"{c(Colors.BOLD)}  📊 POLYMARKET MARKET ANALYZER v2.0{c(Colors.RESET)}")
        lines.append(f"  {c(Colors.DIM)}{now_str} | Записей: {self.collector.total_records} | "
                    f"Часов: {len(self.collector.hour_outcomes)} | "
                    f"Обновление: {c(upd_color)}{upd_str}{c(Colors.RESET)}")
        
        if status["last_error"]:
            lines.append(f"  {c(Colors.YELLOW)}⚠ {status['last_error']}{c(Colors.RESET)}")
        
        lines.append(f"{c(Colors.BRIGHT_CYAN)}{'═' * 120}{c(Colors.RESET)}")
        
        # === ТЕКУЩИЕ ЦЕНЫ ===
        lines.append("")
        lines.append(f"  {c(Colors.BOLD)}📈 ТЕКУЩИЕ ЦЕНЫ + ДИНАМИКА:{c(Colors.RESET)}")
        lines.append(f"  {c(Colors.DIM)}{'МОНЕТА':<10} {'UP':>8} {'DOWN':>8} {'SPREAD':>10} "
                    f"{'ВРЕМЯ':>8} {'VELOC':>8} {'MOMENT':>8} {'MIN⬆':>7} {'MAX⬆':>7} {'PONR':>12}{c(Colors.RESET)}")
        lines.append(f"  {c(Colors.DIM)}{'─' * 110}{c(Colors.RESET)}")
        
        for coin in COINS.keys():
            if coin in self.current_prices:
                p = self.current_prices[coin]
                
                # Цвета для цен
                up_color = Colors.BRIGHT_RED if p['yes'] < 0.10 else (Colors.BRIGHT_GREEN if p['yes'] > 0.70 else Colors.WHITE)
                down_color = Colors.BRIGHT_RED if p['no'] < 0.10 else (Colors.BRIGHT_GREEN if p['no'] > 0.70 else Colors.WHITE)
                spread_color = Colors.GREEN if abs(p['spread']) < 0.02 else Colors.YELLOW
                
                # Velocity цвет
                vel = p.get('velocity', 0) * 1000
                vel_color = Colors.GREEN if vel > 0.5 else (Colors.RED if vel < -0.5 else Colors.WHITE)
                
                # Momentum цвет
                mom = p.get('momentum', 0)
                mom_color = Colors.BRIGHT_GREEN if mom > 0.3 else (Colors.BRIGHT_RED if mom < -0.3 else Colors.WHITE)
                
                # PONR статус
                ponr_time = p.get('ponr_time')
                ponr_side = p.get('ponr_side')
                if ponr_time:
                    ponr_str = f"{ponr_side}@{ponr_time:.0f}m"
                    ponr_color = Colors.BRIGHT_MAGENTA
                else:
                    ponr_str = "—"
                    ponr_color = Colors.DIM
                
                lines.append(
                    f"  {coin:<10} "
                    f"{c(up_color)}{p['yes']*100:>7.1f}%{c(Colors.RESET)} "
                    f"{c(down_color)}{p['no']*100:>7.1f}%{c(Colors.RESET)} "
                    f"{c(spread_color)}{p['spread']:>+9.4f}{c(Colors.RESET)} "
                    f"{p['minutes']:>7.1f}m "
                    f"{c(vel_color)}{vel:>+7.2f}{c(Colors.RESET)} "
                    f"{c(mom_color)}{mom:>+7.2f}{c(Colors.RESET)} "
                    f"{p.get('yes_min', 0)*100:>6.1f}% "
                    f"{p.get('yes_max', 0)*100:>6.1f}% "
                    f"{c(ponr_color)}{ponr_str:>12}{c(Colors.RESET)}"
                )
            else:
                lines.append(f"  {coin:<10} {c(Colors.DIM)}— ожидание данных —{c(Colors.RESET)}")
        
        # === STREAK ДАННЫЕ ===
        lines.append("")
        lines.append(f"{c(Colors.BRIGHT_CYAN)}{'─' * 120}{c(Colors.RESET)}")
        lines.append(f"  {c(Colors.BOLD)}🔥 STREAK ANALYSIS (серии UP/DOWN):{c(Colors.RESET)}")
        lines.append(f"  {c(Colors.DIM)}{'МОНЕТА':<10} {'ТЕКУЩИЙ':>10} {'UP% 24h':>10} {'MAX UP':>10} {'MAX DOWN':>10} {'ПОСЛЕДНИЕ 10':>20}{c(Colors.RESET)}")
        lines.append(f"  {c(Colors.DIM)}{'─' * 80}{c(Colors.RESET)}")
        
        for coin in COINS.keys():
            streak = self.collector.streaks.get(coin)
            if streak:
                curr = streak.current_streak
                if curr > 0:
                    streak_str = f"UP +{curr}"
                    streak_color = Colors.BRIGHT_GREEN
                elif curr < 0:
                    streak_str = f"DOWN {curr}"
                    streak_color = Colors.BRIGHT_RED
                else:
                    streak_str = "—"
                    streak_color = Colors.WHITE
                
                last10 = "".join(["▲" if o == "UP" else "▼" for o in streak.last_outcomes[-10:]])
                
                lines.append(
                    f"  {coin:<10} "
                    f"{c(streak_color)}{streak_str:>10}{c(Colors.RESET)} "
                    f"{streak.up_rate_last_24:>9.1f}% "
                    f"{streak.max_up_streak:>10} "
                    f"{streak.max_down_streak:>10} "
                    f"{last10:>20}"
                )
        
        # === КОРРЕЛЯЦИИ ===
        lines.append("")
        lines.append(f"{c(Colors.BRIGHT_CYAN)}{'─' * 120}{c(Colors.RESET)}")
        lines.append(f"  {c(Colors.BOLD)}🔗 REAL-TIME CORRELATIONS:{c(Colors.RESET)}")
        
        correlations = self.collector.correlation_tracker.get_all_correlations()
        corr_parts = []
        for (c1, c2), corr in sorted(correlations.items()):
            if corr is not None:
                corr_color = Colors.GREEN if corr > 0.7 else (Colors.YELLOW if corr > 0.4 else Colors.RED)
                corr_parts.append(f"{c1[:3]}/{c2[:3]}: {c(corr_color)}{corr:+.2f}{c(Colors.RESET)}")
        
        if corr_parts:
            lines.append(f"  {' | '.join(corr_parts)}")
        else:
            lines.append(f"  {c(Colors.DIM)}Накопление данных...{c(Colors.RESET)}")
        
        # === PONR СТАТИСТИКА ===
        lines.append("")
        lines.append(f"{c(Colors.BRIGHT_CYAN)}{'─' * 120}{c(Colors.RESET)}")
        lines.append(f"  {c(Colors.BOLD)}🎯 POINT OF NO RETURN (вероятность удержания после достижения порога):{c(Colors.RESET)}")
        
        # Заголовок PONR таблицы
        header = f"  {c(Colors.DIM)}{'МОНЕТА':<10}"
        for thr in [0.70, 0.75, 0.80, 0.85, 0.90]:
            header += f" {int(thr*100)}%:>12"
        header += f"{c(Colors.RESET)}"
        
        lines.append(f"  {c(Colors.DIM)}{'МОНЕТА':<10} {'70%':>12} {'75%':>12} {'80%':>12} {'85%':>12} {'90%':>12}{c(Colors.RESET)}")
        lines.append(f"  {c(Colors.DIM)}{'─' * 75}{c(Colors.RESET)}")
        
        for coin in COINS.keys():
            row = f"  {coin:<10}"
            coin_ponr = self.collector.ponr_stats.get(coin, {})
            for thr in [0.70, 0.75, 0.80, 0.85, 0.90]:
                ponr = coin_ponr.get(thr)
                if ponr and ponr.times_reached > 0:
                    rate = ponr.hold_rate
                    color = Colors.BRIGHT_GREEN if rate > 90 else (Colors.YELLOW if rate > 75 else Colors.WHITE)
                    row += f" {c(color)}{rate:>5.1f}%({ponr.times_reached}){c(Colors.RESET)}"
                else:
                    row += f" {c(Colors.DIM)}{'—':>12}{c(Colors.RESET)}"
            lines.append(row)
        
        # === DUST CONVERSION ===
        lines.append("")
        lines.append(f"{c(Colors.BRIGHT_CYAN)}{'─' * 120}{c(Colors.RESET)}")
        lines.append(f"  {c(Colors.BOLD)}💎 DUST CONVERSION RATE (вероятность что dust выиграет):{c(Colors.RESET)}")
        lines.append(f"  {c(Colors.DIM)}{'МОНЕТА':<10} {'<1%':>12} {'<2%':>12} {'<3%':>12} {'<5%':>12} {'<10%':>12} {'<15%':>12}{c(Colors.RESET)}")
        lines.append(f"  {c(Colors.DIM)}{'─' * 85}{c(Colors.RESET)}")
        
        for coin in COINS.keys():
            row = f"  {coin:<10}"
            coin_rev = self.collector.reversal_stats.get(coin, {})
            for lvl in [0.01, 0.02, 0.03, 0.05, 0.10, 0.15]:
                rev = coin_rev.get(lvl)
                if rev and rev.times_in_dust > 0:
                    rate = rev.conversion_rate
                    color = Colors.BRIGHT_GREEN if rate > 10 else (Colors.YELLOW if rate > 5 else Colors.WHITE)
                    row += f" {c(color)}{rate:>5.1f}%({rev.times_in_dust}){c(Colors.RESET)}"
                else:
                    row += f" {c(Colors.DIM)}{'—':>12}{c(Colors.RESET)}"
            lines.append(row)
        
        # === СТАТИСТИКА ПО ВРЕМЕНИ ===
        lines.append("")
        lines.append(f"{c(Colors.BRIGHT_CYAN)}{'─' * 120}{c(Colors.RESET)}")
        lines.append(f"  {c(Colors.BOLD)}📊 СТАТИСТИКА ПО ВРЕМЕННЫМ ИНТЕРВАЛАМ:{c(Colors.RESET)}")
        
        # UP средние
        lines.append("")
        lines.append(f"  {c(Colors.BRIGHT_GREEN)}▲ UP (YES) средние цены:{c(Colors.RESET)}")
        header = f"  {c(Colors.DIM)}{'МОНЕТА':<10}"
        for _, _, name in TIME_BUCKETS:
            header += f" {name:^12}"
        header += f"{c(Colors.RESET)}"
        lines.append(header)
        
        for coin in COINS.keys():
            if coin not in self.collector.stats_by_coin:
                continue
            row = f"  {coin:<10}"
            for _, _, bucket_name in TIME_BUCKETS:
                stats = self.collector.stats_by_coin[coin].get(bucket_name)
                if stats and stats.count > 0:
                    val = stats.avg_yes * 100
                    color = Colors.BRIGHT_RED if val < 10 else (Colors.YELLOW if val < 30 else Colors.WHITE)
                    row += f" {c(color)}{val:>11.1f}%{c(Colors.RESET)}"
                else:
                    row += f" {c(Colors.DIM)}{'—':>12}{c(Colors.RESET)}"
            lines.append(row)
        
        # Волатильность
        lines.append("")
        lines.append(f"  {c(Colors.BRIGHT_YELLOW)}📉 Волатильность (std dev):{c(Colors.RESET)}")
        for coin in COINS.keys():
            if coin not in self.collector.stats_by_coin:
                continue
            row = f"  {coin:<10}"
            for _, _, bucket_name in TIME_BUCKETS:
                stats = self.collector.stats_by_coin[coin].get(bucket_name)
                if stats and stats.count > 10:
                    val = (stats.yes_volatility + stats.no_volatility) / 2 * 100
                    color = Colors.BRIGHT_RED if val > 10 else (Colors.YELLOW if val > 5 else Colors.GREEN)
                    row += f" {c(color)}{val:>11.2f}%{c(Colors.RESET)}"
                else:
                    row += f" {c(Colors.DIM)}{'—':>12}{c(Colors.RESET)}"
            lines.append(row)
        
        # Dust <10% frequency
        lines.append("")
        lines.append(f"  {c(Colors.BRIGHT_CYAN)}💎 DUST (<10%) частота:{c(Colors.RESET)}")
        for coin in COINS.keys():
            if coin not in self.collector.stats_by_coin:
                continue
            row = f"  {coin:<10}"
            for _, _, bucket_name in TIME_BUCKETS:
                stats = self.collector.stats_by_coin[coin].get(bucket_name)
                if stats and stats.count > 0:
                    val = stats.dust_rate(0.10)
                    color = Colors.BRIGHT_GREEN if val > 20 else (Colors.YELLOW if val > 5 else Colors.DIM)
                    row += f" {c(color)}{val:>11.1f}%{c(Colors.RESET)}"
                else:
                    row += f" {c(Colors.DIM)}{'—':>12}{c(Colors.RESET)}"
            lines.append(row)
        
        # PONR 80% frequency
        lines.append("")
        lines.append(f"  {c(Colors.BRIGHT_MAGENTA)}🎯 PONR (≥80%) частота:{c(Colors.RESET)}")
        for coin in COINS.keys():
            if coin not in self.collector.stats_by_coin:
                continue
            row = f"  {coin:<10}"
            for _, _, bucket_name in TIME_BUCKETS:
                stats = self.collector.stats_by_coin[coin].get(bucket_name)
                if stats and stats.count > 0:
                    val = stats.ponr_rate(0.80)
                    color = Colors.BRIGHT_GREEN if val > 50 else (Colors.YELLOW if val > 20 else Colors.DIM)
                    row += f" {c(color)}{val:>11.1f}%{c(Colors.RESET)}"
                else:
                    row += f" {c(Colors.DIM)}{'—':>12}{c(Colors.RESET)}"
            lines.append(row)
        
        # Записей
        lines.append("")
        lines.append(f"  {c(Colors.DIM)}📝 Записей:{c(Colors.RESET)}")
        for coin in COINS.keys():
            if coin not in self.collector.stats_by_coin:
                continue
            row = f"  {coin:<10}"
            for _, _, bucket_name in TIME_BUCKETS:
                stats = self.collector.stats_by_coin[coin].get(bucket_name)
                row += f" {c(Colors.DIM)}{stats.count if stats else 0:>12}{c(Colors.RESET)}"
            lines.append(row)
        
        # Футер
        lines.append("")
        lines.append(f"{c(Colors.BRIGHT_CYAN)}{'═' * 120}{c(Colors.RESET)}")
        lines.append(f"  {c(Colors.DIM)}💾 {self.collector._get_data_file()} | ⌨️ Ctrl+C для выхода{c(Colors.RESET)}")
        lines.append("")
        
        return "\n".join(lines)
    
    def refresh(self, clear: bool = True):
        if clear:
            os.system('cls' if os.name == 'nt' else 'clear')
        print(self.render())


class MarketAnalyzer:
    """Главный класс v2.0."""
    
    def __init__(self, show_ui: bool = True, data_dir: str = "analyzer_data"):
        self.show_ui = show_ui
        self.collector = DataCollector(data_dir)
        self.ui = AnalyzerUI(self.collector) if show_ui else None
        self.running = False
        
        signal.signal(signal.SIGINT, self._signal_handler)
        signal.signal(signal.SIGTERM, self._signal_handler)
    
    def _signal_handler(self, signum, frame):
        print("\n[!] Остановка...")
        self.running = False
    
    def run(self):
        print("[*] Запуск Market Analyzer v2.0...")
        
        self.collector.discovery.discover_markets()
        
        if not self.collector.discovery.markets:
            print("[!] Рынки не найдены! Проверьте интернет-соединение.")
            return
        
        self.running = True
        last_hour_check = time.time()
        last_stats_save = time.time()
        last_ui_refresh = 0
        
        print(f"[+] Начинаю сбор данных (интервал: {PRICE_UPDATE_INTERVAL}с)...")
        
        while self.running:
            try:
                records = self.collector.collect_once()
                
                if records:
                    self.collector.save_records(records)
                    if self.ui:
                        self.ui.update_current_prices(records)
                
                if self.ui and time.time() - last_ui_refresh >= 1:
                    last_ui_refresh = time.time()
                    self.ui.refresh(clear=True)
                
                if time.time() - last_hour_check > 30:
                    last_hour_check = time.time()
                    
                    any_expired = any(
                        m.time_to_expiry_minutes <= 0 
                        for m in self.collector.discovery.markets.values()
                    )
                    
                    if any_expired:
                        print("\n[*] Смена часа...")
                        self.collector.discovery.discover_markets()
                
                if time.time() - last_stats_save > 300:
                    last_stats_save = time.time()
                    self.collector.save_stats()
                
                time.sleep(0.5)
                
            except KeyboardInterrupt:
                break
            except Exception as e:
                print(f"[!] Ошибка: {e}")
                import traceback
                traceback.print_exc()
                time.sleep(5)
        
        print("\n[*] Сохранение...")
        self.collector.save_stats()
        print(f"[+] Записей: {self.collector.total_records}")
        print(f"[+] Часов: {len(self.collector.hour_outcomes)}")
        print(f"[+] Файл: {self.collector._get_data_file()}")


def show_stats_only(data_dir: str = "analyzer_data"):
    collector = DataCollector(data_dir)
    collector.discovery.discover_markets()
    ui = AnalyzerUI(collector)
    ui.refresh(clear=True)


def main():
    parser = argparse.ArgumentParser(
        description="Polymarket Market Analyzer v2.0",
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog="""
Примеры:
  python market_analyzer_v2.py              # Сбор + UI
  python market_analyzer_v2.py --no-ui      # Только сбор
  python market_analyzer_v2.py --stats-only # Показать статистику

Новые возможности v2.0:
  - PONR (Point of No Return) анализ
  - Reversal tracking из dust
  - Momentum и Velocity
  - Streak анализ (серии UP/DOWN)
  - Real-time корреляции
  - Расширенные dust уровни
        """
    )
    
    parser.add_argument("--no-ui", action="store_true", help="Без UI")
    parser.add_argument("--stats-only", action="store_true", help="Только статистика")
    parser.add_argument("--data-dir", type=str, default="analyzer_data", help="Папка данных")
    
    args = parser.parse_args()
    
    if args.stats_only:
        show_stats_only(args.data_dir)
    else:
        analyzer = MarketAnalyzer(show_ui=not args.no_ui, data_dir=args.data_dir)
        analyzer.run()


if __name__ == "__main__":
    main()

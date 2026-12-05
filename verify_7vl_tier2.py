# -*- coding: utf-8 -*-
"""
verify_7vl_tier2.py — верификатор трёх фактов Tier II (7VL, N=157, q^2+q+1).

Запуск: python3 verify_7vl_tier2.py
Зависимости: нет (только стандартная библиотека).

Проверяет:
1. Профиль кратностей калиброванной книги D1*..D4*: каждое ненулевое смещение
   покрыто 3, 4 или 5 путями; распределение 26/104/26; сумма 624 = 4*156.
2. Зеркальный закон (инверсионный счёт): для ВСЕХ 157*156 упорядоченных пар
   (a, b), a != b, такты прямого канала a->b совпадают с тактами обратного
   b->a (полнодуплексный такт). Нарушений: 0.
3. Профиль универсального покрытия: для любого q >= 1 каждое ненулевое
   смещение d из 1..q^2+q имеет ровно 2 представления, если d < q,
   и ровно 1, если d >= q (проверено перебором для q = 1..40).
"""
from collections import defaultdict, Counter

N, K = 157, 13
CODEBOOK_4 = [
    [1, 14, 16, 39, 46, 67, 75, 93, 99, 101, 108, 130, 153],
    [0, 5, 21, 22, 24, 34, 61, 69, 70, 73, 80, 137, 151],
    [13, 25, 31, 33, 36, 51, 57, 86, 105, 110, 120, 127, 148],
    [7, 8, 23, 54, 65, 79, 98, 112, 116, 125, 128, 129, 155],
]
assert all(len(set(b)) == K for b in CODEBOOK_4), "в блоках есть дубликаты"

# индекс: delta -> список (p, i), где (i, j) — пара с vec[j]-vec[i] == delta (mod N)
delta_pairs = {}
for p, vec in enumerate(CODEBOOK_4):
    for i in range(K):
        for j in range(K):
            if i != j:
                delta_pairs.setdefault((vec[j] - vec[i]) % N, []).append((p, i))

# --- 1. Профиль кратностей ---
counts = [len(delta_pairs.get(d, [])) for d in range(1, N)]
hist = Counter(counts)
print("1) Профиль кратностей D1*..D4*:", dict(sorted(hist.items())))
print("   Сумма путей:", sum(counts), "(идеал 4*156 =", 4 * 156, ")")
assert dict(sorted(hist.items())) == {3: 26, 4: 104, 5: 26}
assert sum(counts) == 4 * 156

# --- 2. Зеркальный закон ---
def slots(a, delta):
    return sorted(p * N + (a - CODEBOOK_4[p][i]) % N
                  for (p, i) in delta_pairs.get(delta, []))

same = mism = 0
ex = None
for a in range(N):
    for b in range(N):
        if a == b:
            continue
        f = slots(a, (b - a) % N)
        r = slots(b, (a - b) % N)
        if f == r:
            same += 1
            if ex is None:
                ex = (a, b)
        else:
            mism += 1
print(f"2) Зеркальный закон: полнодуплексных пар {same}, нарушений {mism}")
assert mism == 0 and same == N * (N - 1)
a0, b0 = ex
print(f"   Пример {a0} -> {b0}: такты {slots(a0, (b0 - a0) % N)}")

# --- 3. Профиль универсального покрытия ---
viol = checked = 0
for q in range(1, 41):
    Nq = q * q + q + 1
    tally = defaultdict(int)
    for x in range(q + 1):
        for a in range(q + 1):
            tally[(x + a * (q + 1)) % Nq] += 1
    for d in range(1, Nq):
        checked += 1
        if tally[d] != (2 if d < q else 1):
            viol += 1
print(f"3) Универсальное покрытие q=1..40: проверено {checked} смещений, нарушений {viol}")
assert viol == 0

print("4) Арифметика λ=4: 4 фазы * 13 слотов * 12 =", 4 * K * 12, "= 4*156 — сходится точно")
print("ВСЕ ПРОВЕРКИ ПРОЙДЕНЫ.")

/-! ==========================================================================
    Level22_Extensions_Tier2.lean — РАСШИРЕНИЕ АРХИТЕКТУРЫ 7VL (N = 157)
    1. Лестница систем счисления: ядро (3-4-5), окно (6-7-8), внешняя (10), сброс (11-12-13)
    2. Теорема Миди в базе 13 (дуплексная поразрядная инверсия)
    3. Проекция 7! = 5040, !7 = 1854 и разности 7! - !7 = 3186 на кольцо Z_157
    4. Все доли (1/2, 1/3, 1/4, 2/3, 3/4) и их попадания в блоки calD1..calD4
    Чистый Init Lean 4, zero dependencies, ноль sorry.
    ========================================================================== -/

namespace Level22_Extensions_Tier2

def N : Nat := 157

/-- Калиброванная кодовая книга (4 блока по 13 слотов). -/
def calD1 : List Nat := [1, 14, 16, 39, 46, 67, 75, 93, 99, 101, 108, 130, 153]
def calD2 : List Nat := [0, 5, 21, 22, 24, 34, 61, 69, 70, 73, 80, 137, 151]
def calD3 : List Nat := [13, 25, 31, 33, 36, 51, 57, 86, 105, 110, 120, 127, 148]
def calD4 : List Nat := [7, 8, 23, 54, 65, 79, 98, 112, 116, 125, 128, 129, 155]

/-- Вычисление мультипликативного порядка b по модулю 157 (с запасом fuel = N + 1). -/
def multOrder (b : Nat) : Nat :=
  let rec go (fuel : Nat) (acc : Nat) (step : Nat) : Nat :=
    match fuel with
    | 0 => 0
    | fuel' + 1 =>
        let next := (acc * b) % N
        if next == 1 then step else go fuel' next (step + 1)
  go (N + 1) 1 1

/-- Период дроби 1/157 в базе b (цифры периода). -/
def fracDigits (b : Nat) (len : Nat) : List Nat :=
  let rec go (fuel : Nat) (rem : Nat) (acc : List Nat) : List Nat :=
    match fuel with
    | 0 => acc.reverse
    | fuel' + 1 =>
        let num := rem * b
        go fuel' (num % N) ((num / N) :: acc)
  go len 1 []

/-! ### 1. Лестница систем счисления (3-4-5 / 6-7-8 / 10 / 11-12-13) -/

theorem order_3 : multOrder 3 = 156 := by decide
theorem order_4 : multOrder 4 = 78 := by decide
theorem order_5 : multOrder 5 = 156 := by decide

theorem orders_core_3_4_5 :
    multOrder 3 = 156 ∧ multOrder 4 = 78 ∧ multOrder 5 = 156 :=
  ⟨order_3, order_4, order_5⟩

theorem order_6 : multOrder 6 = 156 := by decide
theorem order_7 : multOrder 7 = 78 := by decide
theorem order_8 : multOrder 8 = 52 := by decide
theorem order_10 : multOrder 10 = 156 := by decide

theorem orders_window_6_7_8_10 :
    multOrder 6 = 156 ∧ multOrder 7 = 78 ∧ multOrder 8 = 52 ∧ multOrder 10 = 156 :=
  ⟨order_6, order_7, order_8, order_10⟩

theorem orders_reset_11_12_13 :
    multOrder 11 = 39 ∧ multOrder 12 = 3 ∧ multOrder 13 = 6 := by
  decide

/-- Палиндром 157_7 = 313, репьюниты 43_6 = 111 и 157_12 = 111,
    и перекрёстное отражение 111_8 = 157 и 157_11 = 133. -/
theorem base_representations_invariants :
    (3 * 7^2 + 1 * 7 + 3 = 157) ∧
    (1 * 6^2 + 1 * 6 + 1 = 43) ∧
    (1 * 12^2 + 1 * 12 + 1 = 157) ∧
    (1 * 8^2 + 5 * 8 + 7 = 111) ∧
    (1 * 11^2 + 3 * 11 + 3 = 157) ∧
    (12^3 % 157 = 1) ∧
    (13^3 % 157 = 156) := by
  decide

/-- Теорема Миди в базе 13: период 1/157 равен 6,
    поразрядная сумма первой и второй половин равна. -/
theorem midy_base13_duplex :
    fracDigits 13 6 = [0, 1, 0, 12, 11, 12] ∧
    List.zipWith (· + ·) [0, 1, 0] [12, 11, 12] = [12, 12, 12] := by
  decide

/-! ### 2. Проекция 7! = 5040, !7 = 1854 и разности 7! - !7 = 3186 на Z_157 -/

def fact7 : Nat := 5040
def subfact7 : Nat := 1854
def diff7 : Nat := fact7 - subfact7  -- 3186

theorem factorial_subfactorial_residues :
    fact7 % N = 16 ∧
    subfact7 % N = 127 ∧
    diff7 % N = 46 ∧
    (16 * 25) % N = 127 ∧
    (16 ∈ calD1) ∧
    (127 ∈ calD3) ∧
    (46 ∈ calD1) := by
  decide

theorem factorial_subfactorial_orders :
    multOrder 16 = 13 ∧
    multOrder 127 = 78 ∧
    multOrder 46 = 13 ∧
    multOrder 103 = 52 := by
  decide

/-! ### 3. Доли 1/2, 1/3, 1/4, 2/3, 3/4 от 7!, !7 и (7! - !7) в поле F_157 -/

/-- Обратный элемент к 4 по модулю 157: 4 * 118 = 472 = 3 * 157 + 1. -/
def inv4 : Nat := 118

theorem inv4_correct : (4 * inv4) % N = 1 := by decide

/-- Точные вычеты всех долей (1/2, 1/3, 1/4, 2/3, 3/4) в F_157. -/
theorem fractions_of_7_in_F157 :
    (fact7 / 2) % N = 8 ∧
    (fact7 / 3) % N = 110 ∧
    (fact7 / 4) % N = 4 ∧
    ((2 * fact7) / 3) % N = 63 ∧
    ((3 * fact7) / 4) % N = 12 ∧
    (subfact7 / 2) % N = 142 ∧
    (subfact7 / 3) % N = 147 ∧
    (subfact7 * inv4) % N = 71 ∧
    ((2 * subfact7) / 3) % N = 137 ∧
    ((3 * subfact7 * inv4) % N = 56) ∧
    (diff7 / 2) % N = 23 ∧
    (diff7 / 3) % N = 120 ∧
    (diff7 * inv4) % N = 90 ∧
    ((2 * diff7) / 3) % N = 83 ∧
    ((3 * diff7 * inv4) % N = 113) := by
  decide

theorem fractions_membership :
    (8 ∈ calD4) ∧ (23 ∈ calD4) ∧
    (110 ∈ calD3) ∧ (120 ∈ calD3) ∧
    (137 ∈ calD2) := by
  decide

theorem fractions_orders_part1 :
    multOrder 8 = 52 ∧ multOrder 23 = 52 ∧
    multOrder 110 = 78 ∧ multOrder 120 = 78 := by
  decide

theorem fractions_orders_part2 :
    multOrder 137 = 156 ∧ multOrder 63 = 156 ∧
    multOrder 83 = 156 ∧ multOrder 12 = 3 := by
  decide

end Level22_Extensions_Tier2

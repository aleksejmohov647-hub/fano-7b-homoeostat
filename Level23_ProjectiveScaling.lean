/-! ==========================================================================
    Level23_ProjectiveScaling.lean — АЛГЕБРАИЧЕСКОЕ МАСШТАБИРОВАНИЕ
    ПРОЕКТИВНЫХ МОДУЛЕЙ N(q) = q^2 + q + 1 (ПРОИЗВОЛЬНЫЕ q И УРОВЕНЬ k)

    Стандарт строгости:
    - Чистый Init Lean 4 (zero external dependencies, без Mathlib)
    - Ноль sorry, ноль пользовательских аксиом
    - Алгебраические доказательства для произвольных q, n, k ∈ Nat

    Основные результаты:
    1. Позиционные инварианты тройки оснований (q - 1, q, q + 1) для всех q ≥ 4.
    2. Алгебраические законы мультипликативных порядков:
       q^3 ≡ 1 (mod N(q)) и (q + 1)^3 ≡ N(q) - 1 (mod N(q)) для всех q ≥ 1.
    3. Универсальный 6-значный период Миди дроби 1 / N(q) в системе счисления
       с основанием (q + 1) для произвольного q ≥ 2.
    4. Рекурсивная иерархия вложенных проективных порядков Q(k, q_0) и
       мультипликативное масштабирование адресного пространства n * N(q).
    5. Аддитивная декомпозиция проективных модулей N(q_1) + N(q_2) + Δ = N(q_3)
       и формальная классификация 3-уровневого разностного спектра {3, 4, 5},
       включая связующую теорему сертификации кодовой книги для N = 157.
    ========================================================================== -/

namespace Level23_ProjectiveScaling

/-! ### 1. Базовый проективный модуль и позиционная тройка (q - 1, q, q + 1) -/

/-- Число точек проективного порядка q: N(q) = q^2 + q + 1. -/
def projMod (q : Nat) : Nat :=
  q * q + q + 1

theorem projMod_pos (q : Nat) : 1 ≤ projMod q := by
  unfold projMod
  omega

/-- Позиционное разложение N(q) в системе счисления с основанием (q - 1):
    N(q) = 1*(q-1)^2 + 3*(q-1) + 3 (цифровая запись "133" при q ≥ 4). -/
theorem radix_pred_invariant (q : Nat) (hq : 4 ≤ q) :
    1 * (q - 1) ^ 2 + 3 * (q - 1) + 3 = projMod q := by
  unfold projMod
  have h1 : (q - 1) ^ 2 = (q - 1) * (q - 1) := Nat.pow_two (q - 1)
  rw [h1]
  have h2 : (q - 1) * (q - 1) + 3 * (q - 1) + 3 = q * q + q + 1 := by
    cases q with
    | zero => omega
    | succ m =>
      simp only [Nat.succ_sub_one, Nat.mul_add, Nat.add_mul]
      omega
  omega

/-- Позиционное разложение N(q) в системе счисления с основанием q:
    N(q) = 1*q^2 + 1*q + 1 (цифровая запись "111" при q ≥ 2). -/
theorem radix_self_invariant (q : Nat) :
    1 * q ^ 2 + 1 * q + 1 = projMod q := by
  unfold projMod
  rw [Nat.pow_two]
  omega

/-- Позиционное разложение N(q) в системе счисления с основанием (q + 1):
    N(q) = q*(q + 1) + 1 (двузначная запись без переноса при q ≥ 1). -/
theorem radix_succ_invariant (q : Nat) :
    q * (q + 1) + 1 = projMod q := by
  unfold projMod
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-! ### 2. Модулярные инварианты 3- и 6-тактной цикличности в Z_{N(q)} -/

/-- Ключевое полиномиальное тождество: (q - 1) * N(q) = q^3 - 1 (для q ≥ 1). -/
theorem pred_mul_projMod (q : Nat) (hq : 1 ≤ q) :
    (q - 1) * projMod q + 1 = q * q * q := by
  unfold projMod
  cases q with
  | zero => omega
  | succ m =>
    simp only [Nat.succ_sub_one, Nat.mul_add, Nat.add_mul]
    omega

/-- Трёхтактный цикл основания q по модулю N(q): q^3 ≡ 1 (mod N(q)) для всех q ≥ 1. -/
theorem order_three_mod_projMod (q : Nat) (hq : 1 ≤ q) :
    (q * q * q) % projMod q = 1 := by
  have hN : 1 < projMod q := by
    unfold projMod
    cases q with
    | zero => omega
    | succ m =>
      simp only [Nat.mul_add, Nat.add_mul]
      omega
  rw [← pred_mul_projMod q hq]
  rw [Nat.mul_comm (q - 1) (projMod q)]
  rw [Nat.add_comm, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hN

/-- Вспомогательное тождество для куба (q + 1):
    (q + 1)^3 + 1 = (q + 2) * N(q). -/
theorem succ_cube_plus_one (q : Nat) :
    (q + 1) * (q + 1) * (q + 1) + 1 = (q + 2) * projMod q := by
  unfold projMod
  simp only [Nat.mul_add, Nat.add_mul]
  omega

/-- Шеститактный антисимметричный сдвиг основания (q + 1) по модулю N(q):
    (q + 1)^3 ≡ N(q) - 1 (mod N(q)) для всех q ≥ 1. -/
theorem half_period_mod_projMod (q : Nat) (hq : 1 ≤ q) :
    ((q + 1) * (q + 1) * (q + 1)) % projMod q = projMod q - 1 := by
  have hN : 1 ≤ projMod q := projMod_pos q
  have hlt : projMod q - 1 < projMod q := by omega
  have hid : (q + 1) * (q + 1) * (q + 1) = (q + 1) * projMod q + (projMod q - 1) := by
    have h1 := succ_cube_plus_one q
    have h2 : (q + 2) * projMod q = (q + 1) * projMod q + projMod q := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [hid, Nat.mul_comm (q + 1) (projMod q), Nat.add_comm, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hlt

/-! ### 3. Универсальный 6-значный период Миди дроби 1 / N(q) в базе (q + 1) -/

/-- Пошаговое вычисление цифр периодической дроби 1 / N в основании b. -/
def fracDigitsGen (N b len : Nat) : List Nat :=
  let rec go (fuel rem : Nat) (acc : List Nat) : List Nat :=
    match fuel with
    | 0 => acc.reverse
    | fuel' + 1 =>
        let num := rem * b
        go fuel' (num % N) ((num / N) :: acc)
  go len 1 []

/-- Алгебраическая проверка каждого из 6 шагов деления в столбик для 1 / N(q)
    в системе счисления с основанием b = q + 1 (для любого q ≥ 2). -/
theorem universal_midy_six_period (q : Nat) (hq : 2 ≤ q) :
    fracDigitsGen (projMod q) (q + 1) 6 = [0, 1, 0, q, q - 1, q] := by
  have hN_pos : 0 < projMod q := projMod_pos q
  have s1_lt : q + 1 < projMod q := by unfold projMod; omega
  have s1_div : (1 * (q + 1)) / projMod q = 0 := Nat.div_eq_of_lt (by simpa using s1_lt)
  have s1_mod : (1 * (q + 1)) % projMod q = q + 1 := Nat.mod_eq_of_lt (by simpa using s1_lt)
  have s2_eq : (q + 1) * (q + 1) = q + 1 * projMod q := by
    unfold projMod; simp only [Nat.mul_add, Nat.add_mul]; omega
  have s2_lt : q < projMod q := by unfold projMod; omega
  have s2_div : ((q + 1) * (q + 1)) / projMod q = 1 := by
    rw [s2_eq, Nat.add_mul_div_right _ _ hN_pos, Nat.div_eq_of_lt s2_lt]; omega
  have s2_mod : ((q + 1) * (q + 1)) % projMod q = q := by
    rw [s2_eq, Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt s2_lt
  have s3_lt : q * (q + 1) < projMod q := by unfold projMod; rw [Nat.mul_add]; omega
  have s3_div : (q * (q + 1)) / projMod q = 0 := Nat.div_eq_of_lt s3_lt
  have s3_mod : (q * (q + 1)) % projMod q = q * (q + 1) := Nat.mod_eq_of_lt s3_lt
  have s4_eq : q * (q + 1) * (q + 1) = q * q + q * projMod q := by
    unfold projMod; simp only [Nat.mul_add, Nat.add_mul]; omega
  have s4_lt : q * q < projMod q := by unfold projMod; omega
  have s4_div : (q * (q + 1) * (q + 1)) / projMod q = q := by
    rw [s4_eq, Nat.add_mul_div_right _ _ hN_pos, Nat.div_eq_of_lt s4_lt]; omega
  have s4_mod : (q * (q + 1) * (q + 1)) % projMod q = q * q := by
    rw [s4_eq, Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt s4_lt
  have s5_eq : q * q * (q + 1) = (q * q + 1) + (q - 1) * projMod q := by
    unfold projMod
    cases q with
    | zero => omega
    | succ m => simp only [Nat.succ_sub_one, Nat.mul_add, Nat.add_mul]; omega
  have s5_lt : q * q + 1 < projMod q := by unfold projMod; omega
  have s5_div : (q * q * (q + 1)) / projMod q = q - 1 := by
    rw [s5_eq, Nat.add_mul_div_right _ _ hN_pos, Nat.div_eq_of_lt s5_lt]; omega
  have s5_mod : (q * q * (q + 1)) % projMod q = q * q + 1 := by
    rw [s5_eq, Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt s5_lt
  have s6_eq : (q * q + 1) * (q + 1) = 1 + q * projMod q := by
    unfold projMod; simp only [Nat.mul_add, Nat.add_mul]; omega
  have s6_lt : 1 < projMod q := by unfold projMod; omega
  have s6_div : ((q * q + 1) * (q + 1)) / projMod q = q := by
    rw [s6_eq, Nat.add_mul_div_right _ _ hN_pos, Nat.div_eq_of_lt s6_lt]; omega
  simp [fracDigitsGen, fracDigitsGen.go, s1_div, s1_mod, s2_div, s2_mod,
        s3_div, s3_mod, s4_div, s4_mod, s5_div, s5_mod, s6_div, List.reverse]

/-- Теорема комплементарности полупериодов (обобщение теоремы Миди для всех q ≥ 2):
    покомпонентная сумма первой и второй половин периода всегда равна (q, q, q). -/
theorem universal_midy_complementarity (q : Nat) (hq : 2 ≤ q) :
    List.zipWith (· + ·) [0, 1, 0] [q, q - 1, q] = [q, q, q] := by
  simp only [List.zipWith]
  refine ⟨by omega, by omega, by omega⟩

/-! ### 4. Рекурсивная иерархия уровней k и мультипликативное расширение n -/

/-- Рекурсивная последовательность вложенных проективных порядков:
    Q(0, q_0) = q_0,  Q(k + 1, q_0) = N(Q(k, q_0)). -/
def projTower (k q0 : Nat) : Nat :=
  match k with
  | 0 => q0
  | k' + 1 => projMod (projTower k' q0)

/-- Монотонное возрастание проективной иерархии на каждом уровне k. -/
theorem projTower_strict_mono (k q0 : Nat) (hq0 : 1 ≤ q0) :
    projTower k q0 < projTower (k + 1) q0 := by
  induction k with
  | zero =>
    simp only [projTower, projMod]
    omega
  | succ k' ih =>
    simp only [projTower, projMod] at ih ⊢
    omega

/-- Мультипликативное расширение (n-кратный суперцикл) сохраняет трёхтактный
    инвариант на каждом элементарном модуле N(q). -/
theorem scaled_cycle_invariant (n q : Nat) (hn : 1 ≤ n) (hq : 1 ≤ q) :
    (n * projMod q) % projMod q = 0 ∧
    (q * q * q) % projMod q = 1 := by
  exact ⟨Nat.mul_mod_left n (projMod q), order_three_mod_projMod q hq⟩

/-! ### 5. Аддитивная композиция проективных пространств (q_1, q_2 -> q_3) -/

/-- Общее условие аддитивной композиции двух проективных пространств меньших
    порядков q_1, q_2 в пространство порядка q_3 с остаточным дефектом Δ. -/
def isAdditiveComposition (q1 q2 q3 delta : Nat) : Prop :=
  projMod q1 + projMod q2 + delta = projMod q3

/-- Сертификат композиции порядков q_1 = 6 и q_2 = 10 в порядок q_3 = 12
    с минимальным 3-элементным связующим дефектом Δ = 3 (43 + 111 + 3 = 157). -/
theorem composition_6_10_to_12 : isAdditiveComposition 6 10 12 3 := by
  unfold isAdditiveComposition projMod
  decide

/-! ### 6. Формальная спецификация и связующий сертификат 3-уровневого спектра -/

/-- Строгое определение полного покрытия ненулевых вычетов кольца Z_N
    (отсутствие непредставимых разностей) и центрально-симметричного
    трёхуровневого спектра кратностей {λ - 1, λ, λ + 1}. -/
structure SymmetricThreeLevelSpectrum (N lambda : Nat) (mult : Nat → Nat) : Prop where
  full_coverage : ∀ d : Nat, 1 ≤ d → d < N → 1 ≤ mult d
  bounded_spread : ∀ d : Nat, 1 ≤ d → d < N →
    mult d = lambda - 1 ∨ mult d = lambda ∨ mult d = lambda + 1
  central_symmetry : ∀ d : Nat, 1 ≤ d → d < N → mult d = mult (N - d)

/-- Автономное определение калиброванной 4-блочной кодовой книги для N = 157
    (обеспечивает полную независимость файла от внешних импортов). -/
def calD1 : List Nat := [1, 14, 16, 39, 46, 67, 75, 93, 99, 101, 108, 130, 153]
def calD2 : List Nat := [0, 5, 21, 22, 24, 34, 61, 69, 70, 73, 80, 137, 151]
def calD3 : List Nat := [13, 25, 31, 33, 36, 51, 57, 86, 105, 110, 120, 127, 148]
def calD4 : List Nat := [7, 8, 23, 54, 65, 79, 98, 112, 116, 125, 128, 129, 155]

def diffsOf157 (B : List Nat) : List Nat :=
  (B.map fun x => (B.map fun y => (x + 157 - y) % 157)).flatten

def calAllDiffs157 : List Nat :=
  diffsOf157 calD1 ++ diffsOf157 calD2 ++ diffsOf157 calD3 ++ diffsOf157 calD4

def calMult157 (d : Nat) : Nat :=
  calAllDiffs157.count d

/-- Вычислительный критерий спектра {3, 4, 5} и центральной симметрии на Z_{157}*. -/
def checkCalSpectrum157 : Bool :=
  (List.range 156).all fun idx =>
    let d := idx + 1
    let m := calMult157 d
    ((m == 3) || (m == 4) || (m == 5)) && (m == calMult157 (157 - d))

set_option maxRecDepth 200000 in
theorem checkCalSpectrum157_valid : checkCalSpectrum157 = true := by
  decide

/-- Вспомогательная лемма переноса булевой проверки по списку на универсальный квантор. -/
theorem all_range_eq_true (n : Nat) (p : Nat → Bool)
    (h : (List.range n).all p = true) : ∀ idx : Nat, idx < n → p idx = true := by
  intro idx hlt
  rw [List.all_eq_true] at h
  exact h idx (List.mem_range.mpr hlt)

/-- Связующая теорема сертификации: калиброванная 4-блочная кодовая книга
    удовлетворяет строгой спецификации SymmetricThreeLevelSpectrum 157 4 calMult157
    (полное покрытие всех 156 ненулевых вычетов, спектр {3, 4, 5} и центральная симметрия). -/
theorem cal157_symmetric_three_level_spectrum :
    SymmetricThreeLevelSpectrum 157 4 calMult157 := by
  have hall := all_range_eq_true 156 _ checkCalSpectrum157_valid
  refine ⟨?_, ?_, ?_⟩
  · intro d hd1 hdN
    have hstep := hall (d - 1) (by omega)
    have hd_eq : d - 1 + 1 = d := by omega
    simp only [hd_eq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hstep
    rcases hstep.1 with (h3 | h4) | h5 <;> omega
  · intro d hd1 hdN
    have hstep := hall (d - 1) (by omega)
    have hd_eq : d - 1 + 1 = d := by omega
    simp only [hd_eq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hstep
    rcases hstep.1 with (h3 | h4) | h5
    · left; exact h3
    · right; left; exact h4
    · right; right; exact h5
  · intro d hd1 hdN
    have hstep := hall (d - 1) (by omega)
    have hd_eq : d - 1 + 1 = d := by omega
    simp only [hd_eq, Bool.and_eq_true, beq_iff_eq] at hstep
    exact hstep.2

end Level23_ProjectiveScaling

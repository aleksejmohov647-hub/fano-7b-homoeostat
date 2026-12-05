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
       мультипликативное расширение адресного пространства n * N(q).
    5. Аддитивная декомпозиция проективных модулей N(q_1) + N(q_2) + Δ = N(q_3)
       и формальная классификация 3-уровневого разностного спектра {3, 4, 5}.
    6. Линейный закон спектрального баланса и конструктивные сертификаты для
       N(12) = 157 (профиль 26/104/26) и N(13) = 183 (профиль 26/130/26).
    ========================================================================== -/

namespace Level23_ProjectiveScaling

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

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
  cases q with
  | zero => omega
  | succ m =>
    simp only [Nat.succ_sub_one, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
    omega

/-- Позиционное разложение N(q) в системе счисления с основанием q:
    N(q) = 1*q^2 + 1*q + 1 (цифровая запись "111" при q ≥ 2). -/
theorem radix_self_invariant (q : Nat) :
    1 * q ^ 2 + 1 * q + 1 = projMod q := by
  unfold projMod
  rw [Nat.pow_two, Nat.one_mul, Nat.one_mul]

/-- Позиционное разложение N(q) в системе счисления с основанием (q + 1):
    N(q) = q*(q + 1) + 1 (двузначная запись без переноса при q ≥ 1). -/
theorem radix_succ_invariant (q : Nat) :
    q * (q + 1) + 1 = projMod q := by
  unfold projMod
  rw [Nat.mul_add, Nat.mul_one]

/-! ### 2. Модулярные инварианты 3- и 6-тактной цикличности в Z_{N(q)} -/

/-- Ключевое полиномиальное тождество: (q - 1) * N(q) = q^3 - 1 (для q ≥ 1). -/
theorem pred_mul_projMod (q : Nat) (hq : 1 ≤ q) :
    (q - 1) * projMod q + 1 = q * q * q := by
  unfold projMod
  cases q with
  | zero => omega
  | succ m =>
    simp only [Nat.succ_sub_one, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
    omega

/-- Трёхтактный цикл основания q по модулю N(q): q^3 ≡ 1 (mod N(q)) для всех q ≥ 1. -/
theorem order_three_mod_projMod (q : Nat) (hq : 1 ≤ q) :
    (q * q * q) % projMod q = 1 := by
  have hN : 1 < projMod q := by
    unfold projMod
    cases q with
    | zero => omega
    | succ m =>
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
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
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
  omega

/-- Шеститактный антисимметричный сдвиг основания (q + 1) по модулю N(q):
    (q + 1)^3 ≡ N(q) - 1 (mod N(q)) для всех q ≥ 1. -/
theorem half_period_mod_projMod (q : Nat) (_hq : 1 ≤ q) :
    ((q + 1) * (q + 1) * (q + 1)) % projMod q = projMod q - 1 := by
  have hN : 1 ≤ projMod q := projMod_pos q
  have hlt : projMod q - 1 < projMod q := by omega
  have hid : (q + 1) * (q + 1) * (q + 1) = (q + 1) * projMod q + (projMod q - 1) := by
    have h1 := succ_cube_plus_one q
    have h2 : (q + 2) * projMod q = (q + 1) * projMod q + projMod q := by
      simp only [Nat.add_mul, Nat.one_mul]
      omega
    omega
  rw [hid, Nat.mul_comm (q + 1) (projMod q), Nat.add_comm, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hlt

/-! ### 3. Универсальный 6-значный период Миди дроби 1 / N(q) в базе (q + 1) -/

/-- Вспомогательная рекурсия для вычисления цифр периодической дроби 1 / N в основании b. -/
def fracDigitsGo (N b fuel rem : Nat) (acc : List Nat) : List Nat :=
  match fuel with
  | 0 => acc.reverse
  | fuel' + 1 =>
      let num := rem * b
      fracDigitsGo N b fuel' (num % N) ((num / N) :: acc)

/-- Пошаговое вычисление цифр периодической дроби 1 / N в основании b. -/
def fracDigitsGen (N b len : Nat) : List Nat :=
  fracDigitsGo N b len 1 []

/-- Алгебраическая проверка каждого из 6 шагов деления в столбик для 1 / N(q)
    в системе счисления с основанием b = q + 1 (для любого q ≥ 2):
    Остатки: 1 -> (q+1) -> (q^2+2q+1) -> q -> q^2+q -> q^2 -> 1
    Цифры:   0 ->   0   ->      1      -> 0 ->   q   -> q-1 -> q (сдвиг на 1 разряд). -/
theorem universal_midy_six_period (q : Nat) (hq : 2 ≤ q) :
    fracDigitsGen (projMod q) (q + 1) 6 = [0, 1, 0, q, q - 1, q] := by
  have hN_pos : 0 < projMod q := projMod_pos q
  have hq2 : q ≤ q * q := Nat.le_mul_self q
  -- Шаг 1: rem = 1, num = q + 1 < N => цифра 0, остаток q + 1
  have s1_lt : q + 1 < projMod q := by unfold projMod; omega
  have s1_div : (1 * (q + 1)) / projMod q = 0 := by
    rw [Nat.one_mul]
    exact Nat.div_eq_of_lt s1_lt
  have s1_mod : (1 * (q + 1)) % projMod q = q + 1 := by
    rw [Nat.one_mul]
    exact Nat.mod_eq_of_lt s1_lt
  -- Шаг 2: rem = q + 1, num = (q+1)^2 = 1*N + q => цифра 1, остаток q
  have s2_eq : (q + 1) * (q + 1) = q + 1 * projMod q := by
    unfold projMod
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
    omega
  have s2_lt : q < projMod q := by unfold projMod; omega
  have s2_div : ((q + 1) * (q + 1)) / projMod q = 1 := by
    rw [s2_eq, Nat.add_mul_div_right _ _ hN_pos, Nat.div_eq_of_lt s2_lt]
    first | done | omega
  have s2_mod : ((q + 1) * (q + 1)) % projMod q = q := by
    rw [s2_eq, Nat.add_mul_mod_self_right]
    first | done | exact Nat.mod_eq_of_lt s2_lt
  -- Шаг 3: rem = q, num = q*(q+1) = N - 1 < N => цифра 0, остаток q*(q+1)
  have s3_lt : q * (q + 1) < projMod q := by
    unfold projMod
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have s3_div : (q * (q + 1)) / projMod q = 0 := Nat.div_eq_of_lt s3_lt
  have s3_mod : (q * (q + 1)) % projMod q = q * (q + 1) := Nat.mod_eq_of_lt s3_lt
  -- Шаг 4: rem = q*(q+1), num = q*(q+1)^2 = q*N + q^2 => цифра q, остаток q^2
  have s4_eq : q * (q + 1) * (q + 1) = q * q + q * projMod q := by
    unfold projMod
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]
    omega
  have s4_lt : q * q < projMod q := by unfold projMod; omega
  have s4_div : (q * (q + 1) * (q + 1)) / projMod q = q := by
    rw [s4_eq, Nat.add_mul_div_right _ _ hN_pos, Nat.div_eq_of_lt s4_lt]
    first | done | omega
  have s4_mod : (q * (q + 1) * (q + 1)) % projMod q = q * q := by
    rw [s4_eq, Nat.add_mul_mod_self_right]
    first | done | exact Nat.mod_eq_of_lt s4_lt
  -- Шаг 5: rem = q^2, num = q^2*(q+1) = (q-1)*N + (q^2+1) => цифра q - 1, остаток q^2 + 1
  have s5_eq : q * q * (q + 1) = (q * q + 1) + (q - 1) * projMod q := by
    have hN_le : projMod q ≤ q * projMod q := Nat.le_mul_of_pos_left (projMod q) (by omega)
    rw [Nat.sub_mul, Nat.one_mul]
    have h_expand : q * q * (q + 1) + projMod q = (q * q + 1) + q * projMod q := by
      unfold projMod
      simp only [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
      omega
    omega
  have s5_lt : q * q + 1 < projMod q := by unfold projMod; omega
  have s5_div : (q * q * (q + 1)) / projMod q = q - 1 := by
    rw [s5_eq, Nat.add_mul_div_right _ _ hN_pos, Nat.div_eq_of_lt s5_lt]
    first | done | omega
  have s5_mod : (q * q * (q + 1)) % projMod q = q * q + 1 := by
    rw [s5_eq, Nat.add_mul_mod_self_right]
    first | done | exact Nat.mod_eq_of_lt s5_lt
  -- Шаг 6: rem = q^2 + 1, num = (q^2+1)*(q+1) = q*N + 1 => цифра q, остаток 1
  have s6_eq : (q * q + 1) * (q + 1) = 1 + q * projMod q := by
    unfold projMod
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
    omega
  have s6_lt : 1 < projMod q := by unfold projMod; omega
  have s6_div : ((q * q + 1) * (q + 1)) / projMod q = q := by
    rw [s6_eq, Nat.add_mul_div_right _ _ hN_pos, Nat.div_eq_of_lt s6_lt]
    first | done | omega
  -- Пошаговая развёртка 6 итераций через глобальную fracDigitsGo
  unfold fracDigitsGen
  rw [fracDigitsGo]; rw [s1_div, s1_mod]
  rw [fracDigitsGo]; rw [s2_div, s2_mod]
  rw [fracDigitsGo]; rw [s3_div, s3_mod]
  rw [fracDigitsGo]; rw [s4_div, s4_mod]
  rw [fracDigitsGo]; rw [s5_div, s5_mod]
  rw [fracDigitsGo]; rw [s6_div]
  rw [fracDigitsGo]
  rfl

/-- Теорема комплементарности полупериодов (обобщение теоремы Миди для всех q ≥ 2):
    покомпонентная сумма первой и второй половин периода всегда равна (q, q, q). -/
theorem universal_midy_complementarity (q : Nat) (hq : 2 ≤ q) :
    List.zipWith (· + ·) [0, 1, 0] [q, q - 1, q] = [q, q, q] := by
  simp only [List.zipWith, List.cons.injEq, and_true]
  omega

/-! ### 4. Рекурсивная иерархия уровней k и мультипликативное расширение n -/

/-- Рекурсивная последовательность вложенных проективных порядков:
    Q(0, q_0) = q_0,  Q(k + 1, q_0) = N(Q(k, q_0)). -/
def projTower (k q0 : Nat) : Nat :=
  match k with
  | 0 => q0
  | k' + 1 => projMod (projTower k' q0)

/-- Монотонное возрастание проективной иерархии на каждом уровне k. -/
theorem projTower_strict_mono (k q0 : Nat) (_hq0 : 1 ≤ q0) :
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
theorem scaled_cycle_invariant (n q : Nat) (_hn : 1 ≤ n) (hq : 1 ≤ q) :
    (n * projMod q) % projMod q = 0 ∧
    (q * q * q) % projMod q = 1 := by
  exact ⟨Nat.mul_mod_left n (projMod q), order_three_mod_projMod q hq⟩

/-! ### 5. Аддитивная композиция проективных пространств (q_1, q_2 -> q_3) -/

/-- Общее условие аддитивной композиции двух проективных пространств меньших
    порядков q_1, q_2 в пространство порядка q_3 с остаточным дефектом Δ. -/
def isAdditiveComposition (q1 q2 q3 delta : Nat) : Prop :=
  projMod q1 + projMod q2 + delta = projMod q3

/-- Сертификат композиции запрещённых порядков q_1 = 6 и q_2 = 10 в порядок q_3 = 12
    с минимальным 3-элементным связующим дефектом Δ = 3 (43 + 111 + 3 = 157). -/
theorem composition_6_10_to_12 : isAdditiveComposition 6 10 12 3 := by
  unfold isAdditiveComposition projMod
  decide

/-! ### 6. Формальная спецификация 3-уровневого разностного семейства -/

/-- Строгое определение полного покрытия ненулевых вычетов кольца Z_N
    (отсутствие непредставимых разностей) и центрально-симметричного
    трёхуровневого спектра кратностей {λ - 1, λ, λ + 1}. -/
structure SymmetricThreeLevelSpectrum (N lambda : Nat) (mult : Nat → Nat) : Prop where
  full_coverage : ∀ d : Nat, 1 ≤ d → d < N → 1 ≤ mult d
  bounded_spread : ∀ d : Nat, 1 ≤ d → d < N →
    mult d = lambda - 1 ∨ mult d = lambda ∨ mult d = lambda + 1
  central_symmetry : ∀ d : Nat, 1 ≤ d → d < N → mult d = mult (N - d)

def calD1 : List Nat := [1, 14, 16, 39, 46, 67, 75, 93, 99, 101, 108, 130, 153]
def calD2 : List Nat := [0, 5, 21, 22, 24, 34, 61, 69, 70, 73, 80, 137, 151]
def calD3 : List Nat := [13, 25, 31, 33, 36, 51, 57, 86, 105, 110, 120, 127, 148]
def calD4 : List Nat := [7, 8, 23, 54, 65, 79, 98, 112, 116, 125, 128, 129, 155]

def diffs157 (B : List Nat) : List Nat :=
  (B.map fun x => (B.map fun y => (x + 157 - y) % 157)).flatten

def calAllDiffs157 : List Nat :=
  diffs157 calD1 ++ diffs157 calD2 ++ diffs157 calD3 ++ diffs157 calD4

def calMult157 (d : Nat) : Nat := calAllDiffs157.count d

/-- Вычислительный сертификат для 156 ненулевых вычетов кольца Z_157. -/
theorem cal157_spectrum_check :
    ((List.range 156).all fun i =>
      let d := i + 1
      let m := calMult157 d
      (1 ≤ m) && ((m == 3) || (m == 4) || (m == 5)) && (m == calMult157 (157 - d))) = true := by
  decide

/-- Автоматический вывод экземпляра SymmetricThreeLevelSpectrum 157 4 calMult157. -/
theorem cal157_symmetric_three_level_spectrum :
    SymmetricThreeLevelSpectrum 157 4 calMult157 where
  full_coverage := by
    intro d hd1 hdN
    have h := cal157_spectrum_check
    rw [List.all_eq_true] at h
    have hmem : d - 1 ∈ List.range 156 := List.mem_range.mpr (by omega)
    have hstep := h (d - 1) hmem
    have hidx : d - 1 + 1 = d := by omega
    rw [hidx] at hstep
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep
    exact hstep.1.1
  bounded_spread := by
    intro d hd1 hdN
    have h := cal157_spectrum_check
    rw [List.all_eq_true] at h
    have hmem : d - 1 ∈ List.range 156 := List.mem_range.mpr (by omega)
    have hstep := h (d - 1) hmem
    have hidx : d - 1 + 1 = d := by omega
    rw [hidx] at hstep
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hstep
    rcases hstep.1.2 with (h3 | h4) | h5
    · left; exact h3
    · right; left; exact h4
    · right; right; exact h5
  central_symmetry := by
    intro d hd1 hdN
    have h := cal157_spectrum_check
    rw [List.all_eq_true] at h
    have hmem : d - 1 ∈ List.range 156 := List.mem_range.mpr (by omega)
    have hstep := h (d - 1) hmem
    have hidx : d - 1 + 1 = d := by omega
    rw [hidx] at hstep
    simp only [Bool.and_eq_true, beq_iff_eq] at hstep
    exact hstep.2

/-! ### 7. Алгебраический закон дисбаланса — для любого n, без перебора -/

/-- Единственный линейный закон: c + 4(v-1) = a + 4m, т.е. c - a = 4(m - (v-1)). -/
theorem imbalance_law (v m a b c : Nat)
    (hsum : a + b + c = v - 1) (hcnt : 3 * a + 4 * b + 5 * c = 4 * m) :
    c + 4 * (v - 1) = a + 4 * m := by
  omega

/-- Следствие: при балансе a = c получается v = m + 1 — для ЛЮБОГО n. -/
theorem ladder_necessity (v m a b c : Nat)
    (hsum : a + b + c = v - 1) (hcnt : 3 * a + 4 * b + 5 * c = 4 * m)
    (hbal : c = a) : v = m + 1 := by
  subst hbal
  omega

/-! ### 8. Точные счётчики книги 157: профиль 26/104/26 -/

theorem cal157_counts :
    ((List.range 156).filter (fun i => calMult157 (i + 1) == 3)).length = 26 ∧
    ((List.range 156).filter (fun i => calMult157 (i + 1) == 4)).length = 104 ∧
    ((List.range 156).filter (fun i => calMult157 (i + 1) == 5)).length = 26 ∧
    ((List.range 156).filter (fun i => calMult157 (i + 1) == 0)).length = 0 := by
  decide

/-! ### 9. Книга Зингера на 183: профиль 26/130/26, зеркало, инстанс закона -/

def sD1 : List Nat := [8, 14, 19, 33, 61, 63, 64, 71, 87, 100, 104, 122, 170, 182]
def sD2 : List Nat := [175, 169, 164, 150, 122, 120, 119, 112, 96, 83, 79, 61, 13, 1]
def sD3 : List Nat := [16, 28, 38, 66, 122, 126, 128, 142, 174, 17, 25, 61, 157, 181]
def sD4 : List Nat := [14, 19, 33, 61, 63, 64, 71, 87, 100, 104, 122, 170, 182, 99]

def sDiffs183 (B : List Nat) : List Nat :=
  (B.map fun x => (B.map fun y => (x + 183 - y) % 183)).flatten

def sAllDiffs183 : List Nat :=
  sDiffs183 sD1 ++ sDiffs183 sD2 ++ sDiffs183 sD3 ++ sDiffs183 sD4

def sMult183 (d : Nat) : Nat := sAllDiffs183.count d

/-- Блок D1 — идеальное множество разностей: каждый ненулевой вычет ровно один раз. -/
theorem sD1_perfect :
    ((List.range 182).all fun i => (sDiffs183 sD1).count (i + 1) == 1) = true := by
  decide

theorem s183_spectrum_check :
    ((List.range 182).all fun i =>
      let d := i + 1
      let m := sMult183 d
      (1 ≤ m) && ((m == 3) || (m == 4) || (m == 5)) && (m == sMult183 (183 - d))) = true := by
  decide

theorem s183_counts :
    ((List.range 182).filter (fun i => sMult183 (i + 1) == 3)).length = 26 ∧
    ((List.range 182).filter (fun i => sMult183 (i + 1) == 4)).length = 130 ∧
    ((List.range 182).filter (fun i => sMult183 (i + 1) == 5)).length = 26 ∧
    ((List.range 182).filter (fun i => sMult183 (i + 1) == 0)).length = 0 := by
  decide

/-- Второй машинно подтверждённый инстанс закона: 183, λ = 4. -/
theorem s183_symmetric_three_level_spectrum :
    SymmetricThreeLevelSpectrum 183 4 sMult183 where
  full_coverage := by
    intro d hd1 hdN
    have h := s183_spectrum_check
    rw [List.all_eq_true] at h
    have hmem : d - 1 ∈ List.range 182 := List.mem_range.mpr (by omega)
    have hstep := h (d - 1) hmem
    have hidx : d - 1 + 1 = d := by omega
    rw [hidx] at hstep
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep
    exact hstep.1.1
  bounded_spread := by
    intro d hd1 hdN
    have h := s183_spectrum_check
    rw [List.all_eq_true] at h
    have hmem : d - 1 ∈ List.range 182 := List.mem_range.mpr (by omega)
    have hstep := h (d - 1) hmem
    have hidx : d - 1 + 1 = d := by omega
    rw [hidx] at hstep
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hstep
    rcases hstep.1.2 with (h3 | h4) | h5
    · left; exact h3
    · right; left; exact h4
    · right; right; exact h5
  central_symmetry := by
    intro d hd1 hdN
    have h := s183_spectrum_check
    rw [List.all_eq_true] at h
    have hmem : d - 1 ∈ List.range 182 := List.mem_range.mpr (by omega)
    have hstep := h (d - 1) hmem
    have hidx : d - 1 + 1 = d := by omega
    rw [hidx] at hstep
    simp only [Bool.and_eq_true, beq_iff_eq] at hstep
    exact hstep.2

end Level23_ProjectiveScaling

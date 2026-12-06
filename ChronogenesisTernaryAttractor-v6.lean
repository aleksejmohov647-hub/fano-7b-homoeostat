/-!
================================================================================
CHRONOGENESIS — РАЗДЕЛ 44: ИНВАРИАНТЫ ТРОИЧНОГО ЗАРЯДА И КУБИЧЕСКИЙ АТТРАКТОР
Модуль: ChronogenesisTernaryAttractor.lean
Статус: Чистое ядро Lean 4 (Init), без Mathlib, без `sorry`.
================================================================================

Этот модуль формализует точную алгебраическую динамику проекции троичного
заряда (модуль 3) для резонансных баз `q ≡ 1 (mod 3)`, при которых
круговой полином `Φ₃(q) = q² + q + 1` делится на 3.

Основные доказанные результаты:
1. `mod3_projection_homomorphism`:
   Для любого `q ≡ 1 (mod 3)` проекция `x ↦ x % 3` является строгим
   гомоморфизмом из магмы `(ℤ/Φ₃(q)ℤ, ⊙_q)` в универсальную троичную
   магму `(Fin 3, ⊙₁)`, заданную законом `a ⊙₁ b = (a * b + 1) % 3`.

2. `ternary_interaction_laws`:
   Полная таблица взаимодействия элементарных зарядов `{0, 1, 2}`:
   - Вакуумное поглощение в `1`: `0 ⊙₁ x = 1` и `x ⊙₁ 0 = 1`;
   - Стяжка одноимённых зарядов в `2`: `1 ⊙₁ 1 = 2` и `2 ⊙₁ 2 = 2`;
   - Аннигиляция разноимённых зарядов в вакуум `0`: `1 ⊙₁ 2 = 0` и `2 ⊙₁ 1 = 0`.

3. `stepDist_preserves_norm`:
   Билинейный оператор эволюции распределений `T(p₀, p₁, p₂)` на симплексе
   вероятностей сохраняет нормировку `p₀ + p₁ + p₂ = 1` (в строгой целой
   форме без потери точности: если `p₀ + p₁ + p₂ = S`, то сумма компонент
   образа равна `S²`).

4. `stationary_cubic_law`:
   Любая нетривиальная неподвижная точка `(p₀, p₁, p₂)` оператора ветвления
   (при `p₀ + p₁ + p₂ = 1` и `p₀ ≠ 0`) строго удовлетворяет фундаментальному
   кубическому уравнению:
     `2 * p₀³ - 10 * p₀² + 14 * p₀ - 3 = 0`
   Точный единственный вещественный корень на [0, 1]: `p₀ ≈ 0.2600921... (~26.01%)`
   (полный вектор стационарного аттрактора: `p₀ ≈ 0.260092`, `p₁ ≈ 0.452536`, `p₂ ≈ 0.287372`).
-/

namespace Chronogenesis.TernaryAttractor

/-! ### 1. Универсальная троичная магма `⊙₁` и гомоморфизм проекции -/

def opMod3 (a b : Nat) : Nat :=
  (a * b + 1) % 3

def phi3 (q : Nat) : Nat :=
  q * q + q + 1

def opPhi3 (q a b : Nat) : Nat :=
  (a * b + q) % phi3 q

/-- Если `q % 3 = 1`, то `Φ₃(q) = q² + q + 1` делится на 3 без остатка. -/
theorem three_dvd_phi3_of_mod3_eq_one (q : Nat) (hq : q % 3 = 1) :
    3 ∣ phi3 q := by
  unfold phi3
  have h1 : (q * q + q + 1) % 3 = 0 := by
    rw [Nat.add_mod (q * q) q 3, Nat.add_mod, Nat.mul_mod, hq]
  exact Nat.dvd_of_mod_eq_zero h1

/-- Проекция `x ↦ x % 3` перестановочна с операцией `⊙_q` для любой резонансной базы `q ≡ 1 (mod 3)`. -/
theorem mod3_projection_homomorphism (q a b : Nat) (hq : q % 3 = 1) :
    (opPhi3 q a b) % 3 = opMod3 (a % 3) (b % 3) := by
  unfold opPhi3 opMod3
  have hdvd : 3 ∣ phi3 q := three_dvd_phi3_of_mod3_eq_one q hq
  have hmodN : (a * b + q) % phi3 q % 3 = (a * b + q) % 3 :=
    Nat.mod_mod_of_dvd (a * b + q) hdvd
  rw [hmodN, Nat.add_mod, Nat.mul_mod, hq]
  have h2 : (((a % 3) * (b % 3)) % 3 + 1) % 3 = ((a % 3) * (b % 3) + 1) % 3 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  exact h2

/-! ### 2. Законы взаимодействия элементарных зарядов `{0, 1, 2}` -/

theorem zero_left_to_one (x : Nat) (_hx : x < 3) : opMod3 0 x = 1 := by
  unfold opMod3; simp

theorem zero_right_to_one (x : Nat) (_hx : x < 3) : opMod3 x 0 = 1 := by
  unfold opMod3; simp

theorem one_one_to_two : opMod3 1 1 = 2 := rfl
theorem two_two_to_two : opMod3 2 2 = 2 := rfl
theorem one_two_to_zero : opMod3 1 2 = 0 := rfl
theorem two_one_to_zero : opMod3 2 1 = 0 := rfl

/-- Полная классификация переходов троичного заряда на пространстве состояний `{0, 1, 2}`. -/
theorem ternary_interaction_laws (a b : Nat) (ha : a < 3) (hb : b < 3) :
    (opMod3 a b = 0 ↔ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) ∧
    (opMod3 a b = 1 ↔ a = 0 ∨ b = 0) ∧
    (opMod3 a b = 2 ↔ (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 2)) := by
  have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have hb_cases : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases ha_cases with rfl | rfl | rfl <;>
  rcases hb_cases with rfl | rfl | rfl <;>
  decide

/-! ### 3. Билинейный оператор эволюции распределений заряда `stepDist` -/

structure ChargeVec where
  p0 : Int
  p1 : Int
  p2 : Int
  deriving Repr, DecidableEq

def ChargeVec.norm (v : ChargeVec) : Int :=
  v.p0 + v.p1 + v.p2

def stepDist (v : ChargeVec) : ChargeVec :=
  { p0 := 2 * v.p1 * v.p2
    p1 := v.p0 * v.p0 + 2 * v.p0 * v.p1 + 2 * v.p0 * v.p2
    p2 := v.p1 * v.p1 + v.p2 * v.p2 }

/--
Теорема сохранения нормировки:
`(stepDist v).norm = (v.norm)²`.
-/
theorem stepDist_preserves_norm (v : ChargeVec) :
    (stepDist v).norm = v.norm * v.norm := by
  unfold stepDist ChargeVec.norm
  dsimp only
  calc
    2 * v.p1 * v.p2 + (v.p0 * v.p0 + 2 * v.p0 * v.p1 + 2 * v.p0 * v.p2) + (v.p1 * v.p1 + v.p2 * v.p2)
        = (v.p0 * v.p0 + v.p0 * v.p1 + v.p0 * v.p2) +
          (v.p1 * v.p0 + v.p1 * v.p1 + v.p1 * v.p2) +
          (v.p2 * v.p0 + v.p2 * v.p1 + v.p2 * v.p2) := by
          have c1 : v.p1 * v.p0 = v.p0 * v.p1 := Int.mul_comm _ _
          have c2 : v.p2 * v.p0 = v.p0 * v.p2 := Int.mul_comm _ _
          have c3 : v.p2 * v.p1 = v.p1 * v.p2 := Int.mul_comm _ _
          have d1 : 2 * v.p0 * v.p1 = v.p0 * v.p1 + v.p0 * v.p1 := by
            rw [Int.two_mul, Int.add_mul]
          have d2 : 2 * v.p0 * v.p2 = v.p0 * v.p2 + v.p0 * v.p2 := by
            rw [Int.two_mul, Int.add_mul]
          have d3 : 2 * v.p1 * v.p2 = v.p1 * v.p2 + v.p1 * v.p2 := by
            rw [Int.two_mul, Int.add_mul]
          rw [c1, c2, c3, d1, d2, d3]
          omega
    _   = v.p0 * (v.p0 + v.p1 + v.p2) + v.p1 * (v.p0 + v.p1 + v.p2) + v.p2 * (v.p0 + v.p1 + v.p2) := by
          rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    _   = (v.p0 + v.p1 + v.p2) * (v.p0 + v.p1 + v.p2) := by
          rw [Int.add_mul, Int.add_mul]

/-! ### 4. Вывод фундаментального кубического закона `2p₀³ - 10p₀² + 14p₀ - 3 = 0` -/

def vacuumCubicHomogeneous (p0 S : Int) : Int :=
  2 * p0 * p0 * p0 - 10 * S * p0 * p0 + 14 * S * S * p0 - 3 * S * S * S

def IsBranchingFixedPoint (v : ChargeVec) : Prop :=
  let S := v.norm
  stepDist v = { p0 := S * v.p0, p1 := S * v.p1, p2 := S * v.p2 }

theorem stationary_cubic_identity (p0 p1 p2 S : Int)
    (hnorm : p0 + p1 + p2 = S)
    (hp0 : S * p0 = 2 * p1 * p2)
    (hp1 : S * p1 = p0 * p0 + 2 * p0 * p1 + 2 * p0 * p2) :
    p0 * vacuumCubicHomogeneous p0 S = 0 := by
  have h12 : p1 + p2 = S - p0 := by omega
  have hSp1 : S * p1 = 2 * S * p0 - p0 * p0 := by
    have h_expand : p0 * p0 + 2 * p0 * p1 + 2 * p0 * p2 = p0 * p0 + 2 * p0 * (p1 + p2) := by
      rw [Int.mul_add]
      omega
    rw [h_expand, h12, Int.mul_sub] at hp1
    have hcomm : 2 * p0 * S = 2 * S * p0 := by
      calc 2 * p0 * S = 2 * (p0 * S) := Int.mul_assoc 2 p0 S
      _ = 2 * (S * p0) := by rw [Int.mul_comm p0 S]
      _ = 2 * S * p0 := (Int.mul_assoc 2 S p0).symm
    have h2p0 : 2 * p0 * p0 = p0 * p0 + p0 * p0 := by
      rw [Int.two_mul, Int.add_mul]
    rw [hcomm, h2p0] at hp1
    omega
  have hSp2 : S * p2 = p0 * p0 - 3 * S * p0 + S * S := by
    have hp2_def : p2 = S - p0 - p1 := by omega
    have h2p1p2 : 2 * p1 * p2 = S * p0 := hp0.symm
    have h1p1p2 : 2 * (p1 * p2) = p1 * p2 + p1 * p2 := Int.two_mul (p1 * p2)
    rw [Int.mul_assoc 2 p1 p2, h1p1p2] at h2p1p2
    rw [hp2_def, Int.mul_sub, Int.mul_sub, hSp1]
    have h3 : 3 * S * p0 = 2 * S * p0 + S * p0 := by
      calc 3 * S * p0 = (2 * S + S) * p0 := by
            have : 3 * S = 2 * S + S := by omega
            rw [this]
      _ = 2 * S * p0 + S * p0 := Int.add_mul (2 * S) S p0
    rw [h3]
    omega
  have hS3p0 : S * S * (S * p0) = 2 * (S * p1) * (S * p2) := by
    calc
      S * S * (S * p0) = S * S * (2 * p1 * p2) := by rw [hp0]
      _ = 2 * ((S * p1) * (S * p2)) := by
            calc
              S * S * (2 * p1 * p2)
                  = S * (S * (2 * (p1 * p2))) := by rw [Int.mul_assoc S S _, Int.mul_assoc 2 p1 p2]
              _   = S * (2 * (S * (p1 * p2))) := by rw [Int.mul_left_comm S 2 _]
              _   = 2 * (S * (S * (p1 * p2))) := by rw [Int.mul_left_comm S 2 _]
              _   = 2 * ((S * p1) * (S * p2)) := by
                    congr 1
                    calc
                      S * (S * (p1 * p2))
                          = S * ((S * p1) * p2) := by rw [Int.mul_assoc S p1 p2]
                      _   = S * (p2 * (S * p1)) := by rw [Int.mul_comm (S * p1) p2]
                      _   = (S * p2) * (S * p1) := (Int.mul_assoc S p2 (S * p1)).symm
                      _   = (S * p1) * (S * p2) := Int.mul_comm _ _
      _ = 2 * (S * p1) * (S * p2) := (Int.mul_assoc 2 (S * p1) (S * p2)).symm
  rw [hSp1, hSp2] at hS3p0
  unfold vacuumCubicHomogeneous
  have hexp_lhs : S * S * (S * p0) = p0 * (S * S * S) := by
    calc
      S * S * (S * p0) = (S * S * S) * p0 := (Int.mul_assoc (S * S) S p0).symm
      _ = p0 * (S * S * S) := Int.mul_comm _ _
  have hexp_rhs :
      2 * (2 * S * p0 - p0 * p0) * (p0 * p0 - 3 * S * p0 + S * S) =
      p0 * (-2 * p0 * p0 * p0 + 10 * S * p0 * p0 - 14 * S * S * p0 + 4 * S * S * S) := by
    have hf1 : 2 * S * p0 - p0 * p0 = p0 * (2 * S - p0) := by
      rw [Int.mul_sub, Int.mul_comm p0 (2 * S)]
    rw [hf1]
    have hf2 : 2 * (p0 * (2 * S - p0)) = p0 * (2 * (2 * S - p0)) := by
      rw [Int.mul_left_comm 2 p0 _]
    rw [hf2, Int.mul_assoc]
    congr 1
    have h4S : 2 * (2 * S - p0) = 4 * S - 2 * p0 := by
      rw [Int.mul_sub]
      have : 2 * (2 * S) = 4 * S := by omega
      rw [this]
    rw [h4S, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub]
    have t1 : 4 * S * (p0 * p0) = 4 * (S * p0 * p0) := by
      rw [Int.mul_assoc 4 S (p0 * p0), ← Int.mul_assoc S p0 p0]
    have t2 : 4 * S * (3 * S * p0) = 12 * (S * S * p0) := by
      calc 4 * S * (3 * S * p0)
          = 4 * (S * (3 * (S * p0))) := by rw [Int.mul_assoc 4 S _, Int.mul_assoc 3 S p0]
      _   = 4 * (3 * (S * (S * p0))) := by rw [Int.mul_left_comm S 3 _]
      _   = (4 * 3) * (S * (S * p0)) := (Int.mul_assoc 4 3 _).symm
      _   = 12 * (S * S * p0) := by
            have : (4 : Int) * 3 = 12 := rfl
            rw [this, ← Int.mul_assoc S S p0]
    have t3 : 4 * S * (S * S) = 4 * (S * S * S) := by
      rw [Int.mul_assoc 4 S (S * S), ← Int.mul_assoc S S S]
    have t4 : 2 * p0 * (p0 * p0) = 2 * (p0 * p0 * p0) := by
      rw [Int.mul_assoc 2 p0 (p0 * p0), ← Int.mul_assoc p0 p0 p0]
    have t5 : 2 * p0 * (3 * S * p0) = 6 * (S * p0 * p0) := by
      calc 2 * p0 * (3 * S * p0)
          = 2 * (p0 * (3 * (S * p0))) := by rw [Int.mul_assoc 2 p0 _, Int.mul_assoc 3 S p0]
      _   = 2 * (3 * (p0 * (S * p0))) := by rw [Int.mul_left_comm p0 3 _]
      _   = (2 * 3) * (p0 * (S * p0)) := (Int.mul_assoc 2 3 _).symm
      _   = 6 * ((S * p0) * p0) := by
            have : (2 : Int) * 3 = 6 := rfl
            rw [this, Int.mul_comm p0 (S * p0)]
    have t6 : 2 * p0 * (S * S) = 2 * (S * S * p0) := by
      calc 2 * p0 * (S * S) = 2 * (p0 * (S * S)) := Int.mul_assoc 2 p0 (S * S)
      _ = 2 * ((S * S) * p0) := by rw [Int.mul_comm p0 (S * S)]
    have r1 : -2 * p0 * p0 * p0 = -(2 * (p0 * p0 * p0)) := by
      rw [Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.mul_assoc (2 * p0) p0 p0, Int.mul_assoc 2 p0 (p0 * p0), ← Int.mul_assoc p0 p0 p0]
    have r2 : 10 * S * p0 * p0 = 10 * (S * p0 * p0) := by
      rw [Int.mul_assoc (10 * S) p0 p0, Int.mul_assoc 10 S (p0 * p0), ← Int.mul_assoc S p0 p0]
    have r3 : 14 * S * S * p0 = 14 * (S * S * p0) := by
      rw [Int.mul_assoc (14 * S) S p0, Int.mul_assoc 14 S (S * p0), ← Int.mul_assoc S S p0]
    have r4 : 4 * S * S * S = 4 * (S * S * S) := by
      rw [Int.mul_assoc (4 * S) S S, Int.mul_assoc 4 S (S * S), ← Int.mul_assoc S S S]
    rw [t1, t2, t3, t4, t5, t6, r1, r2, r3, r4]
    omega
  rw [hexp_lhs, hexp_rhs] at hS3p0
  have hdiff : p0 * (S * S * S) - p0 * (-2 * p0 * p0 * p0 + 10 * S * p0 * p0 - 14 * S * S * p0 + 4 * S * S * S) = 0 := by
    omega
  rw [← Int.mul_sub] at hdiff
  have hinner :
      S * S * S - (-2 * p0 * p0 * p0 + 10 * S * p0 * p0 - 14 * S * S * p0 + 4 * S * S * S) =
      2 * p0 * p0 * p0 - 10 * S * p0 * p0 + 14 * S * S * p0 - 3 * S * S * S := by
    have l1 : -2 * p0 * p0 * p0 = -(2 * (p0 * p0 * p0)) := by
      rw [Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.mul_assoc (2 * p0) p0 p0, Int.mul_assoc 2 p0 (p0 * p0), ← Int.mul_assoc p0 p0 p0]
    have l2 : 2 * p0 * p0 * p0 = 2 * (p0 * p0 * p0) := by
      rw [Int.mul_assoc (2 * p0) p0 p0, Int.mul_assoc 2 p0 (p0 * p0), ← Int.mul_assoc p0 p0 p0]
    have s1 : 4 * S * S * S = 4 * (S * S * S) := by
      rw [Int.mul_assoc (4 * S) S S, Int.mul_assoc 4 S (S * S), ← Int.mul_assoc S S S]
    have s2 : 3 * S * S * S = 3 * (S * S * S) := by
      rw [Int.mul_assoc (3 * S) S S, Int.mul_assoc 3 S (S * S), ← Int.mul_assoc S S S]
    rw [l1, l2, s1, s2]
    omega
  rw [hinner] at hdiff
  exact hdiff

/--
ГЛАВНАЯ ТЕОРЕМА РАЗДЕЛА 44 (`stationary_cubic_law`):
Для любой неподвижной точки `v = (p₀, p₁, p₂)` оператора ветвления деревьев Каталана
при нормировке `p₀ + p₁ + p₂ = 1` выполнено:
`p₀ * (2p₀³ - 10p₀² + 14p₀ - 3) = 0`.
Следовательно, для любого ненулевого вакуумного слоя (`p₀ ≠ 0`) доля нейтрального заряда
строго подчиняется кубическому закону `2p₀³ - 10p₀² + 14p₀ - 3 = 0`
(`p₀ ≈ 0.2600921...`, `p₁ ≈ 0.452536`, `p₂ ≈ 0.287372`).
-/
theorem stationary_cubic_law (v : ChargeVec)
    (hnorm : v.norm = 1)
    (hfix : IsBranchingFixedPoint v) :
    v.p0 * (2 * v.p0 * v.p0 * v.p0 - 10 * v.p0 * v.p0 + 14 * v.p0 - 3) = 0 := by
  unfold IsBranchingFixedPoint stepDist at hfix
  rw [hnorm] at hfix
  simp only [Int.one_mul] at hfix
  have hp0 : 1 * v.p0 = 2 * v.p1 * v.p2 := by
    have h := congrArg ChargeVec.p0 hfix
    dsimp only at h
    rw [Int.one_mul]
    exact h.symm
  have hp1 : 1 * v.p1 = v.p0 * v.p0 + 2 * v.p0 * v.p1 + 2 * v.p0 * v.p2 := by
    have h := congrArg ChargeVec.p1 hfix
    dsimp only at h
    rw [Int.one_mul]
    exact h.symm
  have hcub := stationary_cubic_identity v.p0 v.p1 v.p2 1 hnorm hp0 hp1
  unfold vacuumCubicHomogeneous at hcub
  simp only [Int.mul_one] at hcub
  exact hcub

end Chronogenesis.TernaryAttractor

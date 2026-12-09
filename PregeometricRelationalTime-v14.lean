/-!
# Pregeometric Relational Time: Anthyphairesis, Farey Mediants, and SL(2, ℤ) Chronogenesis
A constructive, dependency-free formalization in Lean 4 core (no Mathlib, no `sorry`, no custom axioms).

## Architectural Overview
* **Act I**: Relational Ratios & Chronological Defect (`RelRatio`, `diff`, antisymmetry, triple curvature identity)
* **Act II**: Gnomon Metric & Anthyphairesis (`nicomachus_gnomon_metric`, second differences, defect shift law)
* **Act III**: Farey Mediants & Unimodular Time Quanta (`mediant_doubles_defect`, quantum preservation, inversion duality)
* **Act IV**: Modular Group SL(2, ℤ) & Lorentzian Invariance (`matL`, `matR`, determinant preservation, `sl2z_preserves_diff`)
* **Act V**: Infinite Anthyphairesis for φ and √2 (`golden_shift_self_similar`, `sqrt2_shift_self_similar`, infinite descent)
* **Act VI**: Chronological Entropy & Relational Second Law (`Mat2Z.det_mul`, unimodularity of paths, strict mass/entropy growth)
-/

namespace PregeometricRelationalTime

/-! ## Act I: Relational Ratios & Chronological Defect -/

/-- A pregeometric relational ratio `num : den` with non-zero integer denominator. -/
structure RelRatio where
  num : Int
  den : Int
  den_ne_zero : den ≠ 0

/-- Chronological defect (cross-difference) between two relational ratios: `a/b ⊖ c/d = ad - bc`. -/
def RelRatio.diff (r₁ r₂ : RelRatio) : Int :=
  r₁.num * r₂.den - r₂.num * r₁.den

infixl:65 " ⊖ᵣ " => RelRatio.diff

/-- Two relational ratios are equivalent iff their cross-products coincide. -/
def RelRatio.Equiv (r₁ r₂ : RelRatio) : Prop :=
  r₁.num * r₂.den = r₂.num * r₁.den

infix:50 " ≈ᵣ " => RelRatio.Equiv

/-- Theorem 1.1: Zero chronological defect characterizes relational equivalence. -/
theorem diff_eq_zero_iff_equiv (r₁ r₂ : RelRatio) :
    (r₁ ⊖ᵣ r₂ = 0) ↔ (r₁ ≈ᵣ r₂) := by
  dsimp [RelRatio.diff, RelRatio.Equiv]
  constructor
  · intro h
    omega
  · intro h
    omega

/-- Theorem 1.2: Chronological defect is antisymmetric under time-reversal of comparison. -/
theorem diff_antisymm (r₁ r₂ : RelRatio) :
    (r₁ ⊖ᵣ r₂) = -(r₂ ⊖ᵣ r₁) := by
  dsimp [RelRatio.diff]
  omega

/-- Theorem 1.3: Self-comparison has identically zero chronological defect. -/
theorem diff_self (r : RelRatio) :
    (r ⊖ᵣ r) = 0 := by
  dsimp [RelRatio.diff]
  omega

/-- Theorem 1.4: Triple Curvature (Plücker / Determinant) Identity for any three relational ratios. -/
theorem triple_curvature_identity (r₁ r₂ r₃ : RelRatio) :
    r₃.den * (r₁ ⊖ᵣ r₂) + r₁.den * (r₂ ⊖ᵣ r₃) + r₂.den * (r₃ ⊖ᵣ r₁) = 0 := by
  dsimp [RelRatio.diff]
  have h1 : r₃.den * (r₁.num * r₂.den - r₂.num * r₁.den) =
      r₃.den * (r₁.num * r₂.den) - r₃.den * (r₂.num * r₁.den) := Int.mul_sub _ _ _
  have h2 : r₁.den * (r₂.num * r₃.den - r₃.num * r₂.den) =
      r₁.den * (r₂.num * r₃.den) - r₁.den * (r₃.num * r₂.den) := Int.mul_sub _ _ _
  have h3 : r₂.den * (r₃.num * r₁.den - r₁.num * r₃.den) =
      r₂.den * (r₃.num * r₁.den) - r₂.den * (r₁.num * r₃.den) := Int.mul_sub _ _ _
  have c1 : r₃.den * (r₁.num * r₂.den) = r₂.den * (r₁.num * r₃.den) := by
    rw [← Int.mul_assoc, Int.mul_comm r₃.den r₁.num, Int.mul_assoc, Int.mul_comm r₃.den r₂.den,
        ← Int.mul_assoc, Int.mul_comm r₁.num r₂.den, Int.mul_assoc]
  have c2 : r₁.den * (r₂.num * r₃.den) = r₃.den * (r₂.num * r₁.den) := by
    rw [← Int.mul_assoc, Int.mul_comm r₁.den r₂.num, Int.mul_assoc, Int.mul_comm r₁.den r₃.den,
        ← Int.mul_assoc, Int.mul_comm r₂.num r₃.den, Int.mul_assoc]
  have c3 : r₂.den * (r₃.num * r₁.den) = r₁.den * (r₃.num * r₂.den) := by
    rw [← Int.mul_assoc, Int.mul_comm r₂.den r₃.num, Int.mul_assoc, Int.mul_comm r₂.den r₁.den,
        ← Int.mul_assoc, Int.mul_comm r₃.num r₁.den, Int.mul_assoc]
  omega

/-! ## Act II: Gnomon Metric & Anthyphairesis -/

/-- The `k`-th odd gnomon increment `2k + 1` in discrete quadratic chronogenesis. -/
def gnomon (k : Nat) : Int :=
  2 * (k : Int) + 1

/-- Theorem 2.1 (Nicomachus Gnomon Metric): Each discrete tick increments quadratic area by `2k + 1`. -/
theorem nicomachus_gnomon_metric (k : Nat) :
    ((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int) - (k : Int) * (k : Int) = gnomon k := by
  dsimp [gnomon]
  have h_cast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by
    exact Int.ofNat_succ k
  rw [h_cast]
  have h_expand : ((k : Int) + 1) * ((k : Int) + 1) = (k : Int) * (k : Int) + 2 * (k : Int) + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_one, Int.one_mul]
    omega
  omega

/-- Theorem 2.2: Constant second difference of quadratic relational time (`Δ² t = 2`). -/
theorem gnomon_second_difference (k : Nat) :
    gnomon (k + 1) - gnomon k = 2 := by
  dsimp [gnomon]
  have h_cast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := Int.ofNat_succ k
  rw [h_cast]
  omega

/-- An anthyphairetic state `(a, b)` representing a pair of commensurate or incommensurate magnitudes. -/
structure AnthyphairesisState where
  a : Int
  b : Int
  b_pos : b > 0

/-- Convert an anthyphairetic state `(a, b)` into its corresponding relational ratio `a : b`. -/
def AnthyphairesisState.toRatio (s : AnthyphairesisState) : RelRatio :=
  { num := s.a, den := s.b, den_ne_zero := by have := s.b_pos; omega }

/-- Canonical unit ratio `1 : 1`. -/
def unitRatio : RelRatio :=
  { num := 1, den := 1, den_ne_zero := by decide }

/-- Single Euclidean subtraction step `(a, b) ↦ (a - b, b)` when `a > b`. -/
def AnthyphairesisState.stepLeft (s : AnthyphairesisState) : AnthyphairesisState :=
  { a := s.a - s.b, b := s.b, b_pos := s.b_pos }

/-- Theorem 2.3: An anthyphairetic subtraction step shifts the chronological defect relative to `1 : 1` by `-b`. -/
theorem anthyphairesis_step_id_defect (s : AnthyphairesisState) :
    (s.stepLeft.toRatio ⊖ᵣ unitRatio) = (s.toRatio ⊖ᵣ unitRatio) - s.b := by
  dsimp [AnthyphairesisState.stepLeft, AnthyphairesisState.toRatio, unitRatio, RelRatio.diff]
  rw [Int.mul_one, Int.mul_one, Int.one_mul, Int.one_mul]
  omega

/-! ## Act III: Farey Mediants & Unimodular Time Quanta -/

/-- The Farey mediant `(a + c) : (b + d)` of two relational ratios `a : b` and `c : d`. -/
def mediant (r₁ r₂ : RelRatio) (h_den : r₁.den + r₂.den ≠ 0) : RelRatio :=
  { num := r₁.num + r₂.num
    den := r₁.den + r₂.den
    den_ne_zero := h_den }

/-- Lemma 3.0a: Left arm of the Farey mediant preserves the exact parent defect `r₁ ⊖ᵣ r₂`. -/
theorem mediant_left_arm_defect (r₁ r₂ : RelRatio) (h_den : r₁.den + r₂.den ≠ 0) :
    (r₁ ⊖ᵣ mediant r₁ r₂ h_den) = (r₁ ⊖ᵣ r₂) := by
  dsimp [mediant, RelRatio.diff]
  rw [Int.mul_add, Int.add_mul]
  omega

/-- Lemma 3.0b: Right arm of the Farey mediant preserves the exact parent defect `r₁ ⊖ᵣ r₂`. -/
theorem mediant_right_arm_defect (r₁ r₂ : RelRatio) (h_den : r₁.den + r₂.den ≠ 0) :
    (mediant r₁ r₂ h_den ⊖ᵣ r₂) = (r₁ ⊖ᵣ r₂) := by
  dsimp [mediant, RelRatio.diff]
  rw [Int.add_mul, Int.mul_add]
  omega

/-- Theorem 3.1: The sum of chronological defects across both Farey mediant arms equals `2 * (r₁ ⊖ᵣ r₂)`. -/
theorem mediant_doubles_defect (r₁ r₂ : RelRatio) (h_den : r₁.den + r₂.den ≠ 0) :
    (r₁ ⊖ᵣ mediant r₁ r₂ h_den) + (mediant r₁ r₂ h_den ⊖ᵣ r₂) = 2 * (r₁ ⊖ᵣ r₂) := by
  rw [mediant_left_arm_defect, mediant_right_arm_defect]
  omega

/-- Theorem 3.2: Farey mediant subdivision preserves the minimal unimodular time quantum (`defect = 1`). -/
theorem mediant_preserves_unimodular_quantum (r₁ r₂ : RelRatio)
    (h_den : r₁.den + r₂.den ≠ 0) (h_unit : (r₁ ⊖ᵣ r₂) = 1) :
    (r₁ ⊖ᵣ mediant r₁ r₂ h_den) = 1 ∧ (mediant r₁ r₂ h_den ⊖ᵣ r₂) = 1 := by
  rw [mediant_left_arm_defect, mediant_right_arm_defect]
  exact ⟨h_unit, h_unit⟩

/-- Relational inversion `a : b ↦ b : a` when `a ≠ 0`. -/
def RelRatio.inv (r : RelRatio) (h_num : r.num ≠ 0) : RelRatio :=
  { num := r.den, den := r.num, den_ne_zero := h_num }

/-- Theorem 3.3: Chronological inversion negates the relational defect (`r₁⁻¹ ⊖ r₂⁻¹ = -(r₁ ⊖ r₂)`). -/
theorem inv_negates_defect (r₁ r₂ : RelRatio) (h₁ : r₁.num ≠ 0) (h₂ : r₂.num ≠ 0) :
    (r₁.inv h₁ ⊖ᵣ r₂.inv h₂) = -(r₁ ⊖ᵣ r₂) := by
  dsimp [RelRatio.inv, RelRatio.diff]
  rw [Int.mul_comm r₁.den r₂.num, Int.mul_comm r₂.den r₁.num]
  omega

/-! ## Act IV: Modular Group SL(2, ℤ) & Lorentzian Invariance -/

/-- A `2 × 2` integer matrix representing a pregeometric evolution operator. -/
structure Mat2Z where
  a : Int
  b : Int
  c : Int
  d : Int

/-- Determinant `ad - bc` of a `2 × 2` integer matrix. -/
def Mat2Z.det (M : Mat2Z) : Int :=
  M.a * M.d - M.b * M.c

/-- Identity matrix `I ∈ SL(2, ℤ)`. -/
def matI : Mat2Z :=
  { a := 1, b := 0, c := 0, d := 1 }

/-- Left Farey generator `L = [[1, 1], [0, 1]] ∈ SL(2, ℤ)`. -/
def matL : Mat2Z :=
  { a := 1, b := 1, c := 0, d := 1 }

/-- Right Farey generator `R = [[1, 0], [1, 1]] ∈ SL(2, ℤ)`. -/
def matR : Mat2Z :=
  { a := 1, b := 0, c := 1, d := 1 }

/-- Theorem 4.1: Identity and Farey generators `L, R` are unimodular (`det = 1`). -/
theorem generators_unimodular :
    matI.det = 1 ∧ matL.det = 1 ∧ matR.det = 1 := by
  dsimp [Mat2Z.det, matI, matL, matR]
  decide

/-- Linear fractional action of `M ∈ Mat2Z` on a relational ratio `r`. -/
def Mat2Z.act (M : Mat2Z) (r : RelRatio) (h_den : M.c * r.num + M.d * r.den ≠ 0) : RelRatio :=
  { num := M.a * r.num + M.b * r.den
    den := M.c * r.num + M.d * r.den
    den_ne_zero := h_den }

/-- Theorem 4.2 (Discrete Lorentz / Modular Invariance): Any `M ∈ SL(2, ℤ)` preserves chronological defect. -/
theorem sl2z_preserves_diff (M : Mat2Z) (h_det : M.det = 1)
    (r₁ r₂ : RelRatio)
    (h₁ : M.c * r₁.num + M.d * r₁.den ≠ 0)
    (h₂ : M.c * r₂.num + M.d * r₂.den ≠ 0) :
    (M.act r₁ h₁ ⊖ᵣ M.act r₂ h₂) = (r₁ ⊖ᵣ r₂) := by
  dsimp [Mat2Z.act, RelRatio.diff, Mat2Z.det] at *
  have e1 : (M.a * r₁.num + M.b * r₁.den) * (M.c * r₂.num + M.d * r₂.den) =
      M.a * r₁.num * (M.c * r₂.num) + M.a * r₁.num * (M.d * r₂.den) +
      M.b * r₁.den * (M.c * r₂.num) + M.b * r₁.den * (M.d * r₂.den) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have e2 : (M.a * r₂.num + M.b * r₂.den) * (M.c * r₁.num + M.d * r₁.den) =
      M.a * r₂.num * (M.c * r₁.num) + M.a * r₂.num * (M.d * r₁.den) +
      M.b * r₂.den * (M.c * r₁.num) + M.b * r₂.den * (M.d * r₁.den) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have c_ac : M.a * r₁.num * (M.c * r₂.num) = M.a * r₂.num * (M.c * r₁.num) := by
    rw [Int.mul_assoc M.a r₁.num, ← Int.mul_assoc r₁.num M.c r₂.num, Int.mul_comm r₁.num M.c,
        Int.mul_assoc M.c r₁.num r₂.num, Int.mul_comm r₁.num r₂.num,
        ← Int.mul_assoc M.c r₂.num r₁.num, Int.mul_comm M.c r₂.num, ← Int.mul_assoc]
  have c_bd : M.b * r₁.den * (M.d * r₂.den) = M.b * r₂.den * (M.d * r₁.den) := by
    rw [Int.mul_assoc M.b r₁.den, ← Int.mul_assoc r₁.den M.d r₂.den, Int.mul_comm r₁.den M.d,
        Int.mul_assoc M.d r₁.den r₂.den, Int.mul_comm r₁.den r₂.den,
        ← Int.mul_assoc M.d r₂.den r₁.den, Int.mul_comm M.d r₂.den, ← Int.mul_assoc]
  have c_ad1 : M.a * r₁.num * (M.d * r₂.den) = (M.a * M.d) * (r₁.num * r₂.den) := by
    rw [Int.mul_assoc M.a r₁.num, ← Int.mul_assoc r₁.num M.d r₂.den, Int.mul_comm r₁.num M.d,
        Int.mul_assoc M.d r₁.num r₂.den, ← Int.mul_assoc M.a M.d]
  have c_bc1 : M.b * r₂.den * (M.c * r₁.num) = (M.b * M.c) * (r₁.num * r₂.den) := by
    rw [Int.mul_assoc M.b r₂.den, ← Int.mul_assoc r₂.den M.c r₁.num, Int.mul_comm r₂.den M.c,
        Int.mul_assoc M.c r₂.den r₁.num, Int.mul_comm r₂.den r₁.num, ← Int.mul_assoc M.b M.c]
  have c_ad2 : M.a * r₂.num * (M.d * r₁.den) = (M.a * M.d) * (r₂.num * r₁.den) := by
    rw [Int.mul_assoc M.a r₂.num, ← Int.mul_assoc r₂.num M.d r₁.den, Int.mul_comm r₂.num M.d,
        Int.mul_assoc M.d r₂.num r₁.den, ← Int.mul_assoc M.a M.d]
  have c_bc2 : M.b * r₁.den * (M.c * r₂.num) = (M.b * M.c) * (r₂.num * r₁.den) := by
    rw [Int.mul_assoc M.b r₁.den, ← Int.mul_assoc r₁.den M.c r₂.num, Int.mul_comm r₁.den M.c,
        Int.mul_assoc M.c r₁.den r₂.num, Int.mul_comm r₁.den r₂.num, ← Int.mul_assoc M.b M.c]
  have h_fac1 : (M.a * M.d) * (r₁.num * r₂.den) - (M.b * M.c) * (r₁.num * r₂.den) =
      (M.a * M.d - M.b * M.c) * (r₁.num * r₂.den) := (Int.sub_mul _ _ _).symm
  have h_fac2 : (M.a * M.d) * (r₂.num * r₁.den) - (M.b * M.c) * (r₂.num * r₁.den) =
      (M.a * M.d - M.b * M.c) * (r₂.num * r₁.den) := (Int.sub_mul _ _ _).symm
  rw [h_det, Int.one_mul] at h_fac1 h_fac2
  omega

/-! ## Act V: Infinite Anthyphairesis for φ and √2 -/

/-- Golden ratio polynomial `P_φ(a, b) = a² - a b - b²`. -/
def goldenPoly (a b : Int) : Int :=
  a * a - a * b - b * b

/-- Theorem 5.1 (Golden Ratio Anthyphairetic Self-Similarity): `(a, b) ↦ (b, a - b)` preserves `P_φ`. -/
theorem golden_shift_self_similar (a b : Int) :
    goldenPoly b (a - b) = -goldenPoly a b := by
  dsimp [goldenPoly]
  have h1 : b * (a - b) = b * a - b * b := Int.mul_sub b a b
  have h2 : (a - b) * (a - b) = a * a - a * b - b * a + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have h_comm : b * a = a * b := Int.mul_comm b a
  omega

/-- Silver ratio / `√2` Pell polynomial `P_2(a, b) = a² - 2 b²`. -/
def pellPoly (a b : Int) : Int :=
  a * a - 2 * (b * b)

/-- Theorem 5.2 (`√2` Anthyphairetic Self-Similarity): `(a, b) ↦ (2b - a, a - b)` preserves `P_2`. -/
theorem sqrt2_shift_self_similar (a b : Int) :
    pellPoly (2 * b - a) (a - b) = pellPoly a b := by
  dsimp [pellPoly]
  have h1 : (2 * b - a) * (2 * b - a) =
      (2 * b) * (2 * b) - (2 * b) * a - a * (2 * b) + a * a := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have h2 : (a - b) * (a - b) = a * a - a * b - b * a + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have h3 : (2 * b) * (2 * b) = 4 * (b * b) := by
    rw [Int.mul_assoc, ← Int.mul_assoc b 2 b, Int.mul_comm b 2, Int.mul_assoc 2 b b, ← Int.mul_assoc]
    omega
  have h4 : (2 * b) * a = 2 * (a * b) := by
    rw [Int.mul_assoc, Int.mul_comm b a]
  have h5 : a * (2 * b) = 2 * (a * b) := by
    rw [← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc]
  have h6 : b * a = a * b := Int.mul_comm b a
  have h7 : 2 * (a * a - a * b - b * a + b * b) =
      2 * (a * a) - 2 * (a * b) - 2 * (b * a) + 2 * (b * b) := by
    rw [Int.mul_add, Int.mul_sub, Int.mul_sub]
  omega

/-- Theorem 5.3 (Incommensurability of `√2` via Infinite Anthyphairetic Descent):
    No positive natural numbers `(a, b)` satisfy `a² = 2 b²`. -/
theorem no_commensurable_sqrt2 :
    ∀ b a : Nat, b > 0 → a * a ≠ 2 * (b * b) := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a hb h_eq
    have ha_gt_b : a > b := by
      by_cases h_le : a ≤ b
      · have h_sq : a * a ≤ b * b := Nat.mul_le_mul h_le h_le
        have hb_sq_pos : b * b > 0 := Nat.mul_pos hb hb
        omega
      · omega
    have ha_lt_2b : a < 2 * b := by
      by_cases h_ge : a ≥ 2 * b
      · have h_sq : (2 * b) * (2 * b) ≤ a * a := Nat.mul_le_mul h_ge h_ge
        have h_4b2 : (2 * b) * (2 * b) = 4 * (b * b) := by
          rw [Nat.mul_assoc, ← Nat.mul_assoc b 2 b, Nat.mul_comm b 2,
              Nat.mul_assoc 2 b b, ← Nat.mul_assoc]
        have hb_sq_pos : b * b > 0 := Nat.mul_pos hb hb
        omega
      · omega
    let a' : Nat := 2 * b - a
    let b' : Nat := a - b
    have hb'_pos : b' > 0 := by dsimp [b']; omega
    have hb'_lt_b : b' < b := by dsimp [b']; omega
    have ha'_cast : (2 * Int.ofNat b - Int.ofNat a) = Int.ofNat a' := by
      have h_sub : a' + a = 2 * b := Nat.sub_add_cancel (Nat.le_of_lt ha_lt_2b)
      have h_int_add : Int.ofNat (a' + a) = Int.ofNat (2 * b) := congrArg Int.ofNat h_sub
      change Int.ofNat a' + Int.ofNat a = 2 * Int.ofNat b at h_int_add
      omega
    have hb'_cast : (Int.ofNat a - Int.ofNat b) = Int.ofNat b' := by
      have h_sub : b' + b = a := Nat.sub_add_cancel (Nat.le_of_lt ha_gt_b)
      have h_int_add : Int.ofNat (b' + b) = Int.ofNat a := congrArg Int.ofNat h_sub
      change Int.ofNat b' + Int.ofNat b = Int.ofNat a at h_int_add
      omega
    have h_int : Int.ofNat a * Int.ofNat a = 2 * (Int.ofNat b * Int.ofNat b) := by
      have h_congr : Int.ofNat (a * a) = Int.ofNat (2 * (b * b)) := congrArg Int.ofNat h_eq
      change Int.ofNat a * Int.ofNat a = 2 * (Int.ofNat b * Int.ofNat b) at h_congr
      exact h_congr
    have h_pell0 : pellPoly (Int.ofNat a) (Int.ofNat b) = 0 := by
      dsimp [pellPoly]
      omega
    have h_pell1 : pellPoly (Int.ofNat a') (Int.ofNat b') = 0 := by
      rw [← ha'_cast, ← hb'_cast, sqrt2_shift_self_similar]
      exact h_pell0
    dsimp [pellPoly] at h_pell1
    have h_eq' : a' * a' = 2 * (b' * b') := by
      have h_int' : Int.ofNat (a' * a') = Int.ofNat (2 * (b' * b')) := by
        change Int.ofNat a' * Int.ofNat a' = 2 * (Int.ofNat b' * Int.ofNat b')
        omega
      exact Int.ofNat.inj h_int'
    exact ih b' hb'_lt_b a' hb'_pos h_eq'

/-! ## Act VI: Chronological Entropy & Relational Second Law -/

/-- Matrix multiplication in `Mat2Z`. -/
def Mat2Z.mul (M N : Mat2Z) : Mat2Z :=
  { a := M.a * N.a + M.b * N.c
    b := M.a * N.b + M.b * N.d
    c := M.c * N.a + M.d * N.c
    d := M.c * N.b + M.d * N.d }

/-- Theorem 6.1: Determinant is multiplicative on `Mat2Z` (`det(M · N) = det(M) · det(N)`). -/
theorem Mat2Z.det_mul (M N : Mat2Z) :
    (M.mul N).det = M.det * N.det := by
  dsimp [Mat2Z.mul, Mat2Z.det]
  have e1 : (M.a * N.a + M.b * N.c) * (M.c * N.b + M.d * N.d) =
      M.a * N.a * (M.c * N.b) + M.a * N.a * (M.d * N.d) +
      M.b * N.c * (M.c * N.b) + M.b * N.c * (M.d * N.d) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have e2 : (M.a * N.b + M.b * N.d) * (M.c * N.a + M.d * N.c) =
      M.a * N.b * (M.c * N.a) + M.a * N.b * (M.d * N.c) +
      M.b * N.d * (M.c * N.a) + M.b * N.d * (M.d * N.c) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have e3 : (M.a * M.d - M.b * M.c) * (N.a * N.d - N.b * N.c) =
      M.a * M.d * (N.a * N.d) - M.a * M.d * (N.b * N.c) -
      M.b * M.c * (N.a * N.d) + M.b * M.c * (N.b * N.c) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have c1_lhs : M.a * N.a * (M.c * N.b) = M.a * (M.c * (N.a * N.b)) := by
    rw [Int.mul_assoc M.a N.a, ← Int.mul_assoc N.a M.c N.b, Int.mul_comm N.a M.c,
        Int.mul_assoc M.c N.a N.b]
  have c1_rhs : M.a * N.b * (M.c * N.a) = M.a * (M.c * (N.a * N.b)) := by
    rw [Int.mul_assoc M.a N.b, ← Int.mul_assoc N.b M.c N.a, Int.mul_comm N.b M.c,
        Int.mul_assoc M.c N.b N.a, Int.mul_comm N.b N.a]
  have c2 : M.b * N.c * (M.d * N.d) = M.b * N.d * (M.d * N.c) := by
    rw [Int.mul_assoc M.b N.c, ← Int.mul_assoc N.c M.d N.d, Int.mul_comm N.c M.d,
        Int.mul_assoc M.d N.c N.d, Int.mul_comm N.c N.d,
        ← Int.mul_assoc M.d N.d N.c, Int.mul_comm M.d N.d,
        Int.mul_assoc N.d M.d N.c, ← Int.mul_assoc M.b N.d]
  have d1 : M.a * N.a * (M.d * N.d) = M.a * M.d * (N.a * N.d) := by
    rw [Int.mul_assoc M.a N.a, ← Int.mul_assoc N.a M.d N.d, Int.mul_comm N.a M.d,
        Int.mul_assoc M.d N.a N.d, ← Int.mul_assoc M.a M.d]
  have d2 : M.a * N.b * (M.d * N.c) = M.a * M.d * (N.b * N.c) := by
    rw [Int.mul_assoc M.a N.b, ← Int.mul_assoc N.b M.d N.c, Int.mul_comm N.b M.d,
        Int.mul_assoc M.d N.b N.c, ← Int.mul_assoc M.a M.d]
  have d3 : M.b * N.d * (M.c * N.a) = M.b * M.c * (N.a * N.d) := by
    rw [Int.mul_assoc M.b N.d, ← Int.mul_assoc N.d M.c N.a, Int.mul_comm N.d M.c,
        Int.mul_assoc M.c N.d N.a, Int.mul_comm N.d N.a, ← Int.mul_assoc M.b M.c]
  have d4 : M.b * N.c * (M.c * N.b) = M.b * M.c * (N.b * N.c) := by
    rw [Int.mul_assoc M.b N.c, ← Int.mul_assoc N.c M.c N.b, Int.mul_comm N.c M.c,
        Int.mul_assoc M.c N.c N.b, Int.mul_comm N.c N.b, ← Int.mul_assoc M.b M.c]
  omega

/-- Elementary chronological decision step (`L` or `R`) in the Stern-Brocot / Farey tree. -/
inductive ChronologyStep where
  | L : ChronologyStep
  | R : ChronologyStep

/-- A finite chronological trajectory from the primordial root `1 : 1`. -/
abbrev ChronologyPath := List ChronologyStep

/-- Fold a chronological trajectory into a unimodular matrix in `SL(2, ℤ)`. -/
def pathToMatrix : ChronologyPath → Mat2Z
  | [] => matI
  | ChronologyStep.L :: rest => (pathToMatrix rest).mul matL
  | ChronologyStep.R :: rest => (pathToMatrix rest).mul matR

/-- Theorem 6.2: Every chronological history generates a unimodular operator (`det = 1`). -/
theorem pathToMatrix_unimodular (p : ChronologyPath) :
    (pathToMatrix p).det = 1 := by
  induction p with
  | nil =>
    dsimp [pathToMatrix, matI, Mat2Z.det]
    decide
  | cons s rest ih =>
    cases s with
    | L =>
      dsimp [pathToMatrix]
      rw [Mat2Z.det_mul, ih]
      have hL : matL.det = 1 := by dsimp [matL, Mat2Z.det]; decide
      rw [hL]
      decide
    | R =>
      dsimp [pathToMatrix]
      rw [Mat2Z.det_mul, ih]
      have hR : matR.det = 1 := by dsimp [matR, Mat2Z.det]; decide
      rw [hR]
      decide

/-- Non-negativity of all matrix entries along any chronological path. -/
def Mat2Z.NonNeg (M : Mat2Z) : Prop :=
  M.a ≥ 0 ∧ M.b ≥ 0 ∧ M.c ≥ 0 ∧ M.d ≥ 0

/-- Total relational mass (sum of entries, monotonic proxy for chronological entropy). -/
def Mat2Z.mass (M : Mat2Z) : Int :=
  M.a + M.b + M.c + M.d

/-- Lemma 6.2a: Every chronological path has non-negative entries. -/
theorem pathToMatrix_nonneg (p : ChronologyPath) :
    (pathToMatrix p).NonNeg := by
  induction p with
  | nil =>
    dsimp [pathToMatrix, matI, Mat2Z.NonNeg]
    omega
  | cons s rest ih =>
    rcases ih with ⟨ha, hb, hc, hd⟩
    cases s with
    | L =>
      dsimp [pathToMatrix, Mat2Z.mul, matL, Mat2Z.NonNeg]
      rw [Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_zero, Int.mul_zero]
      omega
    | R =>
      dsimp [pathToMatrix, Mat2Z.mul, matR, Mat2Z.NonNeg]
      rw [Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_zero, Int.mul_zero]
      omega

/-- Lemma 6.2b: Every chronological path has relational mass `≥ 2`. -/
theorem pathToMatrix_mass_ge_two (p : ChronologyPath) :
    (pathToMatrix p).mass ≥ 2 := by
  induction p with
  | nil =>
    dsimp [pathToMatrix, matI, Mat2Z.mass]
    omega
  | cons s rest ih =>
    have h_nn := pathToMatrix_nonneg rest
    rcases h_nn with ⟨ha, hb, hc, hd⟩
    cases s with
    | L =>
      dsimp [pathToMatrix, Mat2Z.mul, matL, Mat2Z.mass]
      rw [Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_zero, Int.mul_zero]
      omega
    | R =>
      dsimp [pathToMatrix, Mat2Z.mul, matR, Mat2Z.mass]
      rw [Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_zero, Int.mul_zero]
      omega

/-- Theorem 6.3 (Relational Second Law — Left Branch): Every left chronological transition
    strictly increases relational mass (`entropy_{n+1} > entropy_n`). -/
theorem relational_second_law_left (p : ChronologyPath) :
    (pathToMatrix (ChronologyStep.L :: p)).mass > (pathToMatrix p).mass := by
  have h_nn := pathToMatrix_nonneg p
  rcases h_nn with ⟨ha, hb, hc, hd⟩
  have h_det := pathToMatrix_unimodular p
  dsimp [Mat2Z.det] at h_det
  have h_bd_pos : (pathToMatrix p).b + (pathToMatrix p).d > 0 := by
    by_cases h_zero : (pathToMatrix p).b = 0 ∧ (pathToMatrix p).d = 0
    · rcases h_zero with ⟨hb0, hd0⟩
      rw [hb0, hd0] at h_det
      simp only [Int.zero_mul, Int.mul_zero, Int.sub_zero] at h_det
      omega
    · omega
  dsimp [pathToMatrix, Mat2Z.mul, matL, Mat2Z.mass]
  rw [Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_zero, Int.mul_zero]
  omega

/-- Theorem 6.4 (Relational Second Law — Right Branch): Every right chronological transition
    strictly increases relational mass (`entropy_{n+1} > entropy_n`). -/
theorem relational_second_law_right (p : ChronologyPath) :
    (pathToMatrix (ChronologyStep.R :: p)).mass > (pathToMatrix p).mass := by
  have h_nn := pathToMatrix_nonneg p
  rcases h_nn with ⟨ha, hb, hc, hd⟩
  have h_det := pathToMatrix_unimodular p
  dsimp [Mat2Z.det] at h_det
  have h_ac_pos : (pathToMatrix p).a + (pathToMatrix p).c > 0 := by
    by_cases h_zero : (pathToMatrix p).a = 0 ∧ (pathToMatrix p).c = 0
    · rcases h_zero with ⟨ha0, hc0⟩
      rw [ha0, hc0] at h_det
      simp only [Int.zero_mul, Int.mul_zero, Int.sub_zero] at h_det
      omega
    · omega
  dsimp [pathToMatrix, Mat2Z.mul, matR, Mat2Z.mass]
  rw [Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_zero, Int.mul_zero]
  omega

end PregeometricRelationalTime

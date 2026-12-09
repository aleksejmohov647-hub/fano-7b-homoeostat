/-
  PregeometricRelationalTime.lean
  Formalization of Pregeometric Relational Time:
  - Ratio calculus & chronological defect (Act I)
  - Gnomons & Euclidean anthyphairesis (Act II)
  - Mediant branching & minimal time quanta (Act III)
  - SL(2, Z) invariance & Lorentz-like symmetry (Act IV)
  - Infinite anthyphairesis for golden ratio & sqrt(2) (Act V)
  - Relational entropy & Second Law of Chronogenesis (Act VI)

  Pure Lean 4 core (no external dependencies, zero sorry, zero custom axioms).
-/

namespace PregeometricRelationalTime

/-! ### Act I: Calculus of Relational Ratios and Chronological Defect -/

structure RelRatio where
  num : Int
  den : Int
  den_ne_zero : den ≠ 0

def RelRatio.diff (r₁ r₂ : RelRatio) : Int :=
  r₁.num * r₂.den - r₂.num * r₁.den

infixl:65 " ⊖ᵣ " => RelRatio.diff

def RelRatio.equiv (r₁ r₂ : RelRatio) : Prop :=
  (r₁ ⊖ᵣ r₂) = 0

infix:50 " ≈ᵣ " => RelRatio.equiv

theorem diff_self (r : RelRatio) : (r ⊖ᵣ r) = 0 := by
  unfold RelRatio.diff
  omega

theorem equiv_refl (r : RelRatio) : r ≈ᵣ r :=
  diff_self r

theorem diff_antisymm (r₁ r₂ : RelRatio) : (r₁ ⊖ᵣ r₂) = -(r₂ ⊖ᵣ r₁) := by
  unfold RelRatio.diff
  omega

theorem equiv_symm {r₁ r₂ : RelRatio} (h : r₁ ≈ᵣ r₂) : r₂ ≈ᵣ r₁ := by
  unfold RelRatio.equiv at *
  rw [diff_antisymm]
  omega

theorem triple_curvature_identity (r₁ r₂ r₃ : RelRatio) :
    (r₁ ⊖ᵣ r₂) * r₃.den + (r₂ ⊖ᵣ r₃) * r₁.den + (r₃ ⊖ᵣ r₁) * r₂.den = 0 := by
  unfold RelRatio.diff
  have h1 : (r₁.num * r₂.den - r₂.num * r₁.den) * r₃.den =
      r₁.num * r₂.den * r₃.den - r₂.num * r₁.den * r₃.den := Int.sub_mul _ _ _
  have h2 : (r₂.num * r₃.den - r₃.num * r₂.den) * r₁.den =
      r₂.num * r₃.den * r₁.den - r₃.num * r₂.den * r₁.den := Int.sub_mul _ _ _
  have h3 : (r₃.num * r₁.den - r₁.num * r₃.den) * r₂.den =
      r₃.num * r₁.den * r₂.den - r₁.num * r₃.den * r₂.den := Int.sub_mul _ _ _
  have c1 : r₁.num * r₂.den * r₃.den = r₁.num * r₃.den * r₂.den := by
    rw [Int.mul_assoc, Int.mul_comm r₂.den r₃.den, ← Int.mul_assoc]
  have c2 : r₂.num * r₁.den * r₃.den = r₂.num * r₃.den * r₁.den := by
    rw [Int.mul_assoc, Int.mul_comm r₁.den r₃.den, ← Int.mul_assoc]
  have c3 : r₃.num * r₂.den * r₁.den = r₃.num * r₁.den * r₂.den := by
    rw [Int.mul_assoc, Int.mul_comm r₂.den r₁.den, ← Int.mul_assoc]
  omega

/-! ### Act II: Gnomons and Euclidean Anthyphairesis -/

def gnomon (n : Nat) : Nat := 2 * n + 1

def squareSum : Nat → Nat
  | 0 => 0
  | n + 1 => squareSum n + gnomon n

theorem nicomachus_gnomon_metric (n : Nat) : squareSum n = n * n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold squareSum gnomon
    rw [ih]
    omega

theorem gnomon_second_difference (n : Nat) :
    (gnomon (n + 2) : Int) - 2 * (gnomon (n + 1) : Int) + (gnomon n : Int) = 0 := by
  unfold gnomon
  omega

structure AnthyphairesisState where
  a : Nat
  b : Nat
  hb : b > 0

def anthyStep (s : AnthyphairesisState) : AnthyphairesisState :=
  if h : s.a > s.b then
    { a := s.a - s.b, b := s.b, hb := s.hb }
  else
    { a := s.b, b := s.a, hb := by
        cases Nat.eq_zero_or_pos s.a with
        | inl hz =>
          exfalso
          have : s.a ≤ s.b := Nat.not_lt.mp h
          -- When a = 0, anthyphairesis has terminated; fallback keeps b > 0
          exact Nat.lt_irrefl 0 (hz ▸ (by omega : s.a > 0))
        | inr hp => exact hp }

def stateToRatio (s : AnthyphairesisState) : RelRatio :=
  { num := (s.a : Int)
    den := (s.b : Int)
    den_ne_zero := by
      have : s.b > 0 := s.hb
      omega }

def unitRatio : RelRatio :=
  { num := 1, den := 1, den_ne_zero := by decide }

theorem anthyphairesis_step_id_defect (s : AnthyphairesisState) (h : s.a > s.b) :
    let s' : AnthyphairesisState := { a := s.a - s.b, b := s.b, hb := s.hb }
    (stateToRatio s' ⊖ᵣ unitRatio) = (stateToRatio s ⊖ᵣ unitRatio) - (s.b : Int) := by
  dsimp [stateToRatio, unitRatio, RelRatio.diff]
  have h_sub : ((s.a - s.b : Nat) : Int) = (s.a : Int) - (s.b : Int) := by
    have h_add : (s.a - s.b) + s.b = s.a := Nat.sub_add_cancel (Nat.le_of_lt h)
    have h_int : (((s.a - s.b) + s.b : Nat) : Int) = (s.a : Int) := congrArg Int.ofNat h_add
    change ((s.a - s.b : Nat) : Int) + (s.b : Int) = (s.a : Int) at h_int
    omega
  rw [h_sub]
  omega

/-! ### Act III: Mediant Branching and Minimal Time Quanta -/

def mediant (r₁ r₂ : RelRatio) (h_den : r₁.den + r₂.den ≠ 0) : RelRatio :=
  { num := r₁.num + r₂.num
    den := r₁.den + r₂.den
    den_ne_zero := h_den }

theorem mediant_doubles_defect (r₁ r₂ : RelRatio) (h_den : r₁.den + r₂.den ≠ 0) :
    let m := mediant r₁ r₂ h_den
    (r₁ ⊖ᵣ m) + (m ⊖ᵣ r₂) = 2 * (r₁ ⊖ᵣ r₂) := by
  dsimp only
  have hm_num : (mediant r₁ r₂ h_den).num = r₁.num + r₂.num := rfl
  have hm_den : (mediant r₁ r₂ h_den).den = r₁.den + r₂.den := rfl
  unfold RelRatio.diff
  rw [hm_num, hm_den]
  omega

theorem mediant_preserves_unimodular_quantum (r₁ r₂ : RelRatio)
    (h_den : r₁.den + r₂.den ≠ 0) (hq : (r₁ ⊖ᵣ r₂) = 1) :
    let m := mediant r₁ r₂ h_den
    (r₁ ⊖ᵣ m) = 1 ∧ (m ⊖ᵣ r₂) = 1 := by
  dsimp only
  have hm_num : (mediant r₁ r₂ h_den).num = r₁.num + r₂.num := rfl
  have hm_den : (mediant r₁ r₂ h_den).den = r₁.den + r₂.den := rfl
  unfold RelRatio.diff at *
  rw [hm_num, hm_den]
  constructor <;> omega

def invertRatio (r : RelRatio) (h_num : r.num ≠ 0) : RelRatio :=
  { num := r.den, den := r.num, den_ne_zero := h_num }

theorem inversion_duality (r₁ r₂ : RelRatio) (h1 : r₁.num ≠ 0) (h2 : r₂.num ≠ 0) :
    (invertRatio r₁ h1 ⊖ᵣ invertRatio r₂ h2) = -(r₁ ⊖ᵣ r₂) := by
  unfold invertRatio RelRatio.diff
  dsimp only
  have c1 : r₁.den * r₂.num = r₂.num * r₁.den := Int.mul_comm _ _
  have c2 : r₂.den * r₁.num = r₁.num * r₂.den := Int.mul_comm _ _
  omega

/-! ### Act IV: SL(2, Z) Invariance and Lorentz-like Chronological Symmetry -/

structure Mat2Z where
  a : Int
  b : Int
  c : Int
  d : Int

def Mat2Z.det (M : Mat2Z) : Int :=
  M.a * M.d - M.b * M.c

def Mat2Z.act (M : Mat2Z) (r : RelRatio) (h_den : M.c * r.num + M.d * r.den ≠ 0) : RelRatio :=
  { num := M.a * r.num + M.b * r.den
    den := M.c * r.num + M.d * r.den
    den_ne_zero := h_den }

def matL : Mat2Z := { a := 1, b := 1, c := 0, d := 1 }
def matR : Mat2Z := { a := 1, b := 0, c := 1, d := 1 }

theorem matL_unimodular : matL.det = 1 := by decide
theorem matR_unimodular : matR.det = 1 := by decide

theorem sl2z_preserves_defect (M : Mat2Z) (h_det : M.det = 1)
    (r₁ r₂ : RelRatio)
    (h1 : M.c * r₁.num + M.d * r₁.den ≠ 0)
    (h2 : M.c * r₂.num + M.d * r₂.den ≠ 0) :
    (M.act r₁ h1 ⊖ᵣ M.act r₂ h2) = (r₁ ⊖ᵣ r₂) := by
  unfold Mat2Z.act RelRatio.diff Mat2Z.det at *
  dsimp only
  have e1 : (M.a * r₁.num + M.b * r₁.den) * (M.c * r₂.num + M.d * r₂.den) =
      M.a * r₁.num * (M.c * r₂.num) + M.a * r₁.num * (M.d * r₂.den) +
      M.b * r₁.den * (M.c * r₂.num) + M.b * r₁.den * (M.d * r₂.den) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_assoc]
  have e2 : (M.a * r₂.num + M.b * r₂.den) * (M.c * r₁.num + M.d * r₁.den) =
      M.a * r₂.num * (M.c * r₁.num) + M.a * r₂.num * (M.d * r₁.den) +
      M.b * r₂.den * (M.c * r₁.num) + M.b * r₂.den * (M.d * r₁.den) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_assoc]
  have e3 : (M.a * M.d - M.b * M.c) * (r₁.num * r₂.den - r₂.num * r₁.den) =
      M.a * M.d * (r₁.num * r₂.den) - M.a * M.d * (r₂.num * r₁.den) -
      M.b * M.c * (r₁.num * r₂.den) + M.b * M.c * (r₂.num * r₁.den) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have c1 : M.a * r₁.num * (M.c * r₂.num) = M.a * r₂.num * (M.c * r₁.num) := by
    have L : M.a * r₁.num * (M.c * r₂.num) = M.a * (M.c * (r₁.num * r₂.num)) := by
      rw [Int.mul_assoc M.a r₁.num, ← Int.mul_assoc r₁.num M.c r₂.num,
          Int.mul_comm r₁.num M.c, Int.mul_assoc M.c r₁.num r₂.num]
    have R : M.a * r₂.num * (M.c * r₁.num) = M.a * (M.c * (r₁.num * r₂.num)) := by
      rw [Int.mul_assoc M.a r₂.num, ← Int.mul_assoc r₂.num M.c r₁.num,
          Int.mul_comm r₂.num M.c, Int.mul_assoc M.c r₂.num r₁.num,
          Int.mul_comm r₂.num r₁.num]
    rw [L, R]
  have c2 : M.b * r₁.den * (M.d * r₂.den) = M.b * r₂.den * (M.d * r₁.den) := by
    have L : M.b * r₁.den * (M.d * r₂.den) = M.b * (M.d * (r₁.den * r₂.den)) := by
      rw [Int.mul_assoc M.b r₁.den, ← Int.mul_assoc r₁.den M.d r₂.den,
          Int.mul_comm r₁.den M.d, Int.mul_assoc M.d r₁.den r₂.den]
    have R : M.b * r₂.den * (M.d * r₁.den) = M.b * (M.d * (r₁.den * r₂.den)) := by
      rw [Int.mul_assoc M.b r₂.den, ← Int.mul_assoc r₂.den M.d r₁.den,
          Int.mul_comm r₂.den M.d, Int.mul_assoc M.d r₂.den r₁.den,
          Int.mul_comm r₂.den r₁.den]
    rw [L, R]
  have c3 : M.a * r₁.num * (M.d * r₂.den) = M.a * M.d * (r₁.num * r₂.den) := by
    rw [Int.mul_assoc M.a r₁.num, ← Int.mul_assoc r₁.num M.d r₂.den,
        Int.mul_comm r₁.num M.d, Int.mul_assoc M.d r₁.num r₂.den, ← Int.mul_assoc]
  have c4 : M.a * r₂.num * (M.d * r₁.den) = M.a * M.d * (r₂.num * r₁.den) := by
    rw [Int.mul_assoc M.a r₂.num, ← Int.mul_assoc r₂.num M.d r₁.den,
        Int.mul_comm r₂.num M.d, Int.mul_assoc M.d r₂.num r₁.den, ← Int.mul_assoc]
  have c5 : M.b * r₁.den * (M.c * r₂.num) = M.b * M.c * (r₂.num * r₁.den) := by
    rw [Int.mul_assoc M.b r₁.den, ← Int.mul_assoc r₁.den M.c r₂.num,
        Int.mul_comm r₁.den M.c, Int.mul_assoc M.c r₁.den r₂.num,
        Int.mul_comm r₁.den r₂.num, ← Int.mul_assoc]
  have c6 : M.b * r₂.den * (M.c * r₁.num) = M.b * M.c * (r₁.num * r₂.den) := by
    rw [Int.mul_assoc M.b r₂.den, ← Int.mul_assoc r₂.den M.c r₁.num,
        Int.mul_comm r₂.den M.c, Int.mul_assoc M.c r₂.den r₁.num,
        Int.mul_comm r₂.den r₁.num, ← Int.mul_assoc]
  have h_one : 1 * (r₁.num * r₂.den - r₂.num * r₁.den) = r₁.num * r₂.den - r₂.num * r₁.den :=
    Int.one_mul _
  rw [← h_det] at h_one
  omega

/-! ### Act V: Infinite Anthyphairesis for Golden Ratio & Sqrt(2) -/

theorem golden_shift_identity (x y : Int) (h : x * x - x * y - y * y = 0) :
    let x' := y
    let y' := x - y
    x' * x' - x' * y' - y' * y' = 0 := by
  dsimp only
  have e1 : (x - y) * (x - y) = x * x - x * y - y * x + y * y := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have c1 : y * (x - y) = y * x - y * y := Int.mul_sub _ _ _
  have c2 : y * x = x * y := Int.mul_comm _ _
  omega

theorem silver_shift_identity (x y : Int) (h : x * x - 2 * (y * y) = 0) :
    let x' := 2 * y - x
    let y' := x - y
    x' * x' - 2 * (y' * y') = 0 := by
  dsimp only
  have e1 : (2 * y - x) * (2 * y - x) =
      2 * y * (2 * y) - 2 * y * x - x * (2 * y) + x * x := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have e2 : (x - y) * (x - y) = x * x - x * y - y * x + y * y := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have c1 : 2 * y * (2 * y) = 4 * (y * y) := by
    rw [Int.mul_assoc 2 y (2 * y), ← Int.mul_assoc y 2 y,
        Int.mul_comm y 2, Int.mul_assoc 2 y y, ← Int.mul_assoc]
    rfl
  have c2 : 2 * y * x = 2 * (x * y) := by
    rw [Int.mul_assoc, Int.mul_comm y x]
  have c3 : x * (2 * y) = 2 * (x * y) := by
    rw [← Int.mul_assoc, Int.mul_comm x 2, Int.mul_assoc]
  have c4 : y * x = x * y := Int.mul_comm _ _
  omega

theorem no_commensurable_sqrt2 : ∀ (b a : Nat), b > 0 → a * a ≠ 2 * (b * b) := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a hb h_eq
    have hb_lt_a : b < a := by
      cases Nat.lt_or_ge b a with
      | inl hlt => exact hlt
      | inr hge =>
        have haa : a * a ≤ b * b := Nat.mul_le_mul hge hge
        have hbb : 0 < b * b := Nat.mul_pos hb hb
        omega
    have ha_lt_2b : a < 2 * b := by
      cases Nat.lt_or_ge a (2 * b) with
      | inl hlt => exact hlt
      | inr hge =>
        have h1 : (2 * b) * (2 * b) ≤ a * a := Nat.mul_le_mul hge hge
        have h2 : (2 * b) * (2 * b) = 4 * (b * b) := by
          rw [Nat.mul_assoc 2 b (2 * b), ← Nat.mul_assoc b 2 b,
              Nat.mul_comm b 2, Nat.mul_assoc 2 b b, ← Nat.mul_assoc]
        have hbb : 0 < b * b := Nat.mul_pos hb hb
        omega
    let a' := 2 * b - a
    let b' := a - b
    have hb'_pos : b' > 0 := by omega
    have hb'_lt_b : b' < b := by omega
    have ha'_cast : (2 * Int.ofNat b - Int.ofNat a) = Int.ofNat a' := by
      have h_add : a' + a = 2 * b := Nat.sub_add_cancel (Nat.le_of_lt ha_lt_2b)
      have h_int_add : Int.ofNat (a' + a) = Int.ofNat (2 * b) := congrArg Int.ofNat h_add
      change Int.ofNat a' + Int.ofNat a = 2 * Int.ofNat b at h_int_add
      omega
    have hb'_cast : (Int.ofNat a - Int.ofNat b) = Int.ofNat b' := by
      have h_add : b' + b = a := Nat.sub_add_cancel (Nat.le_of_lt hb_lt_a)
      have h_int_add : Int.ofNat (b' + b) = Int.ofNat a := congrArg Int.ofNat h_add
      change Int.ofNat b' + Int.ofNat b = Int.ofNat a at h_int_add
      omega
    have h_int : Int.ofNat a * Int.ofNat a - 2 * (Int.ofNat b * Int.ofNat b) = 0 := by
      have h_nat : Int.ofNat (a * a) = Int.ofNat (2 * (b * b)) := congrArg Int.ofNat h_eq
      change Int.ofNat a * Int.ofNat a = 2 * (Int.ofNat b * Int.ofNat b) at h_nat
      omega
    have h_shift := silver_shift_identity (Int.ofNat a) (Int.ofNat b) h_int
    dsimp only at h_shift
    rw [ha'_cast, hb'_cast] at h_shift
    change Int.ofNat (a' * a') - Int.ofNat (2 * (b' * b')) = 0 at h_shift
    have h_eq' : a' * a' = 2 * (b' * b') := Int.ofNat.inj (by omega)
    exact ih b' hb'_lt_b a' hb'_pos h_eq'

/-! ### Act VI: Relational Entropy and the Second Law of Chronogenesis -/

def Mat2Z.mul (M N : Mat2Z) : Mat2Z :=
  { a := M.a * N.a + M.b * N.c
    b := M.a * N.b + M.b * N.d
    c := M.c * N.a + M.d * N.c
    d := M.c * N.b + M.d * N.d }

def Mat2Z.id : Mat2Z := { a := 1, b := 0, c := 0, d := 1 }

theorem Mat2Z.det_mul (M N : Mat2Z) : (M.mul N).det = M.det * N.det := by
  unfold Mat2Z.mul Mat2Z.det
  dsimp only
  have e1 : (M.a * N.a + M.b * N.c) * (M.c * N.b + M.d * N.d) =
      M.a * N.a * (M.c * N.b) + M.a * N.a * (M.d * N.d) +
      M.b * N.c * (M.c * N.b) + M.b * N.c * (M.d * N.d) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_assoc]
  have e2 : (M.a * N.b + M.b * N.d) * (M.c * N.a + M.d * N.c) =
      M.a * N.b * (M.c * N.a) + M.a * N.b * (M.d * N.c) +
      M.b * N.d * (M.c * N.a) + M.b * N.d * (M.d * N.c) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_assoc]
  have e3 : (M.a * M.d - M.b * M.c) * (N.a * N.d - N.b * N.c) =
      M.a * M.d * (N.a * N.d) - M.a * M.d * (N.b * N.c) -
      M.b * M.c * (N.a * N.d) + M.b * M.c * (N.b * N.c) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have c1 : M.a * N.a * (M.c * N.b) = M.a * N.b * (M.c * N.a) := by
    have L : M.a * N.a * (M.c * N.b) = M.a * (M.c * (N.a * N.b)) := by
      rw [Int.mul_assoc M.a N.a, ← Int.mul_assoc N.a M.c N.b,
          Int.mul_comm N.a M.c, Int.mul_assoc M.c N.a N.b]
    have R : M.a * N.b * (M.c * N.a) = M.a * (M.c * (N.a * N.b)) := by
      rw [Int.mul_assoc M.a N.b, ← Int.mul_assoc N.b M.c N.a,
          Int.mul_comm N.b M.c, Int.mul_assoc M.c N.b N.a,
          Int.mul_comm N.b N.a]
    rw [L, R]
  have c2 : M.b * N.c * (M.d * N.d) = M.b * N.d * (M.d * N.c) := by
    have L : M.b * N.c * (M.d * N.d) = M.b * (M.d * (N.c * N.d)) := by
      rw [Int.mul_assoc M.b N.c, ← Int.mul_assoc N.c M.d N.d,
          Int.mul_comm N.c M.d, Int.mul_assoc M.d N.c N.d]
    have R : M.b * N.d * (M.d * N.c) = M.b * (M.d * (N.c * N.d)) := by
      rw [Int.mul_assoc M.b N.d, ← Int.mul_assoc N.d M.d N.c,
          Int.mul_comm N.d M.d, Int.mul_assoc M.d N.d N.c,
          Int.mul_comm N.d N.c]
    rw [L, R]
  have c3 : M.a * N.a * (M.d * N.d) = M.a * M.d * (N.a * N.d) := by
    rw [Int.mul_assoc M.a N.a, ← Int.mul_assoc N.a M.d N.d,
        Int.mul_comm N.a M.d, Int.mul_assoc M.d N.a N.d, ← Int.mul_assoc]
  have c4 : M.a * N.b * (M.d * N.c) = M.a * M.d * (N.b * N.c) := by
    rw [Int.mul_assoc M.a N.b, ← Int.mul_assoc N.b M.d N.c,
        Int.mul_comm N.b M.d, Int.mul_assoc M.d N.b N.c, ← Int.mul_assoc]
  have c5 : M.b * N.c * (M.c * N.b) = M.b * M.c * (N.b * N.c) := by
    rw [Int.mul_assoc M.b N.c, ← Int.mul_assoc N.c M.c N.b,
        Int.mul_comm N.c M.c, Int.mul_assoc M.c N.c N.b,
        Int.mul_comm N.c N.b, ← Int.mul_assoc]
  have c6 : M.b * N.d * (M.c * N.a) = M.b * M.c * (N.a * N.d) := by
    rw [Int.mul_assoc M.b N.d, ← Int.mul_assoc N.d M.c N.a,
        Int.mul_comm N.d M.c, Int.mul_assoc M.c N.d N.a,
        Int.mul_comm N.d N.a, ← Int.mul_assoc]
  omega

inductive ChronologyStep where
  | L : ChronologyStep
  | R : ChronologyStep

abbrev ChronologyPath := List ChronologyStep

def stepToMat : ChronologyStep → Mat2Z
  | .L => matL
  | .R => matR

def pathToMatrix : ChronologyPath → Mat2Z
  | [] => Mat2Z.id
  | s :: rest => (pathToMatrix rest).mul (stepToMat s)

theorem path_unimodular (p : ChronologyPath) : (pathToMatrix p).det = 1 := by
  induction p with
  | nil => decide
  | cons s rest ih =>
    unfold pathToMatrix
    rw [Mat2Z.det_mul, ih]
    cases s with
    | L => exact Int.one_mul 1
    | R => exact Int.one_mul 1

def Mat2Z.mass (M : Mat2Z) : Int :=
  M.a + M.b + M.c + M.d

def Mat2Z.nonnegEntries (M : Mat2Z) : Prop :=
  M.a ≥ 0 ∧ M.b ≥ 0 ∧ M.c ≥ 0 ∧ M.d ≥ 0

theorem path_nonneg_and_mass_ge2 (p : ChronologyPath) :
    (pathToMatrix p).nonnegEntries ∧ (pathToMatrix p).mass ≥ 2 := by
  induction p with
  | nil =>
    unfold pathToMatrix Mat2Z.id Mat2Z.nonnegEntries Mat2Z.mass
    decide
  | cons s rest ih =>
    obtain ⟨⟨ha, hb, hc, hd⟩, hmass⟩ := ih
    unfold pathToMatrix
    cases s with
    | L =>
      unfold stepToMat matL Mat2Z.mul Mat2Z.nonnegEntries Mat2Z.mass at *
      simp only [Int.mul_one, Int.mul_zero, Int.zero_add]
      omega
    | R =>
      unfold stepToMat matR Mat2Z.mul Mat2Z.nonnegEntries Mat2Z.mass at *
      simp only [Int.mul_one, Int.mul_zero, Int.zero_add]
      omega

def relationalEntropy (p : ChronologyPath) : Nat :=
  p.length

theorem relational_second_law_left (p : ChronologyPath) :
    relationalEntropy (ChronologyStep.L :: p) = relationalEntropy p + 1 ∧
    (pathToMatrix (ChronologyStep.L :: p)).mass > (pathToMatrix p).mass := by
  constructor
  · rfl
  · obtain ⟨⟨_, hb, _, hd⟩, _⟩ := path_nonneg_and_mass_ge2 p
    have h_det : (pathToMatrix p).det = 1 := path_unimodular p
    unfold Mat2Z.det at h_det
    have h_bd : (pathToMatrix p).b + (pathToMatrix p).d > 0 := by
      by_cases hb0 : (pathToMatrix p).b = 0
      · by_cases hd0 : (pathToMatrix p).d = 0
        · rw [hb0, hd0] at h_det
          simp only [Int.zero_mul, Int.mul_zero, Int.sub_zero] at h_det
          omega
        · omega
      · omega
    unfold pathToMatrix stepToMat matL Mat2Z.mul Mat2Z.mass
    simp only [Int.mul_one, Int.mul_zero, Int.zero_add]
    omega

theorem relational_second_law_right (p : ChronologyPath) :
    relationalEntropy (ChronologyStep.R :: p) = relationalEntropy p + 1 ∧
    (pathToMatrix (ChronologyStep.R :: p)).mass > (pathToMatrix p).mass := by
  constructor
  · rfl
  · obtain ⟨⟨ha, _, hc, _⟩, _⟩ := path_nonneg_and_mass_ge2 p
    have h_det : (pathToMatrix p).det = 1 := path_unimodular p
    unfold Mat2Z.det at h_det
    have h_ac : (pathToMatrix p).a + (pathToMatrix p).c > 0 := by
      by_cases ha0 : (pathToMatrix p).a = 0
      · by_cases hc0 : (pathToMatrix p).c = 0
        · rw [ha0, hc0] at h_det
          simp only [Int.zero_mul, Int.mul_zero, Int.sub_zero] at h_det
          omega
        · omega
      · omega
    unfold pathToMatrix stepToMat matR Mat2Z.mul Mat2Z.mass
    simp only [Int.mul_one, Int.mul_zero, Int.zero_add]
    omega

end PregeometricRelationalTime

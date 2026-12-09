/-
  PregeometricRelationalTime-v24.lean
  Pure Lean 4 (no Mathlib, zero sorry, zero custom axioms)
  Formalizing Pregeometric Relational Time:
  Act I   : Relational Ratio Calculus & Chronological Defect
  Act II  : Gnomon Metric & Anthyphairesis
  Act III : Farey Mediant & Unimodular Time Quanta
  Act IV  : SL(2, Z) Lorentz-like Invariance
  Act V   : Infinite Anthyphairesis for Golden Ratio & Sqrt(2)
  Act VI  : Relational Entropy & Second Law of Relational Thermodynamics
-/

-- ============================================================================
-- ACT I: RELATIONAL RATIO CALCULUS & CHRONOLOGICAL DEFECT
-- ============================================================================

structure RelRatio where
  num : Int
  den : Int
  den_ne_zero : den ≠ 0

def RelRatio.id : RelRatio := ⟨1, 1, by decide⟩

def RelRatio.diff (r₁ r₂ : RelRatio) : Int :=
  r₁.num * r₂.den - r₂.num * r₁.den

infixl:65 " ⊖ᵣ " => RelRatio.diff

def RelRatio.equiv (r₁ r₂ : RelRatio) : Prop :=
  (r₁ ⊖ᵣ r₂) = 0

infix:50 " ≈ᵣ " => RelRatio.equiv

theorem RelRatio.equiv_refl (r : RelRatio) : r ≈ᵣ r := by
  dsimp [RelRatio.equiv, RelRatio.diff]
  omega

theorem RelRatio.diff_antisymm (r₁ r₂ : RelRatio) :
    (r₁ ⊖ᵣ r₂) = -(r₂ ⊖ᵣ r₁) := by
  dsimp [RelRatio.diff]
  omega

theorem RelRatio.equiv_symm {r₁ r₂ : RelRatio} (h : r₁ ≈ᵣ r₂) : r₂ ≈ᵣ r₁ := by
  have h1 := RelRatio.diff_antisymm r₁ r₂
  dsimp [RelRatio.equiv] at h ⊢
  omega

theorem triple_curvature_identity (r₁ r₂ r₃ : RelRatio) :
    r₃.den * (r₁ ⊖ᵣ r₂) + r₁.den * (r₂ ⊖ᵣ r₃) = r₂.den * (r₁ ⊖ᵣ r₃) := by
  dsimp [RelRatio.diff]
  simp only [Int.mul_sub]
  have t1 : r₃.den * (r₁.num * r₂.den) = r₂.den * (r₁.num * r₃.den) := by
    rw [← Int.mul_assoc, Int.mul_comm (r₃.den * r₁.num) r₂.den, Int.mul_comm r₃.den r₁.num]
  have t2 : r₃.den * (r₂.num * r₁.den) = r₁.den * (r₂.num * r₃.den) := by
    rw [← Int.mul_assoc, Int.mul_comm (r₃.den * r₂.num) r₁.den, Int.mul_comm r₃.den r₂.num]
  have t3 : r₁.den * (r₃.num * r₂.den) = r₂.den * (r₃.num * r₁.den) := by
    rw [← Int.mul_assoc, Int.mul_comm (r₁.den * r₃.num) r₂.den, Int.mul_comm r₁.den r₃.num]
  omega

-- ============================================================================
-- ACT II: GNOMON METRIC & ANTHYPHAIRESIS
-- ============================================================================

def gnomon (k : Nat) : Int := 2 * Int.ofNat k + 1

theorem nicomachus_gnomon_metric (k : Nat) :
    Int.ofNat (k + 1) * Int.ofNat (k + 1) - Int.ofNat k * Int.ofNat k = gnomon k := by
  dsimp [gnomon]
  have h_succ : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
  rw [h_succ]
  simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
  omega

theorem gnomon_second_difference (k : Nat) :
    gnomon (k + 1) - gnomon k = 2 := by
  dsimp [gnomon]
  have h_succ : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
  rw [h_succ]
  simp only [Int.mul_add, Int.mul_one]
  omega

structure AnthyphairesisState where
  a : Int
  b : Int
  b_pos : b > 0
  a_gt_b : a > b

def AnthyphairesisState.toRatio (s : AnthyphairesisState) : RelRatio :=
  ⟨s.a, s.b, by have := s.b_pos; omega⟩

def AnthyphairesisState.step (s : AnthyphairesisState) : RelRatio :=
  ⟨s.a - s.b, s.b, by have := s.b_pos; omega⟩

theorem anthyphairesis_step_id_defect (s : AnthyphairesisState) :
    (s.step ⊖ᵣ RelRatio.id) = (s.toRatio ⊖ᵣ RelRatio.id) - s.b := by
  dsimp [RelRatio.diff, AnthyphairesisState.step, AnthyphairesisState.toRatio, RelRatio.id]
  simp only [Int.mul_one, Int.one_mul]
  omega

-- ============================================================================
-- ACT III: FAREY MEDIANT & UNIMODULAR TIME QUANTA
-- ============================================================================

def mediant (r₁ r₂ : RelRatio) (h_den : r₁.den + r₂.den ≠ 0) : RelRatio :=
  ⟨r₁.num + r₂.num, r₁.den + r₂.den, h_den⟩

theorem mediant_left_arm_defect (r₁ r₂ : RelRatio) (h_den : r₁.den + r₂.den ≠ 0) :
    (r₁ ⊖ᵣ mediant r₁ r₂ h_den) = (r₁ ⊖ᵣ r₂) := by
  dsimp [RelRatio.diff, mediant]
  simp only [Int.mul_add, Int.add_mul]
  omega

theorem mediant_right_arm_defect (r₁ r₂ : RelRatio) (h_den : r₁.den + r₂.den ≠ 0) :
    (mediant r₁ r₂ h_den ⊖ᵣ r₂) = (r₁ ⊖ᵣ r₂) := by
  dsimp [RelRatio.diff, mediant]
  simp only [Int.mul_add, Int.add_mul]
  omega

theorem mediant_doubles_defect (r₁ r₂ : RelRatio) (h_den : r₁.den + r₂.den ≠ 0) :
    (r₁ ⊖ᵣ mediant r₁ r₂ h_den) + (mediant r₁ r₂ h_den ⊖ᵣ r₂) = 2 * (r₁ ⊖ᵣ r₂) := by
  rw [mediant_left_arm_defect, mediant_right_arm_defect]
  omega

theorem mediant_preserves_unimodular_quantum (r₁ r₂ : RelRatio)
    (h_den : r₁.den + r₂.den ≠ 0) (h_q : (r₁ ⊖ᵣ r₂) = 1) :
    (r₁ ⊖ᵣ mediant r₁ r₂ h_den) = 1 ∧ (mediant r₁ r₂ h_den ⊖ᵣ r₂) = 1 := by
  constructor
  · rw [mediant_left_arm_defect]; exact h_q
  · rw [mediant_right_arm_defect]; exact h_q

-- ============================================================================
-- ACT IV: SL(2, Z) LORENTZ-LIKE INVARIANCE
-- ============================================================================

structure Mat2Z where
  a : Int
  b : Int
  c : Int
  d : Int

def Mat2Z.det (M : Mat2Z) : Int :=
  M.a * M.d - M.b * M.c

def Mat2Z.act (M : Mat2Z) (r : RelRatio)
    (h_den : M.c * r.num + M.d * r.den ≠ 0) : RelRatio :=
  ⟨M.a * r.num + M.b * r.den, M.c * r.num + M.d * r.den, h_den⟩

def matL : Mat2Z := ⟨1, 0, 1, 1⟩
def matR : Mat2Z := ⟨1, 1, 0, 1⟩

theorem matL_unimodular : matL.det = 1 := by
  dsimp [Mat2Z.det, matL]
  omega

theorem matR_unimodular : matR.det = 1 := by
  dsimp [Mat2Z.det, matR]
  omega

theorem sl2z_preserves_diff (M : Mat2Z) (h_det : M.det = 1)
    (r₁ r₂ : RelRatio)
    (h₁ : M.c * r₁.num + M.d * r₁.den ≠ 0)
    (h₂ : M.c * r₂.num + M.d * r₂.den ≠ 0) :
    (M.act r₁ h₁ ⊖ᵣ M.act r₂ h₂) = (r₁ ⊖ᵣ r₂) := by
  dsimp [Mat2Z.det] at h_det
  dsimp [RelRatio.diff, Mat2Z.act]
  simp only [Int.add_mul, Int.mul_add]
  have c_ac : M.a * r₁.num * (M.c * r₂.num) = M.a * r₂.num * (M.c * r₁.num) := by
    rw [Int.mul_assoc, ← Int.mul_assoc r₁.num M.c r₂.num, Int.mul_comm r₁.num M.c,
        Int.mul_assoc M.c r₁.num r₂.num, Int.mul_comm r₁.num r₂.num,
        ← Int.mul_assoc M.c r₂.num r₁.num, Int.mul_comm M.c r₂.num,
        Int.mul_assoc r₂.num M.c r₁.num, ← Int.mul_assoc]
  have c_bd : M.b * r₁.den * (M.d * r₂.den) = M.b * r₂.den * (M.d * r₁.den) := by
    rw [Int.mul_assoc, ← Int.mul_assoc r₁.den M.d r₂.den, Int.mul_comm r₁.den M.d,
        Int.mul_assoc M.d r₁.den r₂.den, Int.mul_comm r₁.den r₂.den,
        ← Int.mul_assoc M.d r₂.den r₁.den, Int.mul_comm M.d r₂.den,
        Int.mul_assoc r₂.den M.d r₁.den, ← Int.mul_assoc]
  have c_ad1 : M.a * r₁.num * (M.d * r₂.den) = (M.a * M.d) * (r₁.num * r₂.den) := by
    rw [Int.mul_assoc, ← Int.mul_assoc r₁.num M.d r₂.den, Int.mul_comm r₁.num M.d,
        Int.mul_assoc M.d r₁.num r₂.den, ← Int.mul_assoc]
  have c_bc1 : M.b * r₁.den * (M.c * r₂.num) = (M.b * M.c) * (r₂.num * r₁.den) := by
    rw [Int.mul_assoc, ← Int.mul_assoc r₁.den M.c r₂.num, Int.mul_comm r₁.den M.c,
        Int.mul_assoc M.c r₁.den r₂.num, Int.mul_comm r₁.den r₂.num, ← Int.mul_assoc]
  have c_bc2 : M.b * r₂.den * (M.c * r₁.num) = (M.b * M.c) * (r₁.num * r₂.den) := by
    rw [Int.mul_assoc, ← Int.mul_assoc r₂.den M.c r₁.num, Int.mul_comm r₂.den M.c,
        Int.mul_assoc M.c r₂.den r₁.num, Int.mul_comm r₂.den r₁.num, ← Int.mul_assoc]
  have c_ad2 : M.a * r₂.num * (M.d * r₁.den) = (M.a * M.d) * (r₂.num * r₁.den) := by
    rw [Int.mul_assoc, ← Int.mul_assoc r₂.num M.d r₁.den, Int.mul_comm r₂.num M.d,
        Int.mul_assoc M.d r₂.num r₁.den, ← Int.mul_assoc]
  have h_det1 : (M.a * M.d - M.b * M.c) * (r₁.num * r₂.den) = 1 * (r₁.num * r₂.den) := by
    rw [h_det]
  have h_det2 : (M.a * M.d - M.b * M.c) * (r₂.num * r₁.den) = 1 * (r₂.num * r₁.den) := by
    rw [h_det]
  simp only [Int.sub_mul, Int.one_mul] at h_det1 h_det2
  omega

-- ============================================================================
-- ACT V: INFINITE ANTHYPHAIRESIS FOR GOLDEN RATIO & SQRT(2)
-- ============================================================================

def IsGoldenFixedPoint (a b : Int) : Prop :=
  a * a - a * b - b * b = 0

theorem golden_anthyphairesis_self_similar (a b : Int) (h : IsGoldenFixedPoint a b) :
    IsGoldenFixedPoint (a + b) a := by
  dsimp [IsGoldenFixedPoint] at h ⊢
  simp only [Int.add_mul, Int.mul_add]
  omega

def IsSqrt2FixedPoint (a b : Int) : Prop :=
  a * a = 2 * (b * b)

theorem sqrt2_anthyphairesis_self_similar (a b : Int) (h : IsSqrt2FixedPoint a b) :
    IsSqrt2FixedPoint (a + 2 * b) (a + b) := by
  dsimp [IsSqrt2FixedPoint] at h ⊢
  have h22 : (2 : Int) * 2 = 4 := rfl
  have h2p2 : (2 : Int) + 2 = 4 := rfl
  have h1p1 : (1 : Int) + 1 = 2 := rfl
  have lhs_exp : (a + 2 * b) * (a + 2 * b) = a * a + 4 * (a * b) + 4 * (b * b) := by
    simp only [Int.add_mul, Int.mul_add]
    have t1 : 2 * b * a = 2 * (a * b) := by rw [Int.mul_assoc, Int.mul_comm b a]
    have t2 : a * (2 * b) = 2 * (a * b) := by
      rw [← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc]
    have t3 : 2 * b * (2 * b) = 4 * (b * b) := by
      rw [Int.mul_assoc, ← Int.mul_assoc b 2 b, Int.mul_comm b 2,
          Int.mul_assoc 2 b b, ← Int.mul_assoc, h22]
    rw [t1, t2, t3]
    have t4 : 2 * (a * b) + 2 * (a * b) = 4 * (a * b) := by
      rw [← Int.add_mul 2 2 (a * b), h2p2]
    omega
  have rhs_exp : 2 * ((a + b) * (a + b)) = 2 * (a * a) + 4 * (a * b) + 2 * (b * b) := by
    simp only [Int.add_mul, Int.mul_add]
    have s1 : b * a = a * b := Int.mul_comm b a
    rw [s1]
    have s2 : a * b + a * b = 2 * (a * b) := by
      have s2a : (1 : Int) * (a * b) + (1 : Int) * (a * b) = 2 * (a * b) := by
        rw [← Int.add_mul 1 1 (a * b), h1p1]
      simp only [Int.one_mul] at s2a
      exact s2a
    have s3 : 2 * (2 * (a * b)) = 4 * (a * b) := by
      rw [← Int.mul_assoc, h22]
    omega
  omega

theorem sqrt2_step_descent (a b : Int) (h : a * a = 2 * (b * b)) :
    (2 * b - a) * (2 * b - a) = 2 * ((a - b) * (a - b)) := by
  have h22 : (2 : Int) * 2 = 4 := rfl
  have h2p2 : (2 : Int) + 2 = 4 := rfl
  have lhs_exp : (2 * b - a) * (2 * b - a) = 4 * (b * b) - 4 * (a * b) + a * a := by
    simp only [Int.sub_mul, Int.mul_sub]
    have t1 : 2 * b * (2 * b) = 4 * (b * b) := by
      rw [Int.mul_assoc, ← Int.mul_assoc b 2 b, Int.mul_comm b 2,
          Int.mul_assoc 2 b b, ← Int.mul_assoc, h22]
    have t2 : a * (2 * b) = 2 * (a * b) := by
      rw [← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc]
    have t3 : 2 * b * a = 2 * (a * b) := by
      rw [Int.mul_assoc, Int.mul_comm b a]
    rw [t1, t2, t3]
    have t4 : 2 * (a * b) + 2 * (a * b) = 4 * (a * b) := by
      rw [← Int.add_mul 2 2 (a * b), h2p2]
    omega
  have rhs_exp : 2 * ((a - b) * (a - b)) = 2 * (a * a) - 4 * (a * b) + 2 * (b * b) := by
    simp only [Int.sub_mul, Int.mul_sub]
    have s1 : b * a = a * b := Int.mul_comm b a
    rw [s1]
    have s2 : 2 * (a * b + a * b) = 4 * (a * b) := by
      rw [Int.mul_add]
      have s2a : 2 * (a * b) + 2 * (a * b) = 4 * (a * b) := by
        rw [← Int.add_mul 2 2 (a * b), h2p2]
      exact s2a
    omega
  omega

theorem no_commensurable_sqrt2 (a b : Nat) (hb : b > 0) : a * a ≠ 2 * (b * b) := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    intro h_eq
    have ha_pos : a > 0 := by
      cases a with
      | zero =>
        have h_rhs : 2 * (b * b) > 0 := Nat.mul_pos (by decide) (Nat.mul_pos hb hb)
        omega
      | succ n => exact Nat.zero_lt_succ n
    have hb_lt_a : b < a := by
      by_cases h_le : a ≤ b
      · have h_sq : a * a ≤ b * b := Nat.mul_le_mul h_le h_le
        have h_bb : b * b > 0 := Nat.mul_pos hb hb
        omega
      · omega
    have ha_lt_2b : a < 2 * b := by
      by_cases h_ge : 2 * b ≤ a
      · have h_sq : (2 * b) * (2 * b) ≤ a * a := Nat.mul_le_mul h_ge h_ge
        have h_4b : (2 * b) * (2 * b) = 4 * (b * b) := by
          rw [Nat.mul_assoc, ← Nat.mul_assoc b 2 b, Nat.mul_comm b 2,
              Nat.mul_assoc 2 b b, ← Nat.mul_assoc]
        have h_bb : b * b > 0 := Nat.mul_pos hb hb
        omega
      · omega
    let a' : Nat := 2 * b - a
    let b' : Nat := a - b
    have hb'_pos : b' > 0 := by omega
    have ha'_lt_a : a' < a := by omega
    have h_int : Int.ofNat a * Int.ofNat a = 2 * (Int.ofNat b * Int.ofNat b) := by
      have h_nat : Int.ofNat (a * a) = Int.ofNat (2 * (b * b)) := congrArg Int.ofNat h_eq
      exact h_nat
    have ha'_cast : (2 * Int.ofNat b - Int.ofNat a) = Int.ofNat a' := by
      have h_sub : a' + a = 2 * b := Nat.sub_add_cancel (Nat.le_of_lt ha_lt_2b)
      have h_c : Int.ofNat (a' + a) = Int.ofNat (2 * b) := congrArg Int.ofNat h_sub
      change Int.ofNat a' + Int.ofNat a = 2 * Int.ofNat b at h_c
      omega
    have hb'_cast : (Int.ofNat a - Int.ofNat b) = Int.ofNat b' := by
      have h_sub : b' + b = a := Nat.sub_add_cancel (Nat.le_of_lt hb_lt_a)
      have h_c : Int.ofNat (b' + b) = Int.ofNat a := congrArg Int.ofNat h_sub
      change Int.ofNat b' + Int.ofNat b = Int.ofNat a at h_c
      omega
    have h_desc := sqrt2_step_descent (Int.ofNat a) (Int.ofNat b) h_int
    rw [ha'_cast, hb'_cast] at h_desc
    have h_nat_desc : a' * a' = 2 * (b' * b') := by
      have h_c : Int.ofNat (a' * a') = Int.ofNat (2 * (b' * b')) := h_desc
      exact Int.ofNat.inj h_c
    exact ih a' ha'_lt_a b' hb'_pos h_nat_desc

-- ============================================================================
-- ACT VI: RELATIONAL ENTROPY & SECOND LAW OF RELATIONAL THERMODYNAMICS
-- ============================================================================

def Mat2Z.mul (M N : Mat2Z) : Mat2Z :=
  { a := M.a * N.a + M.b * N.c
    b := M.a * N.b + M.b * N.d
    c := M.c * N.a + M.d * N.c
    d := M.c * N.b + M.d * N.d }

def Mat2Z.id : Mat2Z := ⟨1, 0, 0, 1⟩

theorem Mat2Z.det_id : Mat2Z.id.det = 1 := by
  dsimp [Mat2Z.det, Mat2Z.id]
  omega

theorem Mat2Z.det_mul (M N : Mat2Z) : (M.mul N).det = M.det * N.det := by
  dsimp [Mat2Z.det, Mat2Z.mul]
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  have c1 : M.a * N.a * (M.c * N.b) = M.a * N.b * (M.c * N.a) := by
    rw [Int.mul_assoc, ← Int.mul_assoc N.a M.c N.b, Int.mul_comm N.a M.c,
        Int.mul_assoc M.c N.a N.b, Int.mul_comm N.a N.b,
        ← Int.mul_assoc M.c N.b N.a, Int.mul_comm M.c N.b,
        Int.mul_assoc N.b M.c N.a, ← Int.mul_assoc]
  have c2 : M.b * N.c * (M.d * N.d) = M.b * N.d * (M.d * N.c) := by
    rw [Int.mul_assoc, ← Int.mul_assoc N.c M.d N.d, Int.mul_comm N.c M.d,
        Int.mul_assoc M.d N.c N.d, Int.mul_comm N.c N.d,
        ← Int.mul_assoc M.d N.d N.c, Int.mul_comm M.d N.d,
        Int.mul_assoc N.d M.d N.c, ← Int.mul_assoc]
  have d1 : M.a * N.a * (M.d * N.d) = M.a * M.d * (N.a * N.d) := by
    rw [Int.mul_assoc, ← Int.mul_assoc N.a M.d N.d, Int.mul_comm N.a M.d,
        Int.mul_assoc M.d N.a N.d, ← Int.mul_assoc]
  have d2 : M.b * N.c * (M.c * N.b) = M.b * M.c * (N.b * N.c) := by
    rw [Int.mul_assoc, ← Int.mul_assoc N.c M.c N.b, Int.mul_comm N.c M.c,
        Int.mul_assoc M.c N.c N.b, Int.mul_comm N.c N.b, ← Int.mul_assoc]
  have d3 : M.a * N.b * (M.d * N.c) = M.a * M.d * (N.b * N.c) := by
    rw [Int.mul_assoc, ← Int.mul_assoc N.b M.d N.c, Int.mul_comm N.b M.d,
        Int.mul_assoc M.d N.b N.c, ← Int.mul_assoc]
  have d4 : M.b * N.d * (M.c * N.a) = M.b * M.c * (N.a * N.d) := by
    rw [Int.mul_assoc, ← Int.mul_assoc N.d M.c N.a, Int.mul_comm N.d M.c,
        Int.mul_assoc M.c N.d N.a, Int.mul_comm N.d N.a, ← Int.mul_assoc]
  omega

inductive ChronologyStep where
  | L : ChronologyStep
  | R : ChronologyStep

def pathToMatrix : List ChronologyStep → Mat2Z
  | [] => Mat2Z.id
  | ChronologyStep.L :: rest => (pathToMatrix rest).mul matL
  | ChronologyStep.R :: rest => (pathToMatrix rest).mul matR

theorem pathToMatrix_unimodular (p : List ChronologyStep) :
    (pathToMatrix p).det = 1 := by
  induction p with
  | nil => exact Mat2Z.det_id
  | cons s rest ih =>
    cases s
    · dsimp [pathToMatrix]
      rw [Mat2Z.det_mul, ih, matL_unimodular]
      rfl
    · dsimp [pathToMatrix]
      rw [Mat2Z.det_mul, ih, matR_unimodular]
      rfl

def relationalEntropy (p : List ChronologyStep) : Nat := p.length

theorem second_law_relational_entropy (p : List ChronologyStep) (s : ChronologyStep) :
    relationalEntropy (s :: p) > relationalEntropy p := by
  dsimp [relationalEntropy]
  omega

def Mat2Z.mass (M : Mat2Z) : Int := M.a + M.b + M.c + M.d

theorem pathToMatrix_nonneg (p : List ChronologyStep) :
    (pathToMatrix p).a ≥ 0 ∧ (pathToMatrix p).b ≥ 0 ∧
    (pathToMatrix p).c ≥ 0 ∧ (pathToMatrix p).d ≥ 0 := by
  induction p with
  | nil =>
    dsimp [pathToMatrix, Mat2Z.id]
    omega
  | cons s rest ih =>
    obtain ⟨ha, hb, hc, hd⟩ := ih
    cases s
    · dsimp [pathToMatrix, Mat2Z.mul, matL]
      simp only [Int.mul_one, Int.mul_zero]
      omega
    · dsimp [pathToMatrix, Mat2Z.mul, matR]
      simp only [Int.mul_one, Int.mul_zero]
      omega

theorem pathToMatrix_mass_ge_two (p : List ChronologyStep) :
    (pathToMatrix p).mass ≥ 2 := by
  induction p with
  | nil =>
    dsimp [pathToMatrix, Mat2Z.id, Mat2Z.mass]
    omega
  | cons s rest ih =>
    have ⟨ha, hb, hc, hd⟩ := pathToMatrix_nonneg rest
    dsimp [Mat2Z.mass] at ih
    cases s
    · dsimp [pathToMatrix, Mat2Z.mul, matL, Mat2Z.mass]
      simp only [Int.mul_one, Int.mul_zero]
      omega
    · dsimp [pathToMatrix, Mat2Z.mul, matR, Mat2Z.mass]
      simp only [Int.mul_one, Int.mul_zero]
      omega

theorem relational_second_law_left (p : List ChronologyStep) :
    (pathToMatrix (ChronologyStep.L :: p)).mass > (pathToMatrix p).mass := by
  have ⟨ha, hb, hc, hd⟩ := pathToMatrix_nonneg p
  have h_det := pathToMatrix_unimodular p
  dsimp [Mat2Z.det] at h_det
  have h_bd_pos : (pathToMatrix p).b + (pathToMatrix p).d > 0 := by
    by_cases h_zero : (pathToMatrix p).b = 0 ∧ (pathToMatrix p).d = 0
    · obtain ⟨hb0, hd0⟩ := h_zero
      rw [hb0, hd0] at h_det
      simp only [Int.mul_zero, Int.zero_mul] at h_det
      omega
    · omega
  dsimp [pathToMatrix, Mat2Z.mul, matL, Mat2Z.mass]
  simp only [Int.mul_one, Int.mul_zero]
  omega

theorem relational_second_law_right (p : List ChronologyStep) :
    (pathToMatrix (ChronologyStep.R :: p)).mass > (pathToMatrix p).mass := by
  have ⟨ha, hb, hc, hd⟩ := pathToMatrix_nonneg p
  have h_det := pathToMatrix_unimodular p
  dsimp [Mat2Z.det] at h_det
  have h_ac_pos : (pathToMatrix p).a + (pathToMatrix p).c > 0 := by
    by_cases h_zero : (pathToMatrix p).a = 0 ∧ (pathToMatrix p).c = 0
    · obtain ⟨ha0, hc0⟩ := h_zero
      rw [ha0, hc0] at h_det
      simp only [Int.mul_zero, Int.zero_mul] at h_det
      omega
    · omega
  dsimp [pathToMatrix, Mat2Z.mul, matR, Mat2Z.mass]
  simp only [Int.mul_one, Int.mul_zero]
  omega

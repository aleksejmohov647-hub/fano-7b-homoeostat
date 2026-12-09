/-
  PregeometricRelationalTime.lean
  Formal Verification in Pure Lean 4 Core (Zero Dependencies, Zero Sorry, Zero Axioms)

  A self-contained formalization of pregeometric relational time:
  - Act I: Calculus of Relational Ratios and Chronological Defect
  - Act II: Gnomons, Second Differences, and Euclidean Anthyphairesis
  - Act III: Mediant Subdivision, Unimodular Time Quanta, and Inversion Duality
  - Act IV: SL(2, Z) Lorentz-like Invariance of Relational Defect
  - Act V: Infinite Anthyphairesis for Golden Ratio (phi) and sqrt(2) (Infinite Descent)
  - Act VI: Relational Entropy, Unimodularity of Evolution Histories, and the Second Law
-/

namespace PregeometricRelationalTime

/-! ## Act I: Calculus of Relational Ratios and Chronological Defect -/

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

theorem diff_eq_zero_iff_equiv (r₁ r₂ : RelRatio) :
    (r₁ ⊖ᵣ r₂) = 0 ↔ r₁ ≈ᵣ r₂ :=
  Iff.rfl

theorem diff_antisymm (r₁ r₂ : RelRatio) :
    (r₁ ⊖ᵣ r₂) = -(r₂ ⊖ᵣ r₁) := by
  dsimp [RelRatio.diff]
  omega

theorem diff_self (r : RelRatio) :
    (r ⊖ᵣ r) = 0 := by
  dsimp [RelRatio.diff]
  omega

theorem triple_curvature_identity (r₁ r₂ r₃ : RelRatio) :
    (r₁ ⊖ᵣ r₂) * r₃.den + (r₂ ⊖ᵣ r₃) * r₁.den = (r₁ ⊖ᵣ r₃) * r₂.den := by
  dsimp [RelRatio.diff]
  rw [Int.sub_mul, Int.sub_mul, Int.sub_mul]
  have h1 : r₁.num * r₂.den * r₃.den = r₁.num * r₃.den * r₂.den := by
    rw [Int.mul_assoc, Int.mul_comm r₂.den r₃.den, ← Int.mul_assoc]
  have h2 : r₂.num * r₃.den * r₁.den = r₂.num * r₁.den * r₃.den := by
    rw [Int.mul_assoc, Int.mul_comm r₃.den r₁.den, ← Int.mul_assoc]
  have h3 : r₃.num * r₁.den * r₂.den = r₃.num * r₂.den * r₁.den := by
    rw [Int.mul_assoc, Int.mul_comm r₁.den r₂.den, ← Int.mul_assoc]
  omega

/-! ## Act II: Gnomons, Second Differences, and Euclidean Anthyphairesis -/

def gnomon (k : Nat) : Int :=
  2 * (k : Int) + 1

def squareArea (k : Nat) : Int :=
  (k : Int) * (k : Int)

theorem nicomachus_gnomon_metric (k : Nat) :
    squareArea (k + 1) - squareArea k = gnomon k := by
  dsimp [squareArea, gnomon]
  have h_cast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := rfl
  rw [h_cast, Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
  omega

theorem gnomon_second_difference (k : Nat) :
    gnomon (k + 1) - gnomon k = 2 := by
  dsimp [gnomon]
  have h_cast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := rfl
  rw [h_cast]
  omega

structure AnthyphairesisState where
  a : Int
  b : Int
  hb_pos : b > 0
  ha_gt_b : a > b

def AnthyphairesisState.toRatio (s : AnthyphairesisState) : RelRatio where
  num := s.a
  den := s.b
  den_ne_zero := by
    have := s.hb_pos
    omega

def AnthyphairesisState.step (s : AnthyphairesisState) : RelRatio where
  num := s.a - s.b
  den := s.b
  den_ne_zero := by
    have := s.hb_pos
    omega

def unitRatio : RelRatio where
  num := 1
  den := 1
  den_ne_zero := by decide

theorem anthyphairesis_step_id_defect (s : AnthyphairesisState) :
    (s.step ⊖ᵣ unitRatio) = (s.toRatio ⊖ᵣ unitRatio) - s.b := by
  dsimp [AnthyphairesisState.step, AnthyphairesisState.toRatio, unitRatio, RelRatio.diff]
  rw [Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_one]

/-! ## Act III: Mediant Subdivision, Unimodular Time Quanta, and Inversion Duality -/

def mediant (r₁ r₂ : RelRatio) (h_den : r₁.den + r₂.den ≠ 0) : RelRatio where
  num := r₁.num + r₂.num
  den := r₁.den + r₂.den
  den_ne_zero := h_den

theorem mediant_left_arm_defect (r₁ r₂ : RelRatio) (h_den : r₁.den + r₂.den ≠ 0) :
    (r₁ ⊖ᵣ mediant r₁ r₂ h_den) = (r₁ ⊖ᵣ r₂) := by
  dsimp [mediant, RelRatio.diff]
  rw [Int.mul_add, Int.add_mul]
  omega

theorem mediant_right_arm_defect (r₁ r₂ : RelRatio) (h_den : r₁.den + r₂.den ≠ 0) :
    (mediant r₁ r₂ h_den ⊖ᵣ r₂) = (r₁ ⊖ᵣ r₂) := by
  dsimp [mediant, RelRatio.diff]
  rw [Int.add_mul, Int.mul_add]
  omega

theorem mediant_doubles_defect (r₁ r₂ : RelRatio) (h_den : r₁.den + r₂.den ≠ 0) :
    (r₁ ⊖ᵣ mediant r₁ r₂ h_den) + (mediant r₁ r₂ h_den ⊖ᵣ r₂) = 2 * (r₁ ⊖ᵣ r₂) := by
  rw [mediant_left_arm_defect, mediant_right_arm_defect]
  omega

theorem mediant_preserves_unimodular_quantum (r₁ r₂ : RelRatio)
    (h_den : r₁.den + r₂.den ≠ 0) (h_unit : (r₁ ⊖ᵣ r₂) = 1) :
    (r₁ ⊖ᵣ mediant r₁ r₂ h_den) = 1 ∧ (mediant r₁ r₂ h_den ⊖ᵣ r₂) = 1 := by
  rw [mediant_left_arm_defect, mediant_right_arm_defect]
  exact ⟨h_unit, h_unit⟩

def RelRatio.inv (r : RelRatio) (h_num : r.num ≠ 0) : RelRatio where
  num := r.den
  den := r.num
  den_ne_zero := h_num

theorem inversion_duality (r₁ r₂ : RelRatio) (h₁ : r₁.num ≠ 0) (h₂ : r₂.num ≠ 0) :
    (r₁.inv h₁ ⊖ᵣ r₂.inv h₂) = (r₁ ⊖ᵣ r₂) := by
  dsimp [RelRatio.inv, RelRatio.diff]
  rw [Int.mul_comm r₁.den r₂.num, Int.mul_comm r₂.den r₁.num]

/-! ## Act IV: SL(2, Z) Lorentz-like Invariance of Relational Defect -/

structure Mat2Z where
  a : Int
  b : Int
  c : Int
  d : Int

def Mat2Z.det (M : Mat2Z) : Int :=
  M.a * M.d - M.b * M.c

def Mat2Z.act (M : Mat2Z) (r : RelRatio) (h_den : M.c * r.num + M.d * r.den ≠ 0) : RelRatio where
  num := M.a * r.num + M.b * r.den
  den := M.c * r.num + M.d * r.den
  den_ne_zero := h_den

def matL : Mat2Z := { a := 1, b := 1, c := 0, d := 1 }
def matR : Mat2Z := { a := 1, b := 0, c := 1, d := 1 }

theorem matL_unimodular : matL.det = 1 := by
  dsimp [matL, Mat2Z.det]
  decide

theorem matR_unimodular : matR.det = 1 := by
  dsimp [matR, Mat2Z.det]
  decide

theorem sl2z_preserves_diff (M : Mat2Z) (h_det : M.det = 1) (r₁ r₂ : RelRatio)
    (h₁ : M.c * r₁.num + M.d * r₁.den ≠ 0)
    (h₂ : M.c * r₂.num + M.d * r₂.den ≠ 0) :
    (M.act r₁ h₁ ⊖ᵣ M.act r₂ h₂) = (r₁ ⊖ᵣ r₂) := by
  dsimp [Mat2Z.act, RelRatio.diff, Mat2Z.det] at *
  have e1 : (M.a * r₁.num + M.b * r₁.den) * (M.c * r₂.num + M.d * r₂.den) =
      M.a * r₁.num * (M.c * r₂.num) + M.a * r₁.num * (M.d * r₂.den) +
      M.b * r₁.den * (M.c * r₂.num) + M.b * r₁.den * (M.d * r₂.den) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, ← Int.add_assoc]
  have e2 : (M.a * r₂.num + M.b * r₂.den) * (M.c * r₁.num + M.d * r₁.den) =
      M.a * r₂.num * (M.c * r₁.num) + M.a * r₂.num * (M.d * r₁.den) +
      M.b * r₂.den * (M.c * r₁.num) + M.b * r₂.den * (M.d * r₁.den) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, ← Int.add_assoc]
  rw [e1, e2]
  have c_ac : M.a * r₁.num * (M.c * r₂.num) = M.a * r₂.num * (M.c * r₁.num) := by
    rw [Int.mul_assoc M.a r₁.num (M.c * r₂.num),
        ← Int.mul_assoc r₁.num M.c r₂.num, Int.mul_comm r₁.num M.c,
        Int.mul_assoc M.c r₁.num r₂.num, Int.mul_comm r₁.num r₂.num,
        ← Int.mul_assoc M.c r₂.num r₁.num, Int.mul_comm r₂.num M.c,
        Int.mul_assoc r₂.num M.c r₁.num, ← Int.mul_assoc M.a r₂.num (M.c * r₁.num)]
  have c_bd : M.b * r₁.den * (M.d * r₂.den) = M.b * r₂.den * (M.d * r₁.den) := by
    rw [Int.mul_assoc M.b r₁.den (M.d * r₂.den),
        ← Int.mul_assoc r₁.den M.d r₂.den, Int.mul_comm r₁.den M.d,
        Int.mul_assoc M.d r₁.den r₂.den, Int.mul_comm r₁.den r₂.den,
        ← Int.mul_assoc M.d r₂.den r₁.den, Int.mul_comm r₂.den M.d,
        Int.mul_assoc r₂.den M.d r₁.den, ← Int.mul_assoc M.b r₂.den (M.d * r₁.den)]
  have t_ad1 : M.a * r₁.num * (M.d * r₂.den) = (M.a * M.d) * (r₁.num * r₂.den) := by
    rw [Int.mul_assoc M.a r₁.num (M.d * r₂.den),
        ← Int.mul_assoc r₁.num M.d r₂.den, Int.mul_comm r₁.num M.d,
        Int.mul_assoc M.d r₁.num r₂.den, ← Int.mul_assoc M.a M.d (r₁.num * r₂.den)]
  have t_bc1 : M.b * r₁.den * (M.c * r₂.num) = (M.b * M.c) * (r₂.num * r₁.den) := by
    rw [Int.mul_assoc M.b r₁.den (M.c * r₂.num),
        ← Int.mul_assoc r₁.den M.c r₂.num, Int.mul_comm r₁.den M.c,
        Int.mul_assoc M.c r₁.den r₂.num, Int.mul_comm r₁.den r₂.num,
        ← Int.mul_assoc M.b M.c (r₂.num * r₁.den)]
  have t_ad2 : M.a * r₂.num * (M.d * r₁.den) = (M.a * M.d) * (r₂.num * r₁.den) := by
    rw [Int.mul_assoc M.a r₂.num (M.d * r₁.den),
        ← Int.mul_assoc r₂.num M.d r₁.den, Int.mul_comm r₂.num M.d,
        Int.mul_assoc M.d r₂.num r₁.den, ← Int.mul_assoc M.a M.d (r₂.num * r₁.den)]
  have t_bc2 : M.b * r₂.den * (M.c * r₁.num) = (M.b * M.c) * (r₁.num * r₂.den) := by
    rw [Int.mul_assoc M.b r₂.den (M.c * r₁.num),
        ← Int.mul_assoc r₂.den M.c r₁.num, Int.mul_comm r₂.den M.c,
        Int.mul_assoc M.c r₂.den r₁.num, Int.mul_comm r₂.den r₁.num,
        ← Int.mul_assoc M.b M.c (r₁.num * r₂.den)]
  rw [c_ac, c_bd, t_ad1, t_bc1, t_ad2, t_bc2]
  have f1 : (M.a * M.d) * (r₁.num * r₂.den) - (M.b * M.c) * (r₁.num * r₂.den) =
      (M.a * M.d - M.b * M.c) * (r₁.num * r₂.den) := by
    rw [Int.sub_mul]
  have f2 : (M.a * M.d) * (r₂.num * r₁.den) - (M.b * M.c) * (r₂.num * r₁.den) =
      (M.a * M.d - M.b * M.c) * (r₂.num * r₁.den) := by
    rw [Int.sub_mul]
  have comb :
      (M.a * M.d * (r₁.num * r₂.den) + M.b * M.c * (r₂.num * r₁.den)) -
      (M.a * M.d * (r₂.num * r₁.den) + M.b * M.c * (r₁.num * r₂.den)) =
      (M.a * M.d - M.b * M.c) * (r₁.num * r₂.den) -
      (M.a * M.d - M.b * M.c) * (r₂.num * r₁.den) := by
    rw [← f1, ← f2]
    omega
  have step_cancel :
      (M.a * r₂.num * (M.c * r₁.num) + M.a * M.d * (r₁.num * r₂.den) +
       M.b * M.c * (r₂.num * r₁.den) + M.b * r₂.den * (M.d * r₁.den)) -
      (M.a * r₂.num * (M.c * r₁.num) + M.a * M.d * (r₂.num * r₁.den) +
       M.b * M.c * (r₁.num * r₂.den) + M.b * r₂.den * (M.d * r₁.den)) =
      (M.a * M.d * (r₁.num * r₂.den) + M.b * M.c * (r₂.num * r₁.den)) -
      (M.a * M.d * (r₂.num * r₁.den) + M.b * M.c * (r₁.num * r₂.den)) := by
    omega
  rw [step_cancel, comb, h_det, Int.one_mul, Int.one_mul]

/-! ## Act V: Infinite Anthyphairesis for Golden Ratio (phi) and sqrt(2) -/

theorem phi_anthyphairesis_self_similar (a b : Int) (h : a * a - a * b - b * b = 0) :
    (a + b) * (a + b) - (a + b) * a - a * a = 0 := by
  have c1 : (a + b) * (a + b) = a * a + a * b + b * a + b * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, ← Int.add_assoc]
  have c2 : (a + b) * a = a * a + b * a := by
    rw [Int.add_mul]
  rw [c1, c2]
  omega

theorem sqrt2_anthyphairesis_self_similar (a b : Int) (h : a * a - 2 * (b * b) = 0) :
    (a + 2 * b) * (a + 2 * b) - 2 * ((a + b) * (a + b)) = 0 := by
  have h22 : (2 : Int) * 2 = 4 := rfl
  have h2p2 : (2 : Int) + 2 = 4 := rfl
  have c1 : 2 * b * (2 * b) = 4 * (b * b) := by
    rw [Int.mul_assoc 2 b (2 * b), ← Int.mul_assoc b 2 b, Int.mul_comm b 2,
        Int.mul_assoc 2 b b, ← Int.mul_assoc 2 2 (b * b), h22]
  have c2 : (a + 2 * b) * (a + 2 * b) = a * a + 4 * (a * b) + 4 * (b * b) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, ← Int.add_assoc, c1]
    have t1 : a * (2 * b) = 2 * (a * b) := by
      rw [← Int.mul_assoc a 2 b, Int.mul_comm a 2, Int.mul_assoc 2 a b]
    have t2 : 2 * b * a = 2 * (a * b) := by
      rw [Int.mul_assoc 2 b a, Int.mul_comm b a]
    rw [t1, t2]
    have t3 : a * a + 2 * (a * b) + 2 * (a * b) = a * a + 4 * (a * b) := by
      rw [Int.add_assoc (a * a), ← Int.add_mul 2 2 (a * b), h2p2]
    rw [t3]
  have c3 : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, ← Int.add_assoc]
    have t1 : b * a = a * b := Int.mul_comm b a
    rw [t1]
    have t2 : a * a + a * b + a * b = a * a + 2 * (a * b) := by
      have one_ab : a * b = 1 * (a * b) := (Int.one_mul (a * b)).symm
      have h1p1 : (1 : Int) + 1 = 2 := rfl
      rw [Int.add_assoc (a * a)]
      conv_lhs => rhs; rw [one_ab]
      rw [← Int.add_mul 1 1 (a * b), h1p1]
    rw [t2]
  have c4 : 2 * ((a + b) * (a + b)) = 2 * (a * a) + 4 * (a * b) + 2 * (b * b) := by
    rw [c3, Int.mul_add, Int.mul_add, ← Int.mul_assoc 2 2 (a * b), h22]
  rw [c2, c4]
  omega

theorem sqrt2_descent_step_int (a b : Int) (hb : b > 0) (ha : a > 0)
    (h_sq : a * a = 2 * (b * b)) :
    b < a ∧ a < 2 * b ∧ (2 * b - a) * (2 * b - a) = 2 * ((a - b) * (a - b)) := by
  have hb_lt_a : b < a := by
    by_cases hle : a ≤ b
    · have haa : a * a ≤ b * b := Int.mul_le_mul hle hle (by omega) (by omega)
      have hbb_pos : b * b > 0 := Int.mul_pos hb hb
      omega
    · omega
  have ha_lt_2b : a < 2 * b := by
    by_cases hge : 2 * b ≤ a
    · have h2b_nonneg : 0 ≤ 2 * b := by omega
      have h_mul : (2 * b) * (2 * b) ≤ a * a := Int.mul_le_mul hge hge h2b_nonneg (by omega)
      have h22 : (2 : Int) * 2 = 4 := rfl
      have c_4bb : (2 * b) * (2 * b) = 4 * (b * b) := by
        rw [Int.mul_assoc 2 b (2 * b), ← Int.mul_assoc b 2 b, Int.mul_comm b 2,
            Int.mul_assoc 2 b b, ← Int.mul_assoc 2 2 (b * b), h22]
      have hbb_pos : b * b > 0 := Int.mul_pos hb hb
      omega
    · omega
  have h22 : (2 : Int) * 2 = 4 := rfl
  have h2p2 : (2 : Int) + 2 = 4 := rfl
  have c1 : (2 * b - a) * (2 * b - a) = 4 * (b * b) - 4 * (b * a) + a * a := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have t1 : 2 * b * (2 * b) = 4 * (b * b) := by
      rw [Int.mul_assoc 2 b (2 * b), ← Int.mul_assoc b 2 b, Int.mul_comm b 2,
          Int.mul_assoc 2 b b, ← Int.mul_assoc 2 2 (b * b), h22]
    have t2 : 2 * b * a = 2 * (b * a) := Int.mul_assoc 2 b a
    have t3 : a * (2 * b) = 2 * (b * a) := by
      rw [← Int.mul_assoc a 2 b, Int.mul_comm a 2, Int.mul_assoc 2 a b, Int.mul_comm a b]
    rw [t1, t2, t3]
    have t4 : 2 * (b * a) + 2 * (b * a) = 4 * (b * a) := by
      rw [← Int.add_mul 2 2 (b * a), h2p2]
    omega
  have c2 : 2 * ((a - b) * (a - b)) = 2 * (a * a) - 4 * (b * a) + 2 * (b * b) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have t1 : a * b = b * a := Int.mul_comm a b
    rw [t1]
    have t2 : b * a + b * a = 2 * (b * a) := by
      have one_ba : b * a = 1 * (b * a) := (Int.one_mul (b * a)).symm
      have h1p1 : (1 : Int) + 1 = 2 := rfl
      conv_lhs => rhs; rw [one_ba]
      rw [← Int.add_mul 1 1 (b * a), h1p1]
    rw [Int.mul_sub, Int.mul_add]
    have t3 : 2 * (b * a + b * a) = 4 * (b * a) := by
      rw [t2, ← Int.mul_assoc 2 2 (b * a), h22]
    omega
  rw [c1, c2]
  omega

theorem no_commensurable_sqrt2 :
    ∀ (b a : Nat), b > 0 → a * a ≠ 2 * (b * b) := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a hb h_eq
    have ha_pos : a > 0 := by
      by_cases ha0 : a = 0
      · subst ha0
        simp at h_eq
        omega
      · omega
    have h_int : (a : Int) * (a : Int) = 2 * ((b : Int) * (b : Int)) := by
      have hc : ((a * a : Nat) : Int) = ((2 * (b * b) : Nat) : Int) := congrArg Int.ofNat h_eq
      change (a : Int) * (a : Int) = (2 : Int) * ((b : Int) * (b : Int)) at hc
      exact hc
    have hb_int : (b : Int) > 0 := by omega
    have ha_int : (a : Int) > 0 := by omega
    obtain ⟨hb_lt_a, ha_lt_2b, h_desc⟩ := sqrt2_descent_step_int (a : Int) (b : Int) hb_int ha_int h_int
    let b' : Nat := a - b
    let a' : Nat := 2 * b - a
    have hb'_lt : b' < b := by
      dsimp [b']
      omega
    have hb'_pos : b' > 0 := by
      dsimp [b']
      omega
    have ha'_cast : 2 * (b : Int) - (a : Int) = (a' : Int) := by
      have hsub : a' + a = 2 * b := Nat.sub_add_cancel (by omega)
      have hc : ((a' + a : Nat) : Int) = ((2 * b : Nat) : Int) := congrArg Int.ofNat hsub
      change (a' : Int) + (a : Int) = (2 : Int) * (b : Int) at hc
      omega
    have hb'_cast : (a : Int) - (b : Int) = (b' : Int) := by
      have hsub : b' + b = a := Nat.sub_add_cancel (by omega)
      have hc : ((b' + b : Nat) : Int) = ((a : Nat) : Int) := congrArg Int.ofNat hsub
      change (b' : Int) + (b : Int) = (a : Int) at hc
      omega
    rw [ha'_cast, hb'_cast] at h_desc
    have h_nat_desc : a' * a' = 2 * (b' * b') := by
      have hc : ((a' * a' : Nat) : Int) = ((2 * (b' * b') : Nat) : Int) := h_desc
      exact Int.ofNat.inj hc
    exact ih b' hb'_lt a' hb'_pos h_nat_desc

/-! ## Act VI: Relational Entropy, Unimodularity, and the Second Law -/

def Mat2Z.id : Mat2Z := { a := 1, b := 0, c := 0, d := 1 }

def Mat2Z.mul (M N : Mat2Z) : Mat2Z where
  a := M.a * N.a + M.b * N.c
  b := M.a * N.b + M.b * N.d
  c := M.c * N.a + M.d * N.c
  d := M.c * N.b + M.d * N.d

def Mat2Z.mass (M : Mat2Z) : Int :=
  M.a + M.b + M.c + M.d

theorem Mat2Z.det_mul (M N : Mat2Z) :
    (M.mul N).det = M.det * N.det := by
  dsimp [Mat2Z.mul, Mat2Z.det]
  have e1 : (M.a * N.a + M.b * N.c) * (M.c * N.b + M.d * N.d) =
      M.a * N.a * (M.c * N.b) + M.a * N.a * (M.d * N.d) +
      M.b * N.c * (M.c * N.b) + M.b * N.c * (M.d * N.d) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, ← Int.add_assoc]
  have e2 : (M.a * N.b + M.b * N.d) * (M.c * N.a + M.d * N.c) =
      M.a * N.b * (M.c * N.a) + M.a * N.b * (M.d * N.c) +
      M.b * N.d * (M.c * N.a) + M.b * N.d * (M.d * N.c) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, ← Int.add_assoc]
  have e3 : (M.a * M.d - M.b * M.c) * (N.a * N.d - N.b * N.c) =
      M.a * M.d * (N.a * N.d) - M.a * M.d * (N.b * N.c) -
      M.b * M.c * (N.a * N.d) + M.b * M.c * (N.b * N.c) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  rw [e1, e2, e3]
  have c1 : M.a * N.a * (M.c * N.b) = M.a * N.b * (M.c * N.a) := by
    rw [Int.mul_assoc M.a N.a (M.c * N.b),
        ← Int.mul_assoc N.a M.c N.b, Int.mul_comm N.a M.c,
        Int.mul_assoc M.c N.a N.b, Int.mul_comm N.a N.b,
        ← Int.mul_assoc M.c N.b N.a, Int.mul_comm N.b M.c,
        Int.mul_assoc N.b M.c N.a, ← Int.mul_assoc M.a N.b (M.c * N.a)]
  have c2 : M.b * N.c * (M.d * N.d) = M.b * N.d * (M.d * N.c) := by
    rw [Int.mul_assoc M.b N.c (M.d * N.d),
        ← Int.mul_assoc N.c M.d N.d, Int.mul_comm N.c M.d,
        Int.mul_assoc M.d N.c N.d, Int.mul_comm N.c N.d,
        ← Int.mul_assoc M.d N.d N.c, Int.mul_comm N.d M.d,
        Int.mul_assoc N.d M.d N.c, ← Int.mul_assoc M.b N.d (M.d * N.c)]
  have d1 : M.a * N.a * (M.d * N.d) = M.a * M.d * (N.a * N.d) := by
    rw [Int.mul_assoc M.a N.a (M.d * N.d),
        ← Int.mul_assoc N.a M.d N.d, Int.mul_comm N.a M.d,
        Int.mul_assoc M.d N.a N.d, ← Int.mul_assoc M.a M.d (N.a * N.d)]
  have d2 : M.a * N.b * (M.d * N.c) = M.a * M.d * (N.b * N.c) := by
    rw [Int.mul_assoc M.a N.b (M.d * N.c),
        ← Int.mul_assoc N.b M.d N.c, Int.mul_comm N.b M.d,
        Int.mul_assoc M.d N.b N.c, ← Int.mul_assoc M.a M.d (N.b * N.c)]
  have d3 : M.b * N.d * (M.c * N.a) = M.b * M.c * (N.a * N.d) := by
    rw [Int.mul_assoc M.b N.d (M.c * N.a),
        ← Int.mul_assoc N.d M.c N.a, Int.mul_comm N.d M.c,
        Int.mul_assoc M.c N.d N.a, Int.mul_comm N.d N.a,
        ← Int.mul_assoc M.b M.c (N.a * N.d)]
  have d4 : M.b * N.c * (M.c * N.b) = M.b * M.c * (N.b * N.c) := by
    rw [Int.mul_assoc M.b N.c (M.c * N.b),
        ← Int.mul_assoc N.c M.c N.b, Int.mul_comm N.c M.c,
        Int.mul_assoc M.c N.c N.b, Int.mul_comm N.c N.b,
        ← Int.mul_assoc M.b M.c (N.b * N.c)]
  rw [c1, c2, d1, d2, d3, d4]
  omega

inductive ChronologyStep where
  | L : ChronologyStep
  | R : ChronologyStep

def stepToMatrix : ChronologyStep → Mat2Z
  | ChronologyStep.L => matL
  | ChronologyStep.R => matR

def pathToMatrix : List ChronologyStep → Mat2Z
  | [] => Mat2Z.id
  | s :: rest => (pathToMatrix rest).mul (stepToMatrix s)

def relationalEntropy (p : List ChronologyStep) : Nat :=
  p.length

theorem pathToMatrix_unimodular (p : List ChronologyStep) :
    (pathToMatrix p).det = 1 := by
  induction p with
  | nil =>
    dsimp [pathToMatrix, Mat2Z.id, Mat2Z.det]
    decide
  | cons s rest ih =>
    dsimp [pathToMatrix]
    rw [Mat2Z.det_mul, ih, Int.one_mul]
    cases s with
    | L => exact matL_unimodular
    | R => exact matR_unimodular

theorem pathToMatrix_nonneg (p : List ChronologyStep) :
    0 ≤ (pathToMatrix p).a ∧ 0 ≤ (pathToMatrix p).b ∧
    0 ≤ (pathToMatrix p).c ∧ 0 ≤ (pathToMatrix p).d := by
  induction p with
  | nil =>
    dsimp [pathToMatrix, Mat2Z.id]
    omega
  | cons s rest ih =>
    obtain ⟨ha, hb, hc, hd⟩ := ih
    cases s with
    | L =>
      dsimp [pathToMatrix, stepToMatrix, matL, Mat2Z.mul]
      rw [Int.mul_one, Int.mul_zero, Int.mul_one, Int.mul_one,
          Int.mul_one, Int.mul_zero, Int.mul_one, Int.mul_one]
      omega
    | R =>
      dsimp [pathToMatrix, stepToMatrix, matR, Mat2Z.mul]
      rw [Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_zero,
          Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_zero]
      omega

theorem pathToMatrix_mass_ge_two (p : List ChronologyStep) :
    (pathToMatrix p).mass ≥ 2 := by
  induction p with
  | nil =>
    dsimp [pathToMatrix, Mat2Z.id, Mat2Z.mass]
    omega
  | cons s rest ih =>
    obtain ⟨ha, hb, hc, hd⟩ := pathToMatrix_nonneg rest
    dsimp [Mat2Z.mass] at ih
    cases s with
    | L =>
      dsimp [pathToMatrix, stepToMatrix, matL, Mat2Z.mul, Mat2Z.mass]
      rw [Int.mul_one, Int.mul_zero, Int.mul_one, Int.mul_one,
          Int.mul_one, Int.mul_zero, Int.mul_one, Int.mul_one]
      omega
    | R =>
      dsimp [pathToMatrix, stepToMatrix, matR, Mat2Z.mul, Mat2Z.mass]
      rw [Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_zero,
          Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_zero]
      omega

theorem relational_second_law_left (p : List ChronologyStep) :
    relationalEntropy (ChronologyStep.L :: p) > relationalEntropy p ∧
    (pathToMatrix (ChronologyStep.L :: p)).mass > (pathToMatrix p).mass := by
  constructor
  · dsimp [relationalEntropy]
    omega
  · obtain ⟨ha, hb, hc, hd⟩ := pathToMatrix_nonneg p
    have h_det := pathToMatrix_unimodular p
    dsimp [Mat2Z.det] at h_det
    have h_bd_pos : (pathToMatrix p).b + (pathToMatrix p).d > 0 := by
      by_cases hbd0 : (pathToMatrix p).b + (pathToMatrix p).d ≤ 0
      · have hb0 : (pathToMatrix p).b = 0 := by omega
        have hd0 : (pathToMatrix p).d = 0 := by omega
        rw [hb0, hd0] at h_det
        simp only [Int.mul_zero, Int.zero_mul, Int.sub_zero] at h_det
        omega
      · omega
    dsimp [pathToMatrix, stepToMatrix, matL, Mat2Z.mul, Mat2Z.mass]
    rw [Int.mul_one, Int.mul_zero, Int.mul_one, Int.mul_one,
        Int.mul_one, Int.mul_zero, Int.mul_one, Int.mul_one]
    omega

theorem relational_second_law_right (p : List ChronologyStep) :
    relationalEntropy (ChronologyStep.R :: p) > relationalEntropy p ∧
    (pathToMatrix (ChronologyStep.R :: p)).mass > (pathToMatrix p).mass := by
  constructor
  · dsimp [relationalEntropy]
    omega
  · obtain ⟨ha, hb, hc, hd⟩ := pathToMatrix_nonneg p
    have h_det := pathToMatrix_unimodular p
    dsimp [Mat2Z.det] at h_det
    have h_ac_pos : (pathToMatrix p).a + (pathToMatrix p).c > 0 := by
      by_cases hac0 : (pathToMatrix p).a + (pathToMatrix p).c ≤ 0
      · have ha0 : (pathToMatrix p).a = 0 := by omega
        have hc0 : (pathToMatrix p).c = 0 := by omega
        rw [ha0, hc0] at h_det
        simp only [Int.zero_mul, Int.mul_zero, Int.sub_zero] at h_det
        omega
      · omega
    dsimp [pathToMatrix, stepToMatrix, matR, Mat2Z.mul, Mat2Z.mass]
    rw [Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_zero,
        Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_zero]
    omega

end PregeometricRelationalTime

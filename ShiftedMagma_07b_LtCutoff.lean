/-
  ShiftedMagma_07b_LtCutoff.lean
  Автономный модуль 07b: отсечение ветви `a ∘_ε b < c` при ассоциативности.
  Без импортов, без Mathlib, без `sorry`.
-/

namespace ShiftedMagma07b

def op (eps a b : Nat) : Nat :=
  if a ≥ b then a * b + eps * (a - b) else a * b + eps * (b - a)

private theorem nat_cast_add (m n : Nat) :
    ((m + n : Nat) : Int) = (m : Int) + (n : Int) := by omega

private theorem nat_cast_mul (m n : Nat) :
    ((m * n : Nat) : Int) = (m : Int) * (n : Int) := by
  induction n with
  | zero => rw [Nat.mul_zero]; rfl
  | succ n ih =>
    rw [Nat.mul_succ, nat_cast_add, ih]
    have hsucc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hsucc, Int.mul_add, Int.mul_one]

private theorem op_of_le {eps a b : Nat} (h : a ≤ b) :
    op eps a b = a * b + eps * (b - a) := by
  unfold op
  by_cases hge : a ≥ b
  · have heq : a = b := by omega
    subst heq; simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  · simp only [hge, ↓reduceIte]

private theorem lhs_expand_lt (eps a b c : Nat) (hab : a ≤ b) (hle : op eps a b ≤ c) :
    ((op eps (op eps a b) c : Nat) : Int) =
      (a : Int) * (b : Int) * (c : Int) +
      (eps : Int) * ((b : Int) - (a : Int)) * (c : Int) +
      (eps : Int) * ((c : Int) - ((a : Int) * (b : Int) + (eps : Int) * ((b : Int) - (a : Int)))) := by
  rw [op_of_le hle, op_of_le hab]
  have hsub1 : ((b - a : Nat) : Int) = (b : Int) - (a : Int) := Int.ofNat_sub hab
  have hsub2 : ((c - (a * b + eps * (b - a)) : Nat) : Int) =
      (c : Int) - ((a * b + eps * (b - a) : Nat) : Int) :=
    Int.ofNat_sub (by rw [← op_of_le hab]; exact hle)
  rw [nat_cast_add, nat_cast_mul, nat_cast_mul, hsub2, nat_cast_add, nat_cast_mul, nat_cast_mul, hsub1, Int.add_mul]

private theorem rhs_expand (eps a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    ((op eps a (op eps b c) : Nat) : Int) =
      (a : Int) * ((b : Int) * (c : Int) + (eps : Int) * ((c : Int) - (b : Int))) +
      (eps : Int) * ((b : Int) * (c : Int) + (eps : Int) * ((c : Int) - (b : Int)) - (a : Int)) := by
  have hbc_val : op eps b c = b * c + eps * (c - b) := op_of_le hbc
  have ha_le : a ≤ op eps b c := by
    rw [hbc_val]
    cases b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0
      exact Nat.zero_le _
    | succ b' =>
      have h1 : b' + 1 ≤ (b' + 1) * c := Nat.le_mul_of_pos_right (b' + 1) (by omega)
      have h2 : a ≤ (b' + 1) * c := Nat.le_trans hab h1
      omega
  rw [op_of_le ha_le, hbc_val]
  have hsub1 : ((c - b : Nat) : Int) = (c : Int) - (b : Int) := Int.ofNat_sub hbc
  have hsub2 : ((b * c + eps * (c - b) - a : Nat) : Int) =
      ((b * c + eps * (c - b) : Nat) : Int) - (a : Int) :=
    Int.ofNat_sub (by rw [← hbc_val]; exact ha_le)
  rw [nat_cast_add, nat_cast_mul, nat_cast_mul, hsub2, nat_cast_add, nat_cast_mul, nat_cast_mul, hsub1]

private theorem lt_branch_identity (eps a b c : Int) :
    (a * b * c + eps * (b - a) * c + eps * (c - (a * b + eps * (b - a)))) -
    (a * (b * c + eps * (c - b)) + eps * (b * c + eps * (c - b) - a)) =
    (eps - 1) * (c - b) + (a * b + eps * (b - a) - b) * (c - a) + eps * (b - a) * (c - 1) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul, Int.mul_assoc]
  have h1 : eps * (b * c) = b * (eps * c) := Int.mul_left_comm eps b c
  have h2 : eps * (a * c) = a * (eps * c) := Int.mul_left_comm eps a c
  have h3 : eps * (a * b) = a * (eps * b) := Int.mul_left_comm eps a b
  have h4 : b * a = a * b := Int.mul_comm b a
  rw [h1, h2, h3, h4]; omega

/-- Отсечение ветви `a ∘_ε b < c`: на любом ассоциативном острове выполняется `c ≤ a ∘_ε b`. -/
theorem le_op_of_assoc {eps a b c : Nat} (heps : 1 ≤ eps) (ha : 1 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c)
    (hass : op eps (op eps a b) c = op eps a (op eps b c)) :
    c ≤ op eps a b := by
  by_contra hlt
  have hlt' : op eps a b < c := by omega
  have hle1 : op eps a b ≤ c := by omega
  have hab_val : op eps a b = a * b + eps * (b - a) := op_of_le hab
  have h_eq_int : ((op eps (op eps a b) c : Nat) : Int) = ((op eps a (op eps b c) : Nat) : Int) :=
    congrArg Int.ofNat hass
  rw [lhs_expand_lt eps a b c hab hle1, rhs_expand eps a b c hab hbc] at h_eq_int
  have h_id := lt_branch_identity eps a b c
  have h_rearr :
      ((eps : Int) - 1) * ((c : Int) - (b : Int)) +
      ((a : Int) * (b : Int) + (eps : Int) * ((b : Int) - (a : Int)) - (b : Int)) * ((c : Int) - (a : Int)) +
      (eps : Int) * ((b : Int) - (a : Int)) * ((c : Int) - 1) = 0 := by omega
  have ht1 : 0 ≤ ((eps : Int) - 1) * ((c : Int) - (b : Int)) := Int.mul_nonneg (by omega) (by omega)
  have hab_ge_b : b ≤ a * b := Nat.le_mul_of_pos_left b ha
  have ht2 : 0 ≤ ((a : Int) * (b : Int) + (eps : Int) * ((b : Int) - (a : Int)) - (b : Int)) * ((c : Int) - (a : Int)) := by
    have : ((b : Nat) : Int) ≤ ((a * b : Nat) : Int) := Int.ofNat_le.mpr hab_ge_b
    rw [nat_cast_mul] at this
    have : (0 : Int) ≤ (eps : Int) * ((b : Int) - (a : Int)) := Int.mul_nonneg (by omega) (by omega)
    exact Int.mul_nonneg (by omega) (by omega)
  have ht3 : 0 ≤ (eps : Int) * ((b : Int) - (a : Int)) * ((c : Int) - 1) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have ht3_zero : (eps : Int) * ((b : Int) - (a : Int)) * ((c : Int) - 1) = 0 := by omega
  by_cases hc1 : c = 1
  · subst hc1; have ha1 : a = 1 := by omega; have hb1 : b = 1 := by omega
    subst ha1 hb1; rw [hab_val] at hlt'; simp only [Nat.mul_one, Nat.sub_self, Nat.mul_zero, Nat.add_zero] at hlt'; omega
  · have hc_ge2 : (0 : Int) < (c : Int) - 1 := by omega
    have h12_zero : (eps : Int) * ((b : Int) - (a : Int)) = 0 := by
      by_cases hne : (eps : Int) * ((b : Int) - (a : Int)) = 0
      · exact hne
      · have hpos12 : (0 : Int) < (eps : Int) * ((b : Int) - (a : Int)) := by
          have := Int.mul_nonneg (show (0 : Int) ≤ eps by omega) (show (0 : Int) ≤ (b : Int) - a by omega); omega
        have := Int.mul_pos hpos12 hc_ge2; omega
    have hab_eq : a = b := by
      by_cases hne : a = b
      · exact hne
      · have := Int.mul_pos (show (0 : Int) < eps by omega) (show (0 : Int) < (b : Int) - a by omega); omega
    subst hab_eq
    have hab_sq : op eps a a = a * a := by rw [hab_val]; simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
    rw [hab_sq] at hlt' hass
    by_cases ha1 : a = 1
    · subst ha1; simp only [Nat.mul_one] at hlt'
      have h1c : op eps 1 c = c + eps * (c - 1) := by rw [op_of_le hbc, Nat.one_mul]
      have h1_rhs : op eps 1 (op eps 1 c) = op eps 1 c + eps * (op eps 1 c - 1) := by
        rw [op_of_le (by rw [h1c]; omega), Nat.one_mul]
      rw [h1c, h1_rhs] at hass
      have hpos_step : 0 < eps * (c + eps * (c - 1) - 1) :=
        Nat.mul_pos (by omega) (by omega)
      omega
    · have ha_ge2 : a ≥ 2 := by omega
      have h_aa_ge : a * a ≥ 2 * a := by
        have hmul : a * 2 ≤ a * a := Nat.mul_le_mul_left a ha_ge2
        rw [Nat.mul_comm a 2] at hmul
        exact hmul
      have h_t2_pos : (0 : Int) < ((a : Int) * (a : Int) + (eps : Int) * ((a : Int) - (a : Int)) - (a : Int)) * ((c : Int) - (a : Int)) := by
        have h1 : (0 : Int) < (a : Int) * (a : Int) + (eps : Int) * ((a : Int) - (a : Int)) - (a : Int) := by
          have : ((2 * a : Nat) : Int) ≤ ((a * a : Nat) : Int) := Int.ofNat_le.mpr h_aa_ge
          rw [nat_cast_mul, nat_cast_mul] at this; omega
        exact Int.mul_pos h1 (by omega)
      omega

/-- Новая теорема: Для `a = 1` и `1 < c` ассоциативность `(1 ∘_ε b) ∘_ε c = 1 ∘_ε (b ∘_ε c)`
    невозможна при `b = 1` ни при каком `ε ≥ 1`. -/
theorem not_assoc_one_one_c (eps c : Nat) (heps : 1 ≤ eps) (hc : 2 ≤ c) :
    op eps (op eps 1 1) c ≠ op eps 1 (op eps 1 c) := by
  intro hass
  have hle := le_op_of_assoc heps (Nat.le_refl 1) (Nat.le_refl 1) (by omega) hass
  rw [op_of_le (Nat.le_refl 1)] at hle
  simp only [Nat.mul_one, Nat.sub_self, Nat.mul_zero, Nat.add_zero] at hle
  omega

end ShiftedMagma07b

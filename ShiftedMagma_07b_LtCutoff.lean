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

private theorem rhs_sub_lhs_identity (eps a b c : Int) :
    (a * (b * c + eps * (c - b)) + eps * (b * c + eps * (c - b) - a)) -
    (a * b * c + eps * (b - a) * c + eps * (c - (a * b + eps * (b - a)))) =
    eps * eps * (c - a) + eps * (a - 1) * (c - 1) + eps * (a * c - 1) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul, Int.mul_assoc]
  have h1 : eps * (b * c) = b * (eps * c) := Int.mul_left_comm eps b c
  have h2 : eps * (a * c) = a * (eps * c) := Int.mul_left_comm eps a c
  have h3 : eps * (a * b) = a * (eps * b) := Int.mul_left_comm eps a b
  rw [h1, h2, h3]
  omega

/-- Отсечение ветви `a ∘_ε b < c`: на любом ассоциативном острове выполняется `c ≤ a ∘_ε b`. -/
theorem le_op_of_assoc {eps a b c : Nat} (heps : 1 ≤ eps) (ha : 1 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c)
    (hass : op eps (op eps a b) c = op eps a (op eps b c)) :
    c ≤ op eps a b := by
  apply Classical.byContradiction
  intro hlt
  have hlt' : op eps a b < c := Nat.lt_of_not_ge hlt
  have hle1 : op eps a b ≤ c := Nat.le_of_lt hlt'
  have h_eq_int : ((op eps (op eps a b) c : Nat) : Int) = ((op eps a (op eps b c) : Nat) : Int) :=
    congrArg Int.ofNat hass
  rw [lhs_expand_lt eps a b c hab hle1, rhs_expand eps a b c hab hbc] at h_eq_int
  have h_id := rhs_sub_lhs_identity eps a b c
  have h_sum_zero :
      (eps : Int) * (eps : Int) * ((c : Int) - (a : Int)) +
      (eps : Int) * ((a : Int) - 1) * ((c : Int) - 1) +
      (eps : Int) * ((a : Int) * (c : Int) - 1) = 0 := by omega
  have ht1 : 0 ≤ (eps : Int) * (eps : Int) * ((c : Int) - (a : Int)) :=
    Int.mul_nonneg (Int.mul_nonneg (show (0 : Int) ≤ eps by omega) (show (0 : Int) ≤ eps by omega))
      (show (0 : Int) ≤ (c : Int) - (a : Int) by omega)
  have ht2 : 0 ≤ (eps : Int) * ((a : Int) - 1) * ((c : Int) - 1) :=
    Int.mul_nonneg (Int.mul_nonneg (show (0 : Int) ≤ eps by omega) (show (0 : Int) ≤ (a : Int) - 1 by omega))
      (show (0 : Int) ≤ (c : Int) - 1 by omega)
  have hc_ge2 : 2 ≤ c := by
    have hab_ge_b : b ≤ a * b := Nat.le_mul_of_pos_left b ha
    have hop_ge : 1 ≤ op eps a b := by
      rw [op_of_le hab]; omega
    omega
  have hac_ge2 : 2 ≤ a * c := by
    have h1 : 1 * 2 ≤ a * 2 := Nat.mul_le_mul_right 2 ha
    have h2 : a * 2 ≤ a * c := Nat.mul_le_mul_left a hc_ge2
    omega
  have hac_pos : (0 : Int) < (a : Int) * (c : Int) - 1 := by
    have : ((2 : Nat) : Int) ≤ ((a * c : Nat) : Int) := Int.ofNat_le.mpr hac_ge2
    rw [nat_cast_mul] at this
    omega
  have ht3 : (0 : Int) < (eps : Int) * ((a : Int) * (c : Int) - 1) :=
    Int.mul_pos (show (0 : Int) < eps by omega) hac_pos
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

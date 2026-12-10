/-
  ShiftedMagma_07a_CoreExpand.lean
  Автономный модуль 07a: базовые раскрытия операции на упорядоченных парах,
  свойства нуля и диагонали. Без импортов, без Mathlib, без `sorry`.
-/

namespace ShiftedMagma07a

/-- Коммутативная сдвиговая операция на ℕ. -/
def op (eps a b : Nat) : Nat :=
  if a ≥ b then a * b + eps * (a - b) else a * b + eps * (b - a)

theorem nat_cast_add (m n : Nat) :
    ((m + n : Nat) : Int) = (m : Int) + (n : Int) := by
  omega

theorem nat_cast_mul (m n : Nat) :
    ((m * n : Nat) : Int) = (m : Int) * (n : Int) := by
  induction n with
  | zero =>
    rw [Nat.mul_zero]; rfl
  | succ n ih =>
    rw [Nat.mul_succ, nat_cast_add, ih]
    have hsucc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hsucc, Int.mul_add, Int.mul_one]

theorem op_comm (eps a b : Nat) :
    op eps a b = op eps b a := by
  unfold op
  by_cases h1 : a ≥ b <;> by_cases h2 : b ≥ a
  · have heq : a = b := by omega
    subst heq; rfl
  · simp only [h1, h2, ↓reduceIte, Nat.mul_comm]
  · simp only [h1, h2, ↓reduceIte, Nat.mul_comm]
  · omega

theorem op_of_le {eps a b : Nat} (h : a ≤ b) :
    op eps a b = a * b + eps * (b - a) := by
  unfold op
  by_cases hge : a ≥ b
  · have heq : a = b := by omega
    subst heq
    simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  · simp only [hge, ↓reduceIte]

theorem op_of_ge {eps a b : Nat} (h : a ≥ b) :
    op eps a b = a * b + eps * (a - b) := by
  unfold op
  simp only [h, ↓reduceIte]

theorem op_diag (eps a : Nat) :
    op eps a a = a * a := by
  rw [op_of_le (Nat.le_refl a)]
  simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]

theorem op_zero_left (eps b : Nat) :
    op eps 0 b = eps * b := by
  rw [op_of_le (Nat.zero_le b)]
  simp only [Nat.zero_mul, Nat.zero_add, Nat.sub_zero]

theorem op_eps0 (a b : Nat) :
    op 0 a b = a * b := by
  unfold op
  by_cases h : a ≥ b <;> simp only [h, ↓reduceIte, Nat.zero_mul, Nat.add_zero]

theorem op_ge_max {eps a b : Nat} (_heps : 1 ≤ eps) (ha : 1 ≤ a) (hab : a ≤ b) :
    b ≤ op eps a b := by
  rw [op_of_le hab]
  have h1 : b ≤ a * b := Nat.le_mul_of_pos_left b ha
  omega

theorem lhs_expand_ge (eps a b c : Nat) (hab : a ≤ b) (hc_le : c ≤ op eps a b) :
    ((op eps (op eps a b) c : Nat) : Int) =
      (a : Int) * (b : Int) * (c : Int) +
      (eps : Int) * ((b : Int) - (a : Int)) * (c : Int) +
      (eps : Int) * ((a : Int) * (b : Int) + (eps : Int) * ((b : Int) - (a : Int)) - (c : Int)) := by
  rw [op_of_ge hc_le, op_of_le hab]
  have hsub1 : ((b - a : Nat) : Int) = (b : Int) - (a : Int) := Int.ofNat_sub hab
  have hsub2 : ((a * b + eps * (b - a) - c : Nat) : Int) =
      ((a * b + eps * (b - a) : Nat) : Int) - (c : Int) :=
    Int.ofNat_sub (by rw [← op_of_le hab]; exact hc_le)
  rw [nat_cast_add, nat_cast_mul, nat_cast_mul, hsub2, nat_cast_add, nat_cast_mul, nat_cast_mul, hsub1]
  rw [Int.add_mul]

theorem lhs_expand_lt (eps a b c : Nat) (hab : a ≤ b) (hle : op eps a b ≤ c) :
    ((op eps (op eps a b) c : Nat) : Int) =
      (a : Int) * (b : Int) * (c : Int) +
      (eps : Int) * ((b : Int) - (a : Int)) * (c : Int) +
      (eps : Int) * ((c : Int) - ((a : Int) * (b : Int) + (eps : Int) * ((b : Int) - (a : Int)))) := by
  rw [op_of_le hle, op_of_le hab]
  have hsub1 : ((b - a : Nat) : Int) = (b : Int) - (a : Int) := Int.ofNat_sub hab
  have hsub2 : ((c - (a * b + eps * (b - a)) : Nat) : Int) =
      (c : Int) - ((a * b + eps * (b - a) : Nat) : Int) :=
    Int.ofNat_sub (by rw [← op_of_le hab]; exact hle)
  rw [nat_cast_add, nat_cast_mul, nat_cast_mul, hsub2, nat_cast_add, nat_cast_mul, nat_cast_mul, hsub1]
  rw [Int.add_mul]

theorem rhs_expand (eps a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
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

end ShiftedMagma07a

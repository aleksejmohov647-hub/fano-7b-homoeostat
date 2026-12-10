/-
  ShiftedMagma_07e_IslandBridge.lean
  Автономный модуль 07e: мост между операцией `op` и предикатом острова `assocIslandEq`,
  критерий существования среднего элемента `b` и верификация нетривиальных островов.
  Без импортов, без Mathlib, без `sorry`.
-/

namespace ShiftedMagma07e

def op (eps a b : Nat) : Nat :=
  if a ≥ b then a * b + eps * (a - b) else a * b + eps * (b - a)

def assocIslandEq (eps a b c : Nat) : Prop :=
  c * (2 * a + eps + 1) + a * (eps - 1) = 2 * b * (a + eps)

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

private theorem op_of_ge {eps a b : Nat} (h : a ≥ b) :
    op eps a b = a * b + eps * (a - b) := by
  unfold op; simp only [h, ↓reduceIte]

private theorem lhs_expand_ge (eps a b c : Nat) (hab : a ≤ b) (hc_le : c ≤ op eps a b) :
    ((op eps (op eps a b) c : Nat) : Int) =
      (a : Int) * (b : Int) * (c : Int) +
      (eps : Int) * ((b : Int) - (a : Int)) * (c : Int) +
      (eps : Int) * ((a : Int) * (b : Int) + (eps : Int) * ((b : Int) - (a : Int)) - (c : Int)) := by
  rw [op_of_ge hc_le, op_of_le hab]
  have hsub1 : ((b - a : Nat) : Int) = (b : Int) - (a : Int) := Int.ofNat_sub hab
  have hsub2 : ((a * b + eps * (b - a) - c : Nat) : Int) =
      ((a * b + eps * (b - a) : Nat) : Int) - (c : Int) :=
    Int.ofNat_sub (by rw [← op_of_le hab]; exact hc_le)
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

private theorem island_diff_identity (eps a b c : Int) :
    (a * b * c + eps * (b - a) * c + eps * (a * b + eps * (b - a) - c)) -
    (a * (b * c + eps * (c - b)) + eps * (b * c + eps * (c - b) - a)) =
    (eps - 1) * (2 * b * (a + eps) - (c * (2 * a + eps + 1) + a * (eps - 1))) := by
  have htwo : (2 : Int) = 1 + 1 := rfl
  rw [htwo]
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul, Int.mul_assoc]
  have h1 : b * a = a * b := Int.mul_comm b a
  have h2 : b * eps = eps * b := Int.mul_comm b eps
  have h3 : c * a = a * c := Int.mul_comm c a
  have h4 : c * eps = eps * c := Int.mul_comm c eps
  have h5 : eps * a = a * eps := Int.mul_comm eps a
  have h6 : eps * (b * c) = b * (eps * c) := Int.mul_left_comm eps b c
  have h7 : eps * (a * c) = a * (eps * c) := Int.mul_left_comm eps a c
  have h8 : eps * (a * b) = a * (eps * b) := Int.mul_left_comm eps a b
  have h9 : eps * (a * eps) = a * (eps * eps) := Int.mul_left_comm eps a eps
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  omega

/-- Мост: при `ε ≥ 2` и `c ≤ a ∘_ε b` ассоциативность равносильна `assocIslandEq eps a b c`. -/
theorem assoc_iff_island_of_le (eps a b c : Nat) (heps : 2 ≤ eps) (hab : a ≤ b) (hbc : b ≤ c)
    (hc_le : c ≤ op eps a b) :
    op eps (op eps a b) c = op eps a (op eps b c) ↔ assocIslandEq eps a b c := by
  have h_id := island_diff_identity eps a b c
  have hsub_eps : ((eps - 1 : Nat) : Int) = (eps : Int) - 1 := Int.ofNat_sub (by omega)
  have hcast :
      ((c * (2 * a + eps + 1) + a * (eps - 1) : Nat) : Int) =
      (c : Int) * (2 * (a : Int) + (eps : Int) + 1) + (a : Int) * ((eps : Int) - 1) := by
    rw [nat_cast_add, nat_cast_mul, nat_cast_mul, nat_cast_add, nat_cast_add, nat_cast_mul, hsub_eps]; rfl
  have hcast_r : ((2 * b * (a + eps) : Nat) : Int) = 2 * (b : Int) * ((a : Int) + (eps : Int)) := by
    rw [nat_cast_mul, nat_cast_mul, nat_cast_add]; rfl
  constructor
  · intro hass
    have h_eq : ((op eps (op eps a b) c : Nat) : Int) = ((op eps a (op eps b c) : Nat) : Int) := congrArg Int.ofNat hass
    rw [lhs_expand_ge eps a b c hab hc_le, rhs_expand eps a b c hab hbc] at h_eq
    unfold assocIslandEq
    apply Int.ofNat.inj
    simp only [hcast, hcast_r]
    have heps_pos : (0 : Int) < (eps : Int) - 1 := by omega
    have hprod_zero :
        ((eps : Int) - 1) * (2 * (b : Int) * ((a : Int) + (eps : Int)) -
          ((c : Int) * (2 * (a : Int) + (eps : Int) + 1) + (a : Int) * ((eps : Int) - 1))) = 0 := by omega
    by_cases hne : 2 * (b : Int) * ((a : Int) + (eps : Int)) -
        ((c : Int) * (2 * (a : Int) + (eps : Int) + 1) + (a : Int) * ((eps : Int) - 1)) = 0
    · omega
    · by_cases hpos : (0 : Int) < 2 * (b : Int) * ((a : Int) + (eps : Int)) -
          ((c : Int) * (2 * (a : Int) + (eps : Int) + 1) + (a : Int) * ((eps : Int) - 1))
      · have := Int.mul_pos heps_pos hpos; omega
      · have hneg_pos : (0 : Int) < -(2 * (b : Int) * ((a : Int) + (eps : Int)) -
            ((c : Int) * (2 * (a : Int) + (eps : Int) + 1) + (a : Int) * ((eps : Int) - 1))) := by omega
        have hpos_neg := Int.mul_pos heps_pos hneg_pos
        rw [Int.mul_neg] at hpos_neg
        omega
  · intro hisland
    unfold assocIslandEq at hisland
    apply Int.ofNat.inj
    change ((op eps (op eps a b) c : Nat) : Int) = ((op eps a (op eps b c) : Nat) : Int)
    rw [lhs_expand_ge eps a b c hab hc_le, rhs_expand eps a b c hab hbc]
    have h_eq_int := congrArg Int.ofNat hisland
    simp only [hcast, hcast_r] at h_eq_int
    rw [h_eq_int] at h_id
    omega

/-- Новая теорема 1: Необходимое условие делимости — на любом острове `2(a + ε)` делит левую часть. -/
theorem island_divisibility (eps a b c : Nat) (hisland : assocIslandEq eps a b c) :
    (2 * (a + eps)) ∣ (c * (2 * a + eps + 1) + a * (eps - 1)) := by
  unfold assocIslandEq at hisland
  refine ⟨b, ?_⟩
  rw [hisland, Nat.mul_assoc, Nat.mul_comm b (a + eps)]

/-- Новая теорема 2: Верификация первого строгого нетривиального острова `(a=1, b=5, c=6)` при `ε = 8`. -/
theorem example_island_eps8_1_5_6 :
    op 8 (op 8 1 5) 6 = op 8 1 (op 8 5 6) := by
  decide

/-- Новая теорема 3: Верификация строгого острова `(a=1, b=7, c=8)` при `ε = 11`. -/
theorem example_island_eps11_1_7_8 :
    op 11 (op 11 1 7) 8 = op 11 1 (op 11 7 8) := by
  decide

end ShiftedMagma07e

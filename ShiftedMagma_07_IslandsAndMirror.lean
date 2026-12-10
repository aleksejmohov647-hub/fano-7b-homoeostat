/-
  ShiftedMagma_07_IslandsAndMirror.lean
  Модуль 07: Ассоциативные острова коммутативной магмы, форма в приращениях,
  вырождение при ε = 1 и слепой ассоциатор зеркальной (знаковой) магмы на ℤ.

  Согласовано с базовой библиотекой (без Mathlib, на чистом ядре Lean 4 и `omega`, без `sorry`).
-/

import ShiftedMagma_02_MagmaAtoms

namespace ShiftedMagma

/-- Зеркальная (знаковая) магма на ℤ: `a ⋆_ε b = ab + ε(a − b)`. -/
def mirrorOp (eps a b : Int) : Int :=
  a * b + eps * (a - b)

/-- Ассоциатор зеркальной магмы: `(a ⋆_ε b) ⋆_ε c − a ⋆_ε (b ⋆_ε c)`. -/
def mirrorAssoc (eps a b c : Int) : Int :=
  mirrorOp eps (mirrorOp eps a b) c - mirrorOp eps a (mirrorOp eps b c)

/-- Предикат ассоциативного острова при `a ≤ b ≤ c`
    (эквивалент `(a ∘_ε b) ∘_ε c = a ∘_ε (b ∘_ε c)`). -/
def assocIslandEq (eps a b c : Nat) : Prop :=
  c * (2 * a + eps + 1) + a * (eps - 1) = 2 * b * (a + eps)

/-- Эквивалентная форма острова в приращениях (`u = b - a`, `w = c - b`):
    `(ε − 1)(b − a) = (2a + ε + 1)(c − b)`. -/
def assocIslandDiffEq (eps a b c : Nat) : Prop :=
  (eps - 1) * (b - a) = (2 * a + eps + 1) * (c - b)

/-! ### 0. Локальные леммы коэрсии Nat → Int на чистом ядре Lean 4 -/

private theorem nat_cast_add (m n : Nat) :
    ((m + n : Nat) : Int) = (m : Int) + (n : Int) := by
  omega

private theorem nat_cast_mul (m n : Nat) :
    ((m * n : Nat) : Int) = (m : Int) * (n : Int) := by
  induction n with
  | zero =>
    rw [Nat.mul_zero]
    rfl
  | succ n ih =>
    rw [Nat.mul_succ, nat_cast_add, ih]
    have hsucc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hsucc, Int.mul_add, Int.mul_one]

/-! ### 1. Базовые алгебраические разложения на чистом Nat/Int (без Mathlib) -/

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

private theorem lhs_expand_ge (eps a b c : Nat) (hab : a ≤ b)
    (hc_le : c ≤ op eps a b) :
    ((op eps (op eps a b) c : Nat) : Int) =
      (a : Int) * (b : Int) * (c : Int) +
      (eps : Int) * ((b : Int) - (a : Int)) * (c : Int) +
      (eps : Int) * ((a : Int) * (b : Int) + (eps : Int) * ((b : Int) - (a : Int)) - (c : Int)) := by
  have h1 : op eps (op eps a b) c = op eps a b * c + eps * (op eps a b - c) := op_of_ge hc_le
  have h2 : op eps a b = a * b + eps * (b - a) := op_of_le hab
  rw [h1, h2]
  have hz1 : (((a * b + eps * (b - a)) * c + eps * (a * b + eps * (b - a) - c) : Nat) : Int) =
      ((a : Int) * (b : Int) + (eps : Int) * ((b : Int) - (a : Int))) * (c : Int) +
      (eps : Int) * ((a : Int) * (b : Int) + (eps : Int) * ((b : Int) - (a : Int)) - (c : Int)) := by
    have hsub1 : ((b - a : Nat) : Int) = (b : Int) - (a : Int) := Int.ofNat_sub hab
    have hsub2 : ((a * b + eps * (b - a) - c : Nat) : Int) =
        ((a * b + eps * (b - a) : Nat) : Int) - (c : Int) := Int.ofNat_sub (by omega)
    rw [hsub2]
    rw [nat_cast_add, nat_cast_mul, nat_cast_add, nat_cast_mul, nat_cast_mul, hsub1]
  rw [hz1]
  have hdist : ((a : Int) * (b : Int) + (eps : Int) * ((b : Int) - (a : Int))) * (c : Int) =
      (a : Int) * (b : Int) * (c : Int) + (eps : Int) * ((b : Int) - (a : Int)) * (c : Int) :=
    Int.add_mul _ _ _
  rw [hdist]

private theorem lhs_expand_lt (eps a b c : Nat) (hab : a ≤ b)
    (hle : op eps a b ≤ c) :
    ((op eps (op eps a b) c : Nat) : Int) =
      (a : Int) * (b : Int) * (c : Int) +
      (eps : Int) * ((b : Int) - (a : Int)) * (c : Int) +
      (eps : Int) * ((c : Int) - ((a : Int) * (b : Int) + (eps : Int) * ((b : Int) - (a : Int)))) := by
  have h1 : op eps (op eps a b) c = op eps a b * c + eps * (c - op eps a b) := op_of_le hle
  have h2 : op eps a b = a * b + eps * (b - a) := op_of_le hab
  rw [h1, h2]
  have hz1 : (((a * b + eps * (b - a)) * c + eps * (c - (a * b + eps * (b - a))) : Nat) : Int) =
      ((a : Int) * (b : Int) + (eps : Int) * ((b : Int) - (a : Int))) * (c : Int) +
      (eps : Int) * ((c : Int) - ((a : Int) * (b : Int) + (eps : Int) * ((b : Int) - (a : Int)))) := by
    have hsub1 : ((b - a : Nat) : Int) = (b : Int) - (a : Int) := Int.ofNat_sub hab
    have hsub2 : ((c - (a * b + eps * (b - a)) : Nat) : Int) =
        (c : Int) - ((a * b + eps * (b - a) : Nat) : Int) := Int.ofNat_sub (by omega)
    rw [nat_cast_add, nat_cast_mul, hsub2, nat_cast_add, nat_cast_mul, nat_cast_mul, hsub1]
  rw [hz1]
  have hdist : ((a : Int) * (b : Int) + (eps : Int) * ((b : Int) - (a : Int))) * (c : Int) =
      (a : Int) * (b : Int) * (c : Int) + (eps : Int) * ((b : Int) - (a : Int)) * (c : Int) :=
    Int.add_mul _ _ _
  rw [hdist]

private theorem rhs_expand (eps a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    ((op eps a (op eps b c) : Nat) : Int) =
      (a : Int) * ((b : Int) * (c : Int) + (eps : Int) * ((c : Int) - (b : Int))) +
      (eps : Int) * ((b : Int) * (c : Int) + (eps : Int) * ((c : Int) - (b : Int)) - (a : Int)) := by
  have hbc_val : op eps b c = b * c + eps * (c - b) := op_of_le hbc
  have ha_le : a ≤ op eps b c := by
    rw [hbc_val]
    have h1 : b ≤ b * c := Nat.le_mul_of_pos_right b (by omega)
    omega
  have h1 : op eps a (op eps b c) = a * op eps b c + eps * (op eps b c - a) := op_of_le ha_le
  rw [h1, hbc_val]
  have hsub1 : ((c - b : Nat) : Int) = (c : Int) - (b : Int) := Int.ofNat_sub hbc
  have hsub2 : ((b * c + eps * (c - b) - a : Nat) : Int) =
      ((b * c + eps * (c - b) : Nat) : Int) - (a : Int) := Int.ofNat_sub (by omega)
  rw [nat_cast_add, nat_cast_mul, hsub2, nat_cast_add, nat_cast_mul, nat_cast_mul, hsub1]

/-- Канонизация произведений для разности `(a ∘_ε b) ∘_ε c - a ∘_ε (b ∘_ε c)` при `c ≤ a ∘_ε b`. -/
private theorem island_diff_identity (eps a b c : Int) :
    (a * b * c + eps * (b - a) * c + eps * (a * b + eps * (b - a) - c)) -
    (a * (b * c + eps * (c - b)) + eps * (b * c + eps * (c - b) - a)) =
    (eps - 1) * (2 * b * (a + eps) - (c * (2 * a + eps + 1) + a * (eps - 1))) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_one, Int.one_mul, Int.mul_assoc]
  have h1 : eps * (b * c) = b * (eps * c) := Int.mul_left_comm eps b c
  have h2 : eps * (a * c) = a * (eps * c) := Int.mul_left_comm eps a c
  have h3 : eps * (a * b) = a * (eps * b) := Int.mul_left_comm eps a b
  have h4 : c * (2 * a) = 2 * (a * c) := by
    rw [Int.mul_comm c (2 * a), Int.mul_assoc, Int.mul_comm a c]
  have h5 : c * eps = eps * c := Int.mul_comm c eps
  have h6 : 2 * b * a = 2 * (a * b) := by
    rw [Int.mul_assoc, Int.mul_comm b a]
  have h7 : 2 * b * eps = 2 * (eps * b) := by
    rw [Int.mul_assoc, Int.mul_comm b eps]
  have h8 : 2 * (a * b) = a * b + a * b := by
    rw [Int.two_mul, Int.add_mul]
  have h9 : 2 * (eps * b) = eps * b + eps * b := by
    rw [Int.two_mul, Int.add_mul]
  have h10 : 2 * (a * c) = a * c + a * c := by
    rw [Int.two_mul, Int.add_mul]
  have h11 : eps * (2 * (a * b)) = 2 * (a * (eps * b)) := by
    rw [← Int.mul_assoc, Int.mul_comm eps 2, Int.mul_assoc, h3]
  have h12 : eps * (2 * (eps * b)) = 2 * (eps * (eps * b)) := by
    rw [← Int.mul_assoc, Int.mul_comm eps 2, Int.mul_assoc]
  have h13 : eps * (2 * (a * c)) = 2 * (a * (eps * c)) := by
    rw [← Int.mul_assoc, Int.mul_comm eps 2, Int.mul_assoc, h2]
  have h15 : 2 * (a * (eps * b)) = a * (eps * b) + a * (eps * b) := by
    rw [Int.two_mul, Int.add_mul]
  have h16 : 2 * (eps * (eps * b)) = eps * (eps * b) + eps * (eps * b) := by
    rw [Int.two_mul, Int.add_mul]
  have h17 : 2 * (a * (eps * c)) = a * (eps * c) + a * (eps * c) := by
    rw [Int.two_mul, Int.add_mul]
  rw [h1, h2, h3, h4, h5, h6, h7, h11, h12, h13, h8, h9, h10, h15, h16, h17]
  omega

/-! ### 2. Отсечение ветви `a ∘_ε b < c` при ассоциативности -/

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
  have h_rearr :
      ((eps : Int) - 1) * ((c : Int) - (b : Int)) +
      ((a : Int) * (b : Int) + (eps : Int) * ((b : Int) - (a : Int)) - (b : Int)) *
        ((c : Int) - (a : Int)) +
      (eps : Int) * ((b : Int) - (a : Int)) * ((c : Int) - 1) = 0 := by
    have hcalc :
        ((a : Int) * (b : Int) * (c : Int) +
          (eps : Int) * ((b : Int) - (a : Int)) * (c : Int) +
          (eps : Int) * ((c : Int) - ((a : Int) * (b : Int) + (eps : Int) * ((b : Int) - (a : Int))))) -
        ((a : Int) * ((b : Int) * (c : Int) + (eps : Int) * ((c : Int) - (b : Int))) +
          (eps : Int) * ((b : Int) * (c : Int) + (eps : Int) * ((c : Int) - (b : Int)) - (a : Int))) =
        ((eps : Int) - 1) * ((c : Int) - (b : Int)) +
        ((a : Int) * (b : Int) + (eps : Int) * ((b : Int) - (a : Int)) - (b : Int)) *
          ((c : Int) - (a : Int)) +
        (eps : Int) * ((b : Int) - (a : Int)) * ((c : Int) - 1) := by
      simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
        Int.mul_one, Int.one_mul, Int.mul_assoc]
      have h1 : (eps : Int) * ((b : Int) * (c : Int)) = (b : Int) * ((eps : Int) * (c : Int)) :=
        Int.mul_left_comm _ _ _
      have h2 : (eps : Int) * ((a : Int) * (c : Int)) = (a : Int) * ((eps : Int) * (c : Int)) :=
        Int.mul_left_comm _ _ _
      have h3 : (eps : Int) * ((a : Int) * (b : Int)) = (a : Int) * ((eps : Int) * (b : Int)) :=
        Int.mul_left_comm _ _ _
      have h4 : (b : Int) * (a : Int) = (a : Int) * (b : Int) := Int.mul_comm _ _
      rw [h1, h2, h3, h4]
      omega
    omega
  have ht1 : 0 ≤ ((eps : Int) - 1) * ((c : Int) - (b : Int)) :=
    Int.mul_nonneg (by omega) (by omega)
  have hab_ge_b : b ≤ a * b := Nat.le_mul_of_pos_left b ha
  have ht2 : 0 ≤ ((a : Int) * (b : Int) + (eps : Int) * ((b : Int) - (a : Int)) - (b : Int)) *
      ((c : Int) - (a : Int)) := by
    have hpos_left : (0 : Int) ≤ (a : Int) * (b : Int) + (eps : Int) * ((b : Int) - (a : Int)) - (b : Int) := by
      have : ((b : Nat) : Int) ≤ ((a * b : Nat) : Int) := Int.ofNat_le.mpr hab_ge_b
      rw [nat_cast_mul] at this
      have : (0 : Int) ≤ (eps : Int) * ((b : Int) - (a : Int)) :=
        Int.mul_nonneg (by omega) (by omega)
      omega
    exact Int.mul_nonneg hpos_left (by omega)
  have ht3 : 0 ≤ (eps : Int) * ((b : Int) - (a : Int)) * ((c : Int) - 1) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have ht3_zero : (eps : Int) * ((b : Int) - (a : Int)) * ((c : Int) - 1) = 0 := by omega
  by_cases hc1 : c = 1
  · subst hc1
    have ha1 : a = 1 := by omega
    have hb1 : b = 1 := by omega
    subst ha1 hb1
    rw [hab_val] at hlt'
    simp only [Nat.mul_one, Nat.sub_self, Nat.mul_zero, Nat.add_zero] at hlt'
    omega
  · have hc_ge2 : (0 : Int) < (c : Int) - 1 := by omega
    have h12_zero : (eps : Int) * ((b : Int) - (a : Int)) = 0 := by
      by_cases hne : (eps : Int) * ((b : Int) - (a : Int)) = 0
      · exact hne
      · have hpos12 : (0 : Int) < (eps : Int) * ((b : Int) - (a : Int)) := by
          have := Int.mul_nonneg (show (0 : Int) ≤ eps by omega) (show (0 : Int) ≤ (b : Int) - a by omega)
          omega
        have hpos_prod : (0 : Int) < (eps : Int) * ((b : Int) - (a : Int)) * ((c : Int) - 1) :=
          Int.mul_pos hpos12 hc_ge2
        omega
    have hab_eq : a = b := by
      by_cases hne : a = b
      · exact hne
      · have hpos_ba : (0 : Int) < (b : Int) - (a : Int) := by omega
        have hpos_eps : (0 : Int) < (eps : Int) := by omega
        have hpos_prod := Int.mul_pos hpos_eps hpos_ba
        omega
    subst hab_eq
    have hab_sq : op eps a a = a * a := by
      rw [hab_val]
      simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
    rw [hab_sq] at hlt' hass
    by_cases ha1 : a = 1
    · subst ha1
      simp only [Nat.mul_one] at hlt'
      have h1c : op eps 1 c = c + eps * (c - 1) := by
        rw [op_of_le hbc, Nat.one_mul]
      have h1_rhs : op eps 1 (op eps 1 c) = op eps 1 c + eps * (op eps 1 c - 1) := by
        rw [op_of_le (by rw [h1c]; omega), Nat.one_mul]
      rw [h1c, h1_rhs] at hass
      omega
    · have ha_ge2 : a ≥ 2 := by omega
      have h_aa_ge : a * a ≥ 2 * a := Nat.mul_le_mul_right a ha_ge2
      have h_aa_le_c : a * a ≤ c := by omega
      have h_c_ge_2a : c ≥ 2 * a := by omega
      have h_t2_pos : (0 : Int) < ((a : Int) * (a : Int) + (eps : Int) * ((a : Int) - (a : Int)) - (a : Int)) *
          ((c : Int) - (a : Int)) := by
        have h1 : (0 : Int) < (a : Int) * (a : Int) + (eps : Int) * ((a : Int) - (a : Int)) - (a : Int) := by
          have : ((2 * a : Nat) : Int) ≤ ((a * a : Nat) : Int) := Int.ofNat_le.mpr h_aa_ge
          rw [nat_cast_mul, nat_cast_mul] at this
          omega
        exact Int.mul_pos h1 (by omega)
      omega

/-! ### 3. Теорема об ассоциативных островах и форма в приращениях (Парадокс 6) -/

theorem assoc_island (eps a b c : Nat) (heps : 1 ≤ eps) (ha : 1 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) :
    op eps (op eps a b) c = op eps a (op eps b c) ↔ assocIslandEq eps a b c := by
  constructor
  · intro hass
    have hc_le : c ≤ op eps a b := le_op_of_assoc heps ha hab hbc hass
    have h_eq_int : ((op eps (op eps a b) c : Nat) : Int) = ((op eps a (op eps b c) : Nat) : Int) :=
      congrArg Int.ofNat hass
    rw [lhs_expand_ge eps a b c hab hc_le, rhs_expand eps a b c hab hbc] at h_eq_int
    unfold assocIslandEq
    have h_iff := island_diff_identity eps a b c
    by_cases heps1 : eps = 1
    · subst heps1
      have hc_le1 : c ≤ a * b + (b - a) := by
        have := op_of_le hab (eps := 1)
        omega
      by_cases ha1 : a = 1
      · subst ha1
        simp only [Nat.one_mul] at hc_le1
        have hb_eq_c : b = c := by omega
        subst hb_eq_c
        omega
      · have ha2 : a ≥ 2 := by omega
        have h2b : 2 * b ≤ a * b := Nat.mul_le_mul_right b ha2
        omega
    · have heps2 : (0 : Int) < (eps : Int) - 1 := by omega
      have hdiff0 : ((eps : Int) - 1) *
          (2 * (b : Int) * ((a : Int) + (eps : Int)) -
            ((c : Int) * (2 * (a : Int) + (eps : Int) + 1) + (a : Int) * ((eps : Int) - 1))) = 0 := by
        omega
      have hfactor0 :
          2 * (b : Int) * ((a : Int) + (eps : Int)) -
            ((c : Int) * (2 * (a : Int) + (eps : Int) + 1) + (a : Int) * ((eps : Int) - 1)) = 0 := by
        by_cases hne : 2 * (b : Int) * ((a : Int) + (eps : Int)) -
            ((c : Int) * (2 * (a : Int) + (eps : Int) + 1) + (a : Int) * ((eps : Int) - 1)) = 0
        · exact hne
        · by_cases hpos : (0 : Int) < 2 * (b : Int) * ((a : Int) + (eps : Int)) -
              ((c : Int) * (2 * (a : Int) + (eps : Int) + 1) + (a : Int) * ((eps : Int) - 1))
          · have := Int.mul_pos heps2 hpos; omega
          · have hneg : 2 * (b : Int) * ((a : Int) + (eps : Int)) -
                ((c : Int) * (2 * (a : Int) + (eps : Int) + 1) + (a : Int) * ((eps : Int) - 1)) < 0 := by omega
            have := Int.mul_pos heps2 (show (0 : Int) < -(2 * (b : Int) * ((a : Int) + (eps : Int)) -
                ((c : Int) * (2 * (a : Int) + (eps : Int) + 1) + (a : Int) * ((eps : Int) - 1))) by omega)
            have hneg_mul : ((eps : Int) - 1) *
                (-(2 * (b : Int) * ((a : Int) + (eps : Int)) -
                  ((c : Int) * (2 * (a : Int) + (eps : Int) + 1) + (a : Int) * ((eps : Int) - 1)))) =
                -(((eps : Int) - 1) *
                  (2 * (b : Int) * ((a : Int) + (eps : Int)) -
                    ((c : Int) * (2 * (a : Int) + (eps : Int) + 1) + (a : Int) * ((eps : Int) - 1)))) :=
              Int.mul_neg _ _
            omega
      have hsub_eps : ((eps - 1 : Nat) : Int) = (eps : Int) - 1 := Int.ofNat_sub heps
      have hcast_eq :
          ((c * (2 * a + eps + 1) + a * (eps - 1) : Nat) : Int) =
          ((2 * b * (a + eps) : Nat) : Int) := by
        rw [nat_cast_add, nat_cast_mul, nat_cast_mul, nat_cast_mul, nat_cast_mul,
          nat_cast_add, nat_cast_add, nat_cast_add, nat_cast_mul, hsub_eps]
        have h2 : ((2 : Nat) : Int) = 2 := rfl
        have h1 : ((1 : Nat) : Int) = 1 := rfl
        rw [h2, h1]
        omega
      exact Int.ofNat.inj hcast_eq
  · intro hisland
    unfold assocIslandEq at hisland
    have hc_le : c ≤ op eps a b := by
      rw [op_of_le hab]
      by_cases ha1 : a = 1
      · subst ha1
        simp only [Nat.one_mul, Nat.mul_one] at hisland ⊢
        omega
      · have ha2 : a ≥ 2 := by omega
        have hab_ge_2b : a * b ≥ 2 * b := Nat.mul_le_mul_right b ha2
        have h_c_le_2b : c ≤ 2 * b := by
          by_cases hc2b : c ≤ 2 * b
          · exact hc2b
          · exfalso
            have hgt : 2 * b + 1 ≤ c := by omega
            have h1 : c * (eps + 5) ≤ c * (2 * a + eps + 1) :=
              Nat.mul_le_mul_left c (by omega)
            have h1' : c * (eps + 5) = c * eps + 5 * c := by
              rw [Nat.mul_add, Nat.mul_comm c 5]
            rw [h1'] at h1
            have h2 : 2 * b * (a + eps) = 2 * (a * b) + 2 * (b * eps) := by
              rw [Nat.mul_add, Nat.mul_assoc 2 b a, Nat.mul_comm b a, Nat.mul_assoc 2 b eps]
            rw [h2] at hisland
            have h4 : a * (eps - 1) ≤ a * eps := Nat.mul_le_mul_left a (by omega)
            have h5 : a * eps ≤ 2 * (b * eps) := by
              have h5a : a * eps ≤ (2 * b) * eps := Nat.mul_le_mul_right eps (by omega)
              rw [Nat.mul_assoc 2 b eps] at h5a
              exact h5a
            have h6 : 4 * b ≤ 2 * (a * b) := by
              have h6a := Nat.mul_le_mul_left 2 hab_ge_2b
              rw [← Nat.mul_assoc 2 2 b] at h6a
              exact h6a
            have h_ceps : (2 * b + 1) * eps ≤ c * eps := Nat.mul_le_mul_right eps hgt
            have h_dist : (2 * b + 1) * eps = 2 * (b * eps) + eps := by
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc 2 b eps]
            omega
        omega
    apply Int.ofNat.inj
    change ((op eps (op eps a b) c : Nat) : Int) = ((op eps a (op eps b c) : Nat) : Int)
    rw [lhs_expand_ge eps a b c hab hc_le, rhs_expand eps a b c hab hbc]
    have hsub_eps : ((eps - 1 : Nat) : Int) = (eps : Int) - 1 := Int.ofNat_sub heps
    have hisland_int :
        (c : Int) * (2 * (a : Int) + (eps : Int) + 1) + (a : Int) * ((eps : Int) - 1) =
        2 * (b : Int) * ((a : Int) + (eps : Int)) := by
      have h :
          ((c * (2 * a + eps + 1) + a * (eps - 1) : Nat) : Int) =
          ((2 * b * (a + eps) : Nat) : Int) :=
        congrArg Int.ofNat hisland
      rw [nat_cast_add, nat_cast_mul, nat_cast_mul, nat_cast_mul, nat_cast_mul,
        nat_cast_add, nat_cast_add, nat_cast_add, nat_cast_mul, hsub_eps] at h
      have h2 : ((2 : Nat) : Int) = 2 := rfl
      have h1 : ((1 : Nat) : Int) = 1 := rfl
      rw [h2, h1] at h
      exact h
    have h_id := island_diff_identity eps a b c
    rw [hisland_int] at h_id
    omega

/-- Эквивалентность двух записей критерия острова:
    `c(2a + ε + 1) + a(ε − 1) = 2b(a + ε)  ↔  (ε − 1)(b − a) = (2a + ε + 1)(c − b)`. -/
theorem assocIslandEq_iff_diff (eps a b c : Nat) (heps : 1 ≤ eps)
    (hab : a ≤ b) (hbc : b ≤ c) :
    assocIslandEq eps a b c ↔ assocIslandDiffEq eps a b c := by
  unfold assocIslandEq assocIslandDiffEq
  obtain ⟨u, rfl⟩ : ∃ u, b = a + u := ⟨b - a, by omega⟩
  obtain ⟨w, rfl⟩ : ∃ w, c = (a + u) + w := ⟨c - (a + u), by omega⟩
  have hsub1 : (a + u) - a = u := Nat.add_sub_cancel_left a u
  have hsub2 : ((a + u) + w) - (a + u) = w := Nat.add_sub_cancel_left (a + u) w
  rw [hsub1, hsub2]
  have hm1 : ((a + u) + w) * (2 * a + eps + 1) =
      (a + u) * (2 * a + eps + 1) + w * (2 * a + eps + 1) := Nat.add_mul _ _ _
  have hm2 : (a + u) * (2 * a + eps + 1) =
      a * (2 * a + eps + 1) + u * (2 * a + eps + 1) := Nat.add_mul _ _ _
  have hm3 : a * (2 * a + eps + 1) = a * (2 * a) + a * eps + a := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
  have hm4 : a * (2 * a) = 2 * (a * a) := Nat.mul_left_comm a 2 a
  have hm5 : u * (2 * a + eps + 1) = 2 * (a * u) + u * eps + u := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm, Nat.mul_comm u a]
  have hm6 : 2 * (a + u) * (a + eps) =
      2 * (a * a) + 2 * (a * eps) + 2 * (a * u) + 2 * (u * eps) := by
    rw [Nat.mul_add 2 a u, Nat.add_mul, Nat.mul_add (2 * a), Nat.mul_add (2 * u),
      Nat.mul_assoc 2 a a, Nat.mul_assoc 2 a eps, Nat.mul_assoc 2 u a, Nat.mul_assoc 2 u eps,
      Nat.mul_comm u a]
    omega
  have hm7 : a * (eps - 1) + a = a * eps := by
    have h := Nat.mul_add a (eps - 1) 1
    have he : (eps - 1) + 1 = eps := by omega
    rw [he, Nat.mul_one] at h
    exact h.symm
  have hm8 : (eps - 1) * u + u = u * eps := by
    have h := Nat.add_mul (eps - 1) 1 u
    have he : (eps - 1) + 1 = eps := by omega
    rw [he, Nat.one_mul, Nat.mul_comm eps u] at h
    exact h.symm
  have hc1 : w * (2 * a + eps + 1) = (2 * a + eps + 1) * w := Nat.mul_comm _ _
  rw [hm1, hm2, hm3, hm4, hm5, hm6, hc1]
  omega

/-- Критерий острова в приращениях (форма Алисы):
    `(a ∘_ε b) ∘_ε c = a ∘_ε (b ∘_ε c)  ↔  (ε − 1)(b − a) = (2a + ε + 1)(c − b)`. -/
theorem assoc_island_diff (eps a b c : Nat) (heps : 1 ≤ eps) (ha : 1 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) :
    op eps (op eps a b) c = op eps a (op eps b c) ↔ assocIslandDiffEq eps a b c :=
  (assoc_island eps a b c heps ha hab hbc).trans (assocIslandEq_iff_diff eps a b c heps hab hbc)

/-! ### 4. Вырождение при ε = 1: все тройки вида (a, b, b) при a ≤ b ассоциативны -/

theorem assoc_island_eps1_abb (a b : Nat) (hab : a ≤ b) :
    op 1 (op 1 a b) b = op 1 a (op 1 b b) := by
  by_cases ha0 : a = 0
  · subst ha0
    have h0b : op 1 0 b = b := by
      rw [op_of_le (Nat.zero_le b)]
      simp only [Nat.zero_mul, Nat.zero_add, Nat.sub_zero, Nat.one_mul]
    have hbb : op 1 b b = b * b := by
      rw [op_of_le (Nat.le_refl b)]
      simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
    have h0bb : op 1 0 (b * b) = b * b := by
      rw [op_of_le (Nat.zero_le _)]
      simp only [Nat.zero_mul, Nat.zero_add, Nat.sub_zero, Nat.one_mul]
    rw [h0b, hbb, h0bb]
  · have ha1 : 1 ≤ a := by omega
    rw [assoc_island_diff 1 a b b (Nat.le_refl 1) ha1 hab (Nat.le_refl b)]
    unfold assocIslandDiffEq
    simp only [Nat.sub_self, Nat.zero_mul, Nat.mul_zero]

/-! ### 5. Слепой ассоциатор зеркальной магмы на ℤ (Парадокс 7) -/

theorem mirror_blind_associator (eps a b c : Int) :
    mirrorAssoc eps a b c = eps * (eps * (a - c) + 2 * a * c - a - c) := by
  unfold mirrorAssoc mirrorOp
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
  have hc : eps * (2 * (a * c)) = eps * (a * c) + eps * (a * c) := by
    calc eps * (2 * (a * c)) = eps * (a * c + a * c) := by rw [Int.two_mul]
      _ = eps * (a * c) + eps * (a * c) := Int.mul_add eps (a * c) (a * c)
  have hc1 : eps * (a * c) = a * (eps * c) := Int.mul_left_comm eps a c
  have hc2 : eps * (a * b) = a * (eps * b) := Int.mul_left_comm eps a b
  rw [hc, hc1, hc2]
  omega

theorem mirror_associator_independent_of_middle (eps a b b' c : Int) :
    mirrorAssoc eps a b c = mirrorAssoc eps a b' c := by
  rw [mirror_blind_associator, mirror_blind_associator]

end ShiftedMagma

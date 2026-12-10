/-
  ShiftedMagma_07e_IslandBridge.lean
  Автономный модуль 07e: мост между операцией op и предикатом острова assocIslandEq,
  критерий существования среднего элемента b, доказательство бесконечности строгих
  островов ассоциативности при a = 1 и верификация нетривиальных островов.
  Без импортов, без Mathlib, без sorry.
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
    subst heq
    simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  · simp only [hge, ↓reduceIte]

private theorem op_of_ge {eps a b : Nat} (h : a ≥ b) :
    op eps a b = a * b + eps * (a - b) := by
  unfold op; simp only [h, ↓reduceIte]

private theorem lhs_expand_ge (eps a b c : Nat) (hab : a ≤ b) (hc_le : c ≤ op eps a b) :
    ((op eps (op eps a b) c : Nat) : Int) =
      (a : Int) * (b : Int) * (c : Int) +
      (eps : Int) * ((b : Int) - (a : Int)) * (c : Int) +
      (eps : Int) * ((a : Int) * (b : Int) + (eps : Int) * ((b : Int) - (a : Int)) - (c : Int)) := by
  have hc_le' : c ≤ a * b + eps * (b - a) := by
    rw [op_of_le hab] at hc_le
    exact hc_le
  rw [op_of_ge hc_le, op_of_le hab]
  have hsub1 : ((b - a : Nat) : Int) = (b : Int) - (a : Int) := Int.ofNat_sub hab
  have hsub2 : ((a * b + eps * (b - a) - c : Nat) : Int) =
      ((a * b + eps * (b - a) : Nat) : Int) - (c : Int) := Int.ofNat_sub hc_le'
  rw [nat_cast_add, nat_cast_mul, nat_cast_mul, hsub2, nat_cast_add, nat_cast_mul, nat_cast_mul, hsub1, Int.add_mul]

private theorem rhs_expand (eps a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    ((op eps a (op eps b c) : Nat) : Int) =
      (a : Int) * ((b : Int) * (c : Int) + (eps : Int) * ((c : Int) - (b : Int))) +
      (eps : Int) * ((b : Int) * (c : Int) + (eps : Int) * ((c : Int) - (b : Int)) - (a : Int)) := by
  have hbc_val : op eps b c = b * c + eps * (c - b) := op_of_le hbc
  have ha_le : a ≤ b * c + eps * (c - b) := by
    rcases Nat.eq_zero_or_pos c with rfl | hc_pos
    · have ha0 : a = 0 := by omega
      subst ha0; exact Nat.zero_le _
    · have h1 : b ≤ b * c := Nat.le_mul_of_pos_right b hc_pos
      have h2 : a ≤ b * c := Nat.le_trans hab h1
      exact Nat.le_trans h2 (Nat.le_add_right (b * c) (eps * (c - b)))
  have ha_le_op : a ≤ op eps b c := by
    rw [hbc_val]
    exact ha_le
  rw [op_of_le ha_le_op, hbc_val]
  have hsub1 : ((c - b : Nat) : Int) = (c : Int) - (b : Int) := Int.ofNat_sub hbc
  have hsub2 : ((b * c + eps * (c - b) - a : Nat) : Int) =
      ((b * c + eps * (c - b) : Nat) : Int) - (a : Int) := Int.ofNat_sub ha_le
  rw [nat_cast_add, nat_cast_mul, nat_cast_mul, hsub2, nat_cast_add, nat_cast_mul, nat_cast_mul, hsub1]

private theorem two_mul_int (x : Int) : 2 * x = x + x := by
  have h2 : (2 : Int) = 1 + 1 := rfl
  rw [h2, Int.add_mul, Int.one_mul]

private theorem int_mul_left_comm (x y z : Int) : x * (y * z) = y * (x * z) := by
  rw [← Int.mul_assoc, Int.mul_comm x y, Int.mul_assoc]

private theorem island_diff_identity (eps a b c : Int) :
    (a * b * c + eps * (b - a) * c + eps * (a * b + eps * (b - a) - c)) -
    (a * (b * c + eps * (c - b)) + eps * (b * c + eps * (c - b) - a)) =
    eps * (2 * b * (a + eps) - (c * (2 * a + eps + 1) + a * (eps - 1))) := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul,
             Int.mul_one, Int.mul_assoc]
  have h1 : eps * (b * c) = b * (eps * c) := int_mul_left_comm eps b c
  have h2 : eps * (a * c) = a * (eps * c) := int_mul_left_comm eps a c
  have h3 : eps * (a * b) = a * (eps * b) := int_mul_left_comm eps a b
  have h4 : c * (2 * a) = 2 * (a * c) := by
    rw [Int.mul_comm c (2 * a), Int.mul_assoc, Int.mul_comm a c]
  have h5 : c * eps = eps * c := Int.mul_comm c eps
  have h6 : 2 * (b * a) = 2 * (a * b) := by rw [Int.mul_comm b a]
  have h7 : 2 * (b * eps) = 2 * (eps * b) := by rw [Int.mul_comm b eps]
  have h8 : a * eps = eps * a := Int.mul_comm a eps
  have h11 : eps * (2 * (a * b)) = 2 * (a * (eps * b)) := by
    rw [← Int.mul_assoc, Int.mul_comm eps 2, Int.mul_assoc, h3]
  have h12 : eps * (2 * (eps * b)) = 2 * (eps * (eps * b)) := by
    rw [← Int.mul_assoc, Int.mul_comm eps 2, Int.mul_assoc]
  have h13 : eps * (2 * (a * c)) = 2 * (a * (eps * c)) := by
    rw [← Int.mul_assoc, Int.mul_comm eps 2, Int.mul_assoc, h2]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h11, h12, h13]
  repeat rw [two_mul_int]
  omega

private theorem ofNat_inj {m n : Nat} (h : ((m : Nat) : Int) = ((n : Nat) : Int)) : m = n := by
  omega

-- Мост: при eps >= 1 и a <= b <= c <= op eps a b ассоциативность равносильна assocIslandEq eps a b c.
theorem assoc_iff_island_of_le (eps a b c : Nat) (heps : 1 ≤ eps) (hab : a ≤ b) (hbc : b ≤ c)
    (hc_le : c ≤ op eps a b) :
    op eps (op eps a b) c = op eps a (op eps b c) ↔ assocIslandEq eps a b c := by
  have h_id := island_diff_identity eps a b c
  have hsub_eps : ((eps - 1 : Nat) : Int) = (eps : Int) - 1 := Int.ofNat_sub heps
  have hcast :
      ((c * (2 * a + eps + 1) + a * (eps - 1) : Nat) : Int) =
      (c : Int) * (2 * (a : Int) + (eps : Int) + 1) + (a : Int) * ((eps : Int) - 1) := by
    rw [nat_cast_add, nat_cast_mul, nat_cast_mul, nat_cast_add, nat_cast_add, nat_cast_mul, hsub_eps]
    rfl
  have hcast_r :
      ((2 * b * (a + eps) : Nat) : Int) = 2 * (b : Int) * ((a : Int) + (eps : Int)) := by
    rw [nat_cast_mul, nat_cast_mul, nat_cast_add]
    rfl
  constructor
  · intro hass
    have h_eq : ((op eps (op eps a b) c : Nat) : Int) = ((op eps a (op eps b c) : Nat) : Int) := by
      rw [hass]
    rw [lhs_expand_ge eps a b c hab hc_le, rhs_expand eps a b c hab hbc] at h_eq
    unfold assocIslandEq
    apply ofNat_inj
    rw [hcast, hcast_r]
    have heps_pos : (0 : Int) < (eps : Int) := by omega
    let diff : Int := 2 * (b : Int) * ((a : Int) + (eps : Int)) -
      ((c : Int) * (2 * (a : Int) + (eps : Int) + 1) + (a : Int) * ((eps : Int) - 1))
    have h_id' :
        ((a : Int) * (b : Int) * (c : Int) +
          (eps : Int) * ((b : Int) - (a : Int)) * (c : Int) +
          (eps : Int) * ((a : Int) * (b : Int) + (eps : Int) * ((b : Int) - (a : Int)) - (c : Int))) -
        ((a : Int) * ((b : Int) * (c : Int) + (eps : Int) * ((c : Int) - (b : Int))) +
          (eps : Int) * ((b : Int) * (c : Int) + (eps : Int) * ((c : Int) - (b : Int)) - (a : Int))) =
        (eps : Int) * diff := h_id
    by_cases hne : diff = 0
    · dsimp [diff] at hne; omega
    · by_cases hpos : (0 : Int) < diff
      · have := Int.mul_pos heps_pos hpos
        dsimp [diff] at hne; omega
      · have hneg_pos : (0 : Int) < -diff := by omega
        have hmul_pos := Int.mul_pos heps_pos hneg_pos
        have hmul_neg : (eps : Int) * (-diff) = -((eps : Int) * diff) :=
          Int.mul_neg (a := (eps : Int)) (b := diff)
        dsimp [diff] at hne; omega
  · intro hisland
    unfold assocIslandEq at hisland
    apply ofNat_inj
    rw [lhs_expand_ge eps a b c hab hc_le, rhs_expand eps a b c hab hbc]
    have h_eq_int :
        ((c * (2 * a + eps + 1) + a * (eps - 1) : Nat) : Int) = ((2 * b * (a + eps) : Nat) : Int) := by
      rw [hisland]
    rw [hcast, hcast_r] at h_eq_int
    rw [h_eq_int] at h_id
    omega

-- Теорема 1: Необходимое условие делимости — на любом острове 2(a + eps) делит левую часть.
theorem island_divisibility (eps a b c : Nat) (hisland : assocIslandEq eps a b c) :
    (2 * (a + eps)) ∣ (c * (2 * a + eps + 1) + a * (eps - 1)) := by
  unfold assocIslandEq at hisland
  refine ⟨b, ?_⟩
  rw [hisland, Nat.mul_assoc, Nat.mul_comm b (a + eps), ← Nat.mul_assoc]

-- Теорема 2: Алгебраическое семейство островов при a = 1.
theorem island_infinite_family_a1 (eps k : Nat) (heps : 1 ≤ eps) :
    assocIslandEq eps 1 ((eps + 3) * k + 1) (2 * (eps + 1) * k + 1) := by
  unfold assocIslandEq
  simp only [Nat.mul_one, Nat.one_mul, Nat.mul_add, Nat.add_mul]
  simp only [Nat.mul_assoc]
  have h1 : k * eps = eps * k := Nat.mul_comm k eps
  have h2 : k * 2 = 2 * k := Nat.mul_comm k 2
  have h3 : eps * (2 * k) = 2 * (eps * k) := by
    rw [← Nat.mul_assoc, Nat.mul_comm eps 2, Nat.mul_assoc]
  rw [h1, h2, h3]
  omega

-- Теорема 3: Бесконечность строгих ассоциативных островов (1 < b_k < c_k) при eps >= 2.
theorem strict_island_infinite_family_a1 (eps k : Nat) (heps : 2 ≤ eps) (hk : 1 ≤ k) :
    let b := (eps + 3) * k + 1
    let c := 2 * (eps + 1) * k + 1
    1 < b ∧ b < c ∧ op eps (op eps 1 b) c = op eps 1 (op eps b c) := by
  intro b c
  have heps1 : 1 ≤ eps := by omega
  have hb_gt : 1 < b := by
    dsimp [b]
    have h4 : 4 ≤ eps + 3 := by omega
    have hprod : 4 * 1 ≤ (eps + 3) * k := Nat.mul_le_mul h4 hk
    omega
  have hbc_lt : b < c := by
    dsimp [b, c]
    have h1 : eps + 3 < 2 * (eps + 1) := by
      have h2eps : 2 * (eps + 1) = eps + (eps + 2) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.two_mul, Nat.add_assoc]
      have h3 : 3 < eps + 2 := by omega
      rw [h2eps]
      exact Nat.add_lt_add_left h3 eps
    have hk_pos : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one hk
    have h2 : (eps + 3) * k < 2 * (eps + 1) * k := Nat.mul_lt_mul_of_pos_right h1 hk_pos
    exact Nat.add_lt_add_right h2 1
  have hab : 1 ≤ b := Nat.le_of_lt hb_gt
  have hbc : b ≤ c := Nat.le_of_lt hbc_lt
  have hc_le : c ≤ op eps 1 b := by
    rw [op_of_le hab]
    dsimp [b, c]
    simp only [Nat.one_mul, Nat.add_sub_cancel]
    have hl : 2 * (eps + 1) * k + 1 = 2 * (eps * k) + 2 * k + 1 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.mul_assoc]
    have hr : (eps + 3) * k + 1 + eps * ((eps + 3) * k) =
        eps * (eps * k) + 4 * (eps * k) + 3 * k + 1 := by
      simp only [Nat.add_mul, Nat.mul_add]
      have h_comm : eps * (3 * k) = 3 * (eps * k) := by
        rw [← Nat.mul_assoc, Nat.mul_comm eps 3, Nat.mul_assoc]
      rw [h_comm]
      omega
    rw [hl, hr]
    omega
  refine ⟨hb_gt, hbc_lt, ?_⟩
  exact (assoc_iff_island_of_le eps 1 b c heps1 hab hbc hc_le).mpr
    (island_infinite_family_a1 eps k heps1)

-- Теорема 4: Верификация строгого нетривиального острова (a=1, b=12, c=19) при eps = 8.
theorem example_island_eps8_1_12_19 :
    op 8 (op 8 1 12) 19 = op 8 1 (op 8 12 19) := by
  decide

-- Теорема 5: Верификация строгого острова (a=1, b=8, c=13) при eps = 11.
theorem example_island_eps11_1_8_13 :
    op 11 (op 11 1 8) 13 = op 11 1 (op 11 8 13) := by
  decide

end ShiftedMagma07e

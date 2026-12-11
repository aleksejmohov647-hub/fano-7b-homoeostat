/-
  ShiftedMagma_07h_RayTheorem.lean
  Автономный модуль 07h: Теорема о лучевой структуре ассоциативных островов
  с полной защитой от контрпримеров (условия a >= 1, eps >= 2, инвариантность
  конуса c <= a o_eps b при масштабировании шагов (u, w) -> (k * u, k * w))
  и прямым мостом к ассоциативности операции op.
  Без импортов, без Mathlib, без sorry, без предупреждений линтера.
-/

namespace ShiftedMagma07h

def op (eps a b : Nat) : Nat :=
  if a ≥ b then a * b + eps * (a - b) else a * b + eps * (b - a)

def assocIslandEq (eps a b c : Nat) : Prop :=
  c * (2 * a + eps + 1) + a * (eps - 1) = 2 * b * (a + eps)

def assocIslandDiffEq (eps a u w : Nat) : Prop :=
  (eps - 1) * u = (2 * a + eps + 1) * w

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

-- Мост 1: при eps >= 1 и a <= b <= c <= op eps a b ассоциативность равносильна assocIslandEq.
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

-- Вспомогательное алгебраическое тождество в Z для перехода от уравнения острова к разностному уравнению луча.
private theorem ray_island_int_identity (eps a u w : Int) :
    ((a + u + w) * (2 * a + eps + 1) + a * (eps - 1)) - (2 * (a + u) * (a + eps)) =
    (2 * a + eps + 1) * w - (eps - 1) * u := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg,
             Int.mul_one, Int.one_mul, Int.mul_assoc]
  have c1 : u * a = a * u := Int.mul_comm u a
  have c2 : u * eps = eps * u := Int.mul_comm u eps
  have c3 : w * a = a * w := Int.mul_comm w a
  have c4 : w * eps = eps * w := Int.mul_comm w eps
  have c5 : a * eps = eps * a := Int.mul_comm a eps
  have c6 : u * (2 * a) = 2 * (a * u) := by
    rw [Int.mul_comm u (2 * a), Int.mul_assoc]
  have c7 : w * (2 * a) = 2 * (a * w) := by
    rw [Int.mul_comm w (2 * a), Int.mul_assoc]
  have c8 : 2 * (u * a) = 2 * (a * u) := by rw [c1]
  have c9 : 2 * (u * eps) = 2 * (eps * u) := by rw [c2]
  rw [c1, c2, c3, c4, c5, c6, c7, c8, c9]
  repeat rw [two_mul_int]
  omega

-- Мост 2: разностное уравнение луча равносильно уравнению острова для b = a + u, c = a + u + w.
theorem diff_eq_iff_island (eps a u w : Nat) (heps : 1 ≤ eps) :
    assocIslandDiffEq eps a u w ↔ assocIslandEq eps a (a + u) (a + u + w) := by
  unfold assocIslandDiffEq assocIslandEq
  have hsub_eps : ((eps - 1 : Nat) : Int) = (eps : Int) - 1 := Int.ofNat_sub heps
  have h2 : ((2 : Nat) : Int) = 2 := rfl
  have h1 : ((1 : Nat) : Int) = 1 := rfl
  have h_id := ray_island_int_identity (eps : Int) (a : Int) (u : Int) (w : Int)
  have hcast_lhs :
      (((a + u + w) * (2 * a + eps + 1) + a * (eps - 1) : Nat) : Int) =
      ((a : Int) + (u : Int) + (w : Int)) * (2 * (a : Int) + (eps : Int) + 1) +
        (a : Int) * ((eps : Int) - 1) := by
    simp only [nat_cast_add, nat_cast_mul, hsub_eps, h2, h1]
  have hcast_rhs :
      ((2 * (a + u) * (a + eps) : Nat) : Int) =
      2 * ((a : Int) + (u : Int)) * ((a : Int) + (eps : Int)) := by
    simp only [nat_cast_add, nat_cast_mul, h2]
  have hcast_d1 :
      (((eps - 1) * u : Nat) : Int) = ((eps : Int) - 1) * (u : Int) := by
    simp only [nat_cast_mul, hsub_eps]
  have hcast_d2 :
      (((2 * a + eps + 1) * w : Nat) : Int) =
      (2 * (a : Int) + (eps : Int) + 1) * (w : Int) := by
    simp only [nat_cast_add, nat_cast_mul, h2, h1]
  constructor
  · intro hdiff
    apply ofNat_inj
    have hdiff_int : (((eps - 1) * u : Nat) : Int) = (((2 * a + eps + 1) * w : Nat) : Int) := by
      rw [hdiff]
    rw [hcast_d1, hcast_d2] at hdiff_int
    rw [hcast_lhs, hcast_rhs]
    omega
  · intro hisl
    apply ofNat_inj
    have hisl_int :
        (((a + u + w) * (2 * a + eps + 1) + a * (eps - 1) : Nat) : Int) =
        ((2 * (a + u) * (a + eps) : Nat) : Int) := by
      rw [hisl]
    rw [hcast_lhs, hcast_rhs] at hisl_int
    rw [hcast_d1, hcast_d2]
    omega

-- 1. Масштабирование луча: линейное уравнение приращений инвариантно относительно k.
theorem ray_diff_scale (eps a u w k : Nat) (h : assocIslandDiffEq eps a u w) :
    assocIslandDiffEq eps a (k * u) (k * w) := by
  unfold assocIslandDiffEq at h ⊢
  calc (eps - 1) * (k * u)
      = k * ((eps - 1) * u) := by rw [← Nat.mul_assoc, Nat.mul_comm (eps - 1) k, Nat.mul_assoc]
    _ = k * ((2 * a + eps + 1) * w) := by rw [h]
    _ = (2 * a + eps + 1) * (k * w) := by rw [← Nat.mul_assoc, Nat.mul_comm k (2 * a + eps + 1), Nat.mul_assoc]

-- 2. Жесткость шага на луче: при eps >= 2 и u >= 1 выполнено w < u.
theorem ray_step_strict_lt (eps a u w : Nat) (heps : 2 ≤ eps) (hu : 1 ≤ u)
    (h : assocIslandDiffEq eps a u w) :
    w < u := by
  unfold assocIslandDiffEq at h
  by_contra hge
  have hle : u ≤ w := by omega
  have h1 : (eps - 1) * u < (2 * a + eps + 1) * u :=
    Nat.mul_lt_mul_of_pos_right (by omega) hu
  have h2 : (2 * a + eps + 1) * u ≤ (2 * a + eps + 1) * w :=
    Nat.mul_le_mul_left (2 * a + eps + 1) hle
  omega

-- 3. Инвариантность конуса c_k <= a o_eps b_k вдоль всего луча (защита от контрпримеров).
theorem ray_cone_invariant (eps a u w k : Nat) (heps : 2 ≤ eps) (ha : 1 ≤ a)
    (hu : 1 ≤ u) (h : assocIslandDiffEq eps a u w) :
    a + k * u + k * w ≤ op eps a (a + k * u) := by
  have hw_lt_u : w < u := ray_step_strict_lt eps a u w heps hu h
  have hab : a ≤ a + k * u := Nat.le_add_right a (k * u)
  rw [op_of_le hab, Nat.add_sub_cancel_left a (k * u)]
  have hm1 : a * (a + k * u) = a * a + a * (k * u) := Nat.mul_add a a (k * u)
  rw [hm1]
  have ha_le_aa : a ≤ a * a := Nat.le_mul_of_pos_right a ha
  have hu_le_au : k * u ≤ a * (k * u) := Nat.le_mul_of_pos_left (k * u) ha
  have hw_le_u : k * w ≤ k * u := Nat.mul_le_mul_left k (Nat.le_of_lt hw_lt_u)
  have hu_le_epsu : k * u ≤ eps * (k * u) := Nat.le_mul_of_pos_left (k * u) (by omega)
  omega

-- 4. Канонический луч для произвольных (a, eps): u_0 = 2a + eps + 1, w_0 = eps - 1.
theorem canonical_ray_valid (eps a : Nat) :
    assocIslandDiffEq eps a (2 * a + eps + 1) (eps - 1) := by
  unfold assocIslandDiffEq
  exact Nat.mul_comm (eps - 1) (2 * a + eps + 1)

-- 5. Главная теорема о лучах ассоциативности: для любых a >= 1, eps >= 2, k >= 1
--    порождается бесконечный строгий луч (a < b_k < c_k) с полной ассоциативностью op.
theorem canonical_ray_assoc_family (eps a k : Nat) (heps : 2 ≤ eps) (ha : 1 ≤ a) (hk : 1 ≤ k) :
    let u := k * (2 * a + eps + 1)
    let w := k * (eps - 1)
    let b := a + u
    let c := a + u + w
    a < b ∧ b < c ∧ op eps (op eps a b) c = op eps a (op eps b c) := by
  intro u w b c
  have heps1 : 1 ≤ eps := by omega
  have hu0_pos : 0 < 2 * a + eps + 1 := by omega
  have hw0_pos : 0 < eps - 1 := by omega
  have hk_pos : 0 < k := by omega
  have hu_pos : 0 < u := Nat.mul_pos hk_pos hu0_pos
  have hw_pos : 0 < w := Nat.mul_pos hk_pos hw0_pos
  have hab_lt : a < b := by dsimp [b]; omega
  have hbc_lt : b < c := by dsimp [b, c]; omega
  have hab : a ≤ b := Nat.le_of_lt hab_lt
  have hbc : b ≤ c := Nat.le_of_lt hbc_lt
  have hdiff : assocIslandDiffEq eps a u w :=
    ray_diff_scale eps a (2 * a + eps + 1) (eps - 1) k (canonical_ray_valid eps a)
  have hisland : assocIslandEq eps a b c :=
    (diff_eq_iff_island eps a u w heps1).mp hdiff
  have hc_le : c ≤ op eps a b :=
    ray_cone_invariant eps a (2 * a + eps + 1) (eps - 1) k heps ha (by omega)
      (canonical_ray_valid eps a)
  refine ⟨hab_lt, hbc_lt, ?_⟩
  exact (assoc_iff_island_of_le eps a b c heps1 hab hbc hc_le).mpr hisland

-- 6. Вырождение при eps = 1 (почему условие eps >= 2 необходимо):
--    при eps = 1 на луче обязательно w = 0 (нет строгих островов).
theorem eps1_ray_degenerate (a u w : Nat) (h : assocIslandDiffEq 1 a u w) :
    w = 0 := by
  unfold assocIslandDiffEq at h
  simp only [Nat.sub_self, Nat.zero_mul] at h
  by_contra hne
  have hpos : 0 < (2 * a + 1 + 1) * w := Nat.mul_pos (by omega) (by omega)
  omega

end ShiftedMagma07h

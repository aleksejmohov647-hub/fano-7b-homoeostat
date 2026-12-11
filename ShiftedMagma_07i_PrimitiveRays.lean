/-
  ShiftedMagma_07i_PrimitiveRays.lean
  Автономный модуль 07i: Примитивные лучи через сокращение на gcd и полная
  характеризация всех ассоциативных островов в упорядоченном конусе a <= b <= c
  (включая спорадический остров (1, 8, 13) при eps = 11 и классификацию
  через делимость на примитивный направляющий вектор).
  Без импортов, без Mathlib, без sorry, без предупреждений линтера.
-/

namespace ShiftedMagma07i

def op (eps a b : Nat) : Nat :=
  if a ≥ b then a * b + eps * (a - b) else a * b + eps * (b - a)

def assocIslandEq (eps a b c : Nat) : Prop :=
  c * (2 * a + eps + 1) + a * (eps - 1) = 2 * b * (a + eps)

def assocIslandDiffEq (eps a u w : Nat) : Prop :=
  (eps - 1) * u = (2 * a + eps + 1) * w

/-- Примитивный направляющий вектор луча для пары (eps, a):
    u_prim = (2a + eps + 1) / d,  w_prim = (eps - 1) / d,
    где d = gcd(eps - 1, 2a + eps + 1). -/
def primU (eps a : Nat) : Nat :=
  (2 * a + eps + 1) / Nat.gcd (eps - 1) (2 * a + eps + 1)

def primW (eps a : Nat) : Nat :=
  (eps - 1) / Nat.gcd (eps - 1) (2 * a + eps + 1)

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

private theorem ray_island_int_identity (eps a u w : Int) :
    ((a + u + w) * (2 * a + eps + 1) + a * (eps - 1)) - (2 * (a + u) * (a + eps)) =
    (2 * a + eps + 1) * w - (eps - 1) * u := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg,
             Int.mul_one, Int.one_mul, Int.mul_assoc]
  have c1 : u * a = a * u := Int.mul_comm u a
  have c2 : u * eps = eps * u := Int.mul_comm u eps
  have c4 : w * eps = eps * w := Int.mul_comm w eps
  have c5 : a * eps = eps * a := Int.mul_comm a eps
  have c6 : a * (2 * a) = 2 * (a * a) := by
    rw [← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc]
  have c7 : u * (2 * a) = 2 * (a * u) := by
    rw [Int.mul_comm u (2 * a), Int.mul_assoc]
  have c8 : w * (2 * a) = 2 * (a * w) := by
    rw [Int.mul_comm w (2 * a), Int.mul_assoc]
  rw [c1, c2, c4, c5, c6, c7, c8]
  repeat rw [two_mul_int]
  omega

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

-- 1. Сокращение разностного уравнения на общий делитель d >= 1:
--    если (d * u, d * w) удовлетворяет уравнению, то и (u, w) удовлетворяет ему.
theorem diff_eq_cancel_left (eps a d u w : Nat) (hd : 0 < d)
    (h : assocIslandDiffEq eps a (d * u) (d * w)) :
    assocIslandDiffEq eps a u w := by
  unfold assocIslandDiffEq at h ⊢
  have hl : (eps - 1) * (d * u) = d * ((eps - 1) * u) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (eps - 1) d, Nat.mul_assoc]
  have hr : (2 * a + eps + 1) * (d * w) = d * ((2 * a + eps + 1) * w) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (2 * a + eps + 1) d, Nat.mul_assoc]
  rw [hl, hr] at h
  exact Nat.eq_of_mul_eq_mul_left hd h

-- 2. Валидность примитивного луча (primU, primW) через деление на gcd.
theorem primitive_ray_valid (eps a : Nat) :
    assocIslandDiffEq eps a (primU eps a) (primW eps a) := by
  let d := Nat.gcd (eps - 1) (2 * a + eps + 1)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right (eps - 1) (by omega)
  have hd_dvd1 : d ∣ eps - 1 := Nat.gcd_dvd_left (eps - 1) (2 * a + eps + 1)
  have hd_dvd2 : d ∣ 2 * a + eps + 1 := Nat.gcd_dvd_right (eps - 1) (2 * a + eps + 1)
  apply diff_eq_cancel_left eps a d (primU eps a) (primW eps a) hd_pos
  unfold assocIslandDiffEq primU primW
  have h1 : d * ((2 * a + eps + 1) / d) = 2 * a + eps + 1 := Nat.mul_div_cancel' hd_dvd2
  have h2 : d * ((eps - 1) / d) = eps - 1 := Nat.mul_div_cancel' hd_dvd1
  rw [h1, h2]
  exact Nat.mul_comm (eps - 1) (2 * a + eps + 1)

-- 3. Взаимная простота координат примитивного луча: gcd(primW, primU) = 1
--    (автономное доказательство на чистом ядре Lean 4 через Nat.dvd_gcd).
theorem primitive_ray_coprime (eps a : Nat) :
    Nat.gcd (primW eps a) (primU eps a) = 1 := by
  let d := Nat.gcd (eps - 1) (2 * a + eps + 1)
  let g := Nat.gcd (primW eps a) (primU eps a)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right (eps - 1) (by omega)
  have hd_dvd1 : d ∣ eps - 1 := Nat.gcd_dvd_left (eps - 1) (2 * a + eps + 1)
  have hd_dvd2 : d ∣ 2 * a + eps + 1 := Nat.gcd_dvd_right (eps - 1) (2 * a + eps + 1)
  have h1 : d * primU eps a = 2 * a + eps + 1 := Nat.mul_div_cancel' hd_dvd2
  have h2 : d * primW eps a = eps - 1 := Nat.mul_div_cancel' hd_dvd1
  have hg_dvd_w : g ∣ primW eps a := Nat.gcd_dvd_left (primW eps a) (primU eps a)
  have hg_dvd_u : g ∣ primU eps a := Nat.gcd_dvd_right (primW eps a) (primU eps a)
  have hdg_dvd1 : d * g ∣ eps - 1 := by
    rcases hg_dvd_w with ⟨kw, hkw⟩
    refine ⟨kw, ?_⟩
    rw [← h2, hkw, Nat.mul_assoc]
  have hdg_dvd2 : d * g ∣ 2 * a + eps + 1 := by
    rcases hg_dvd_u with ⟨ku, hku⟩
    refine ⟨ku, ?_⟩
    rw [← h1, hku, Nat.mul_assoc]
  have hdg_dvd_d : d * g ∣ d := Nat.dvd_gcd hdg_dvd1 hdg_dvd2
  rcases hdg_dvd_d with ⟨m, hm⟩
  have hm1 : d * (g * m) = d * 1 := by
    calc d * (g * m) = (d * g) * m := (Nat.mul_assoc d g m).symm
      _ = d := hm.symm
      _ = d * 1 := (Nat.mul_one d).symm
  have hgm1 : g * m = 1 := Nat.eq_of_mul_eq_mul_left hd_pos hm1
  exact Nat.eq_one_of_mul_eq_one_right hgm1

-- 4. ПОЛНАЯ КЛАССИФИКАЦИЯ РЕШЕНИЙ ДИОФАНТОВА УРАВНЕНИЯ ОСТРОВА:
--    пара шагов (u, w) является решением assocIslandDiffEq eps a u w
--    тогда и только тогда, когда существует k >= 0 такое, что u = k * primU и w = k * primW.
theorem diff_eq_iff_multiple_of_primitive (eps a u w : Nat) :
    assocIslandDiffEq eps a u w ↔ ∃ k : Nat, u = k * primU eps a ∧ w = k * primW eps a := by
  constructor
  · intro h
    let d := Nat.gcd (eps - 1) (2 * a + eps + 1)
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right (eps - 1) (by omega)
    have hd_dvd1 : d ∣ eps - 1 := Nat.gcd_dvd_left (eps - 1) (2 * a + eps + 1)
    have hd_dvd2 : d ∣ 2 * a + eps + 1 := Nat.gcd_dvd_right (eps - 1) (2 * a + eps + 1)
    have h1 : d * primU eps a = 2 * a + eps + 1 := Nat.mul_div_cancel' hd_dvd2
    have h2 : d * primW eps a = eps - 1 := Nat.mul_div_cancel' hd_dvd1
    unfold assocIslandDiffEq at h
    rw [← h1, ← h2] at h
    have hl : d * primW eps a * u = d * (primW eps a * u) := Nat.mul_assoc d (primW eps a) u
    have hr : d * primU eps a * w = d * (primU eps a * w) := Nat.mul_assoc d (primU eps a) w
    rw [hl, hr] at h
    have hprim : primW eps a * u = primU eps a * w := Nat.eq_of_mul_eq_mul_left hd_pos h
    have hcop : Nat.Coprime (primU eps a) (primW eps a) := by
      unfold Nat.Coprime
      rw [Nat.gcd_comm]
      exact primitive_ray_coprime eps a
    have hdvd_u : primU eps a ∣ u := by
      have hdvd_prod : primU eps a ∣ primW eps a * u := ⟨w, hprim⟩
      exact Nat.Coprime.dvd_of_dvd_mul_left hcop hdvd_prod
    rcases hdvd_u with ⟨k, hk⟩
    refine ⟨k, ?_, ?_⟩
    · rw [hk, Nat.mul_comm]
    · have hu_pos : 0 < primU eps a := by
        have hge : 1 ≤ primU eps a := by
          unfold primU
          exact Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd2) hd_pos
        omega
      rw [hk] at hprim
      have hprim' : primU eps a * (primW eps a * k) = primU eps a * w := by
        calc primU eps a * (primW eps a * k)
            = primW eps a * (primU eps a * k) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (primU eps a) (primW eps a), Nat.mul_assoc]
          _ = primU eps a * w := hprim
      have hw_eq : primW eps a * k = w := Nat.eq_of_mul_eq_mul_left hu_pos hprim'
      rw [← hw_eq, Nat.mul_comm]
  · rintro ⟨k, rfl, rfl⟩
    have hbase := primitive_ray_valid eps a
    unfold assocIslandDiffEq at hbase ⊢
    calc (eps - 1) * (k * primU eps a)
        = k * ((eps - 1) * primU eps a) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (eps - 1) k, Nat.mul_assoc]
      _ = k * ((2 * a + eps + 1) * primW eps a) := by rw [hbase]
      _ = (2 * a + eps + 1) * (k * primW eps a) := by
          rw [← Nat.mul_assoc, Nat.mul_comm k (2 * a + eps + 1), Nat.mul_assoc]

-- 5. Жесткость примитивного шага: при eps >= 2 выполнено 1 <= primW < primU.
theorem primitive_ray_bounds (eps a : Nat) (heps : 2 ≤ eps) :
    1 ≤ primW eps a ∧ primW eps a < primU eps a := by
  let d := Nat.gcd (eps - 1) (2 * a + eps + 1)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right (eps - 1) (by omega)
  have hd_dvd1 : d ∣ eps - 1 := Nat.gcd_dvd_left (eps - 1) (2 * a + eps + 1)
  have hd_dvd2 : d ∣ 2 * a + eps + 1 := Nat.gcd_dvd_right (eps - 1) (2 * a + eps + 1)
  have h1 : d * primU eps a = 2 * a + eps + 1 := Nat.mul_div_cancel' hd_dvd2
  have h2 : d * primW eps a = eps - 1 := Nat.mul_div_cancel' hd_dvd1
  constructor
  · unfold primW
    exact Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd1) hd_pos
  · by_cases hlt : primW eps a < primU eps a
    · exact hlt
    · have hge : primU eps a ≤ primW eps a := by omega
      have hmul : d * primU eps a ≤ d * primW eps a := Nat.mul_le_mul_left d hge
      omega

-- 6. Главная теорема о полном примитивном луче ассоциативности:
--    для любых a >= 1, eps >= 2 и k >= 1 точка (a, a + k * primU, a + k * primU + k * primW)
--    образует строгий ассоциативный остров (включая минимальный k = 1).
theorem primitive_ray_full_assoc (eps a k : Nat) (heps : 2 ≤ eps) (ha : 1 ≤ a) (hk : 1 ≤ k) :
    let u := k * primU eps a
    let w := k * primW eps a
    let b := a + u
    let c := a + u + w
    a < b ∧ b < c ∧ op eps (op eps a b) c = op eps a (op eps b c) := by
  intro u w b c
  have heps1 : 1 ≤ eps := by omega
  rcases primitive_ray_bounds eps a heps with ⟨hw0_ge1, hw0_lt_u0⟩
  have hk_pos : 0 < k := by omega
  have hu0_pos : 0 < primU eps a := by omega
  have hw0_pos : 0 < primW eps a := by omega
  have hu_pos : 0 < u := Nat.mul_pos hk_pos hu0_pos
  have hw_pos : 0 < w := Nat.mul_pos hk_pos hw0_pos
  have hab_lt : a < b := by dsimp [b]; omega
  have hbc_lt : b < c := by dsimp [b, c]; omega
  have hab : a ≤ b := Nat.le_of_lt hab_lt
  have hbc : b ≤ c := Nat.le_of_lt hbc_lt
  have hdiff : assocIslandDiffEq eps a u w :=
    (diff_eq_iff_multiple_of_primitive eps a u w).mpr ⟨k, rfl, rfl⟩
  have hisland : assocIslandEq eps a b c :=
    (diff_eq_iff_island eps a u w heps1).mp hdiff
  have hc_le : c ≤ op eps a b := by
    dsimp [b, c]
    rw [op_of_le hab, Nat.add_sub_cancel_left a u]
    have hm1 : a * (a + u) = a * a + a * u := Nat.mul_add a a u
    rw [hm1]
    have ha_le_aa : a ≤ a * a := Nat.le_mul_of_pos_right a ha
    have hu_le_au : u ≤ a * u := Nat.le_mul_of_pos_left u ha
    have hw_le_u : w ≤ u := Nat.mul_le_mul_left k (Nat.le_of_lt hw0_lt_u0)
    have hu_le_epsu : u ≤ eps * u := Nat.le_mul_of_pos_left u (by omega)
    omega
  refine ⟨hab_lt, hbc_lt, ?_⟩
  exact (assoc_iff_island_of_le eps a b c heps1 hab hbc hc_le).mpr hisland

-- 7. Вычислительное следствие: при eps = 11, a = 1 минимальный примитивный вектор
--    равен (primU, primW) = (7, 5), что при k = 1 порождает остров (1, 8, 13).
theorem prim_vector_eps11_a1 :
    primU 11 1 = 7 ∧ primW 11 1 = 5 := by
  decide

end ShiftedMagma07i

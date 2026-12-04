set_option maxHeartbeats 2000000

namespace Level0_Difference
def saturationDim : Nat := 3
def derivedFrictionQuantum : Nat := 2
end Level0_Difference

namespace Level3_ObserverArithmetic
open Level0_Difference
def absDiff (a b : Nat) : Nat := if a ≥ b then a - b else b - a
def mulSym (eps a b : Nat) : Nat := a * b + eps * absDiff a b
def obsMul (a b : Nat) : Nat := mulSym derivedFrictionQuantum a b

theorem mulSym_of_ge (eps x y : Nat) (h : x ≥ y) :
    mulSym eps x y = x * y + eps * (x - y) := by
  unfold mulSym absDiff
  simp [h]

theorem mulSym_of_le (eps x y : Nat) (h : y ≥ x) :
    mulSym eps x y = x * y + eps * (y - x) := by
  unfold mulSym absDiff
  by_cases hxy : x ≥ y
  · have : x = y := by omega
    subst this
    simp [Nat.sub_self]
  · simp [hxy]

theorem mulSym_comm (eps a b : Nat) : mulSym eps a b = mulSym eps b a := by
  unfold mulSym absDiff
  by_cases h1 : a ≥ b <;> by_cases h2 : b ≥ a
  · have : a = b := by omega
    subst this; rfl
  · simp [h1, h2, Nat.mul_comm]
  · simp [h1, h2, Nat.mul_comm]
  · omega

theorem obsMul_comm (a b : Nat) : obsMul a b = obsMul b a :=
  mulSym_comm derivedFrictionQuantum a b
end Level3_ObserverArithmetic

namespace Level19_AssociativeInvarianceAndBracketShift
open Level0_Difference Level3_ObserverArithmetic

def assocDefectSym (eps a b c : Nat) : Nat :=
  absDiff (mulSym eps (mulSym eps a b) c) (mulSym eps a (mulSym eps b c))

def obsAssocDefect (a b c : Nat) : Nat :=
  assocDefectSym derivedFrictionQuantum a b c
end Level19_AssociativeInvarianceAndBracketShift

namespace Level21_1_CompleteAssociatorClassification

open Level0_Difference Level3_ObserverArithmetic Level19_AssociativeInvarianceAndBracketShift

theorem general_cone_associator_identity (eps a b c : Nat)
    (heps : eps ≥ 1) (hc : c ≥ 1) (hab : a ≥ b) (hbc : b ≥ c) (hcone : mulSym eps b c ≥ a) :
    mulSym eps (mulSym eps a b) c + eps * ((eps - 1) * (b - c)) =
    mulSym eps a (mulSym eps b c) + eps * ((a - b) * (2 * c + eps + 1)) := by
  have h1 : mulSym eps a b = a * b + eps * (a - b) := mulSym_of_ge eps a b hab
  have h2 : mulSym eps b c = b * c + eps * (b - c) := mulSym_of_ge eps b c hbc
  have h_ab : a * b ≥ b := Nat.le_mul_of_pos_left b (by omega)
  have h3 : mulSym eps a b ≥ c := by rw [h1]; omega
  have h4 : mulSym eps (mulSym eps a b) c = mulSym eps a b * c + eps * (mulSym eps a b - c) :=
    mulSym_of_ge eps (mulSym eps a b) c h3
  have h5 : mulSym eps a (mulSym eps b c) = a * mulSym eps b c + eps * (mulSym eps b c - a) :=
    mulSym_of_le eps a (mulSym eps b c) hcone
  rw [h4, h5, h1, h2]
  have h_sub1 : a * b + eps * (a - b) ≥ c := by omega
  have h_sub2 : b * c + eps * (b - c) ≥ a := by rw [h2] at hcone; exact hcone
  have hm1 : eps * a * c ≥ eps * b * c := Nat.mul_le_mul_right c (Nat.mul_le_mul_left eps hab)
  have hm2 : eps * a * b ≥ eps * a * c := Nat.mul_le_mul_left (eps * a) hbc
  have hm3 : eps * a ≥ eps * b := Nat.mul_le_mul_left eps hab
  have hm4 : eps * b * c + eps * (eps * (b - c)) ≥ eps * a := by
    have : eps * (b * c + eps * (b - c)) ≥ eps * a := Nat.mul_le_mul_left eps h_sub2
    rw [Nat.mul_add, ← Nat.mul_assoc eps b c] at this
    exact this
  have e1 : eps * (a - b) * c = eps * a * c - eps * b * c := by rw [Nat.mul_sub, Nat.sub_mul]
  have e2 : eps * (a * b + eps * (a - b) - c) = eps * a * b + eps * (eps * (a - b)) - eps * c := by
    rw [Nat.mul_sub, Nat.mul_add, Nat.mul_assoc eps a b]
  have e3 : a * (eps * (b - c)) = eps * a * b - eps * a * c := by
    rw [Nat.mul_sub eps b c, Nat.mul_sub a (eps * b) (eps * c),
        Nat.mul_left_comm a eps b, Nat.mul_left_comm a eps c,
        ← Nat.mul_assoc eps a b, ← Nat.mul_assoc eps a c]
  have e4 : eps * (b * c + eps * (b - c) - a) = eps * b * c + eps * (eps * (b - c)) - eps * a := by
    rw [Nat.mul_sub, Nat.mul_add, Nat.mul_assoc eps b c]
  have e5 : eps * ((eps - 1) * (b - c)) + eps * (b - c) = eps * (eps * (b - c)) := by
    have h_inner : (eps - 1) * (b - c) + (b - c) = eps * (b - c) := by
      calc (eps - 1) * (b - c) + (b - c)
        _ = (eps - 1) * (b - c) + 1 * (b - c) := by rw [Nat.one_mul]
        _ = (eps - 1 + 1) * (b - c) := (Nat.add_mul _ _ _).symm
        _ = eps * (b - c) := by congr 1; omega
    rw [← Nat.mul_add, h_inner]
  have e6 : eps * ((a - b) * (2 * c + eps + 1)) =
      2 * (eps * a * c) - 2 * (eps * b * c) + eps * (eps * (a - b)) + eps * a - eps * b := by
    have h_dist : (a - b) * (2 * c + eps + 1) = (a - b) * (2 * c) + (a - b) * eps + (a - b) := by
      simp [Nat.mul_add]
    have t1 : eps * ((a - b) * (2 * c)) = 2 * (eps * a * c) - 2 * (eps * b * c) := by
      have ta : eps * (a * (2 * c)) = 2 * (eps * a * c) := by
        calc eps * (a * (2 * c)) = (eps * a) * (2 * c) := (Nat.mul_assoc _ _ _).symm
          _ = ((eps * a) * 2) * c := (Nat.mul_assoc _ _ _).symm
          _ = (2 * (eps * a)) * c := by rw [Nat.mul_comm (eps * a) 2]
          _ = 2 * (eps * a * c) := Nat.mul_assoc _ _ _
      have tb : eps * (b * (2 * c)) = 2 * (eps * b * c) := by
        calc eps * (b * (2 * c)) = (eps * b) * (2 * c) := (Nat.mul_assoc _ _ _).symm
          _ = ((eps * b) * 2) * c := (Nat.mul_assoc _ _ _).symm
          _ = (2 * (eps * b)) * c := by rw [Nat.mul_comm (eps * b) 2]
          _ = 2 * (eps * b * c) := Nat.mul_assoc _ _ _
      calc eps * ((a - b) * (2 * c))
        _ = eps * (a * (2 * c) - b * (2 * c)) := by rw [Nat.sub_mul]
        _ = eps * (a * (2 * c)) - eps * (b * (2 * c)) := by rw [Nat.mul_sub]
        _ = 2 * (eps * a * c) - 2 * (eps * b * c) := by rw [ta, tb]
    have t2 : eps * ((a - b) * eps) = eps * (eps * (a - b)) := by rw [Nat.mul_comm (a - b) eps]
    rw [h_dist, Nat.mul_add eps, Nat.mul_add eps, t1, t2, Nat.mul_sub eps a b]
    omega
  rw [Nat.add_mul (a * b) (eps * (a - b)) c, Nat.mul_add a (b * c) (eps * (b - c))]
  have e5' : eps * ((eps - 1) * (b - c)) + (eps * b - eps * c) = eps * (eps * (b - c)) := by rw [← Nat.mul_sub eps b c, e5]
  rw [← e5'] at e4 hm4
  rw [Nat.mul_assoc a b c, e1, e2, e3, e4, e6]
  have hm5 : eps * c ≤ eps * a * b := Nat.le_trans (by simpa using Nat.mul_le_mul_right c (Nat.mul_le_mul_left eps (by omega : 1 ≤ a))) hm2
  have hm6 : eps * b * c + eps * b * c ≤ eps * a * c + eps * a * c := Nat.add_le_add hm1 hm1
  have hm7 : eps * c ≤ eps * b := Nat.mul_le_mul_left eps hbc
  rw [Nat.two_mul (eps * a * c), Nat.two_mul (eps * b * c)]
  omega

theorem general_cone_zero_associator_iff (eps a b c : Nat)
    (heps : eps ≥ 1) (hc : c ≥ 1) (hab : a ≥ b) (hbc : b ≥ c) (hcone : mulSym eps b c ≥ a) :
    assocDefectSym eps a b c = 0 ↔ (a - b) * (2 * c + eps + 1) = (eps - 1) * (b - c) := by
  have hid := general_cone_associator_identity eps a b c heps hc hab hbc hcone
  unfold assocDefectSym absDiff
  constructor
  · intro hdef
    by_cases hge : mulSym eps (mulSym eps a b) c ≥ mulSym eps a (mulSym eps b c)
    · simp [hge] at hdef
      have heq : mulSym eps (mulSym eps a b) c = mulSym eps a (mulSym eps b c) := by omega
      have hmul : eps * ((eps - 1) * (b - c)) = eps * ((a - b) * (2 * c + eps + 1)) := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) hmul.symm
    · simp [hge] at hdef
      have heq : mulSym eps (mulSym eps a b) c = mulSym eps a (mulSym eps b c) := by omega
      have hmul : eps * ((eps - 1) * (b - c)) = eps * ((a - b) * (2 * c + eps + 1)) := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) hmul.symm
  · intro hdioph
    rw [hdioph] at hid
    have heq : mulSym eps (mulSym eps a b) c = mulSym eps a (mulSym eps b c) := by omega
    simp [heq]

theorem universal_resonance_family_all_eps (eps c k : Nat) (heps : eps ≥ 2) (hc : c ≥ 1) (_hk : k ≥ 1) :
    let b := c + (2 * c + eps + 1) * k
    let a := c + (2 * c + 2 * eps) * k
    assocDefectSym eps a b c = 0 := by
  intro b a
  have hab : a ≥ b := by
    dsimp [a, b]
    have : (2 * c + 2 * eps) * k ≥ (2 * c + eps + 1) * k := Nat.mul_le_mul_right k (by omega)
    omega
  have hbc : b ≥ c := by dsimp [b]; omega
  have hcone : mulSym eps b c ≥ a := by
    rw [mulSym_of_ge eps b c hbc]; dsimp [a, b]
    simp only [Nat.add_sub_cancel_left]
    have h_bc_ge : (c + (2 * c + eps + 1) * k) * c ≥ c + (2 * c + eps + 1) * k := Nat.le_mul_of_pos_right _ hc
    have h_eps_ge : eps * ((2 * c + eps + 1) * k) ≥ (2 * c + eps + 1) * k + (2 * c + eps + 1) * k := by rw [← Nat.two_mul]; exact Nat.mul_le_mul_right _ heps
    have h_diff : (2 * c + 2 * eps) * k ≤ (2 * c + eps + 1) * k + (2 * c + eps + 1) * k := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right k (by omega)
    omega
  rw [general_cone_zero_associator_iff eps a b c (by omega) hc hab hbc hcone]
  dsimp [a, b]
  have sub_ab : c + (2 * c + 2 * eps) * k - (c + (2 * c + eps + 1) * k) = (eps - 1) * k := by
    have : (2 * c + 2 * eps) * k = (2 * c + eps + 1) * k + (eps - 1) * k := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  have sub_bc : c + (2 * c + eps + 1) * k - c = (2 * c + eps + 1) * k := by omega
  rw [sub_ab, sub_bc]
  calc (eps - 1) * k * (2 * c + eps + 1)
    _ = (eps - 1) * (k * (2 * c + eps + 1)) := Nat.mul_assoc _ _ _
    _ = (eps - 1) * ((2 * c + eps + 1) * k) := by rw [Nat.mul_comm k]

theorem primitive_resonance_family_gcd (eps c d k : Nat)
    (heps : eps ≥ 2) (hc : c ≥ 1) (hd : d ≥ 1) (_hk : k ≥ 1)
    (hd1 : d ∣ (2 * c + eps + 1)) (hd2 : d ∣ (eps - 1)) :
    let q1 := (2 * c + eps + 1) / d
    let q2 := (eps - 1) / d
    let b := c + q1 * k
    let a := c + (q1 + q2) * k
    assocDefectSym eps a b c = 0 := by
  intro q1 q2 b a
  have hq1 : q1 * d = 2 * c + eps + 1 := Nat.div_mul_cancel hd1
  have hq2 : q2 * d = eps - 1 := Nat.div_mul_cancel hd2
  have hab : a ≥ b := by
    dsimp [a, b]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right k (Nat.le_add_right q1 q2)) c
  have hbc : b ≥ c := by dsimp [b]; omega
  have hcone : mulSym eps b c ≥ a := by
    rw [mulSym_of_ge eps b c hbc]; dsimp [a, b]
    simp only [Nat.add_sub_cancel_left]
    have h_bc_ge : (c + q1 * k) * c ≥ c + q1 * k := Nat.le_mul_of_pos_right _ hc
    have h_eps_ge : eps * (q1 * k) ≥ q1 * k + q1 * k := by
      rw [← Nat.two_mul]
      exact Nat.mul_le_mul_right _ heps
    have h_mul_le : q2 * d ≤ q1 * d := by rw [hq1, hq2]; omega
    have h_q2_le_q1 : q2 ≤ q1 := Nat.le_of_mul_le_mul_right h_mul_le hd
    have h_sum : (q1 + q2) * k ≤ q1 * k + q1 * k := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right k (Nat.add_le_add_left h_q2_le_q1 q1)
    omega

  rw [general_cone_zero_associator_iff eps a b c (by omega) hc hab hbc hcone]
  dsimp [a, b]
  have sub_ab : c + (q1 + q2) * k - (c + q1 * k) = q2 * k := by
    have : (q1 + q2) * k = q1 * k + q2 * k := Nat.add_mul q1 q2 k
    omega
  have sub_bc : c + q1 * k - c = q1 * k := by omega
  rw [sub_ab, sub_bc]
  calc (q2 * k) * (2 * c + eps + 1)
    _ = (q2 * k) * (q1 * d) := by rw [hq1]
    _ = q2 * (k * (q1 * d)) := Nat.mul_assoc _ _ _
    _ = q2 * ((q1 * d) * k) := by rw [Nat.mul_comm k (q1 * d)]
    _ = q2 * (d * (q1 * k)) := by rw [Nat.mul_comm q1 d, Nat.mul_assoc d q1 k]
    _ = (q2 * d) * (q1 * k) := (Nat.mul_assoc q2 d (q1 * k)).symm
    _ = (eps - 1) * (q1 * k) := by rw [hq2]

theorem out_of_cone_associator_identity (eps a b c : Nat)
    (heps : eps ≥ 1) (hc : c ≥ 1) (hab : a ≥ b) (hbc : b ≥ c) (hout : a ≥ mulSym eps b c) :
    mulSym eps (mulSym eps a b) c + eps * ((eps + 1) * (b - c)) =
    mulSym eps a (mulSym eps b c) + eps * ((a - b) * (2 * c + eps - 1)) := by
  have h1 : mulSym eps a b = a * b + eps * (a - b) := mulSym_of_ge eps a b hab
  have h2 : mulSym eps b c = b * c + eps * (b - c) := mulSym_of_ge eps b c hbc
  have h_ab : a * b ≥ b := Nat.le_mul_of_pos_left b (by omega)
  have h3 : mulSym eps a b ≥ c := by rw [h1]; omega
  have h4 : mulSym eps (mulSym eps a b) c = mulSym eps a b * c + eps * (mulSym eps a b - c) :=
    mulSym_of_ge eps (mulSym eps a b) c h3
  have h5 : mulSym eps a (mulSym eps b c) = a * mulSym eps b c + eps * (a - mulSym eps b c) :=
    mulSym_of_ge eps a (mulSym eps b c) hout
  rw [h4, h5, h1, h2]
  have h_sub1 : a * b + eps * (a - b) ≥ c := by omega
  have h_sub2 : a ≥ b * c + eps * (b - c) := by rw [h2] at hout; exact hout
  have hm1 : eps * a * c ≥ eps * b * c := Nat.mul_le_mul_right c (Nat.mul_le_mul_left eps hab)
  have hm2 : eps * a * b ≥ eps * a * c := Nat.mul_le_mul_left (eps * a) hbc
  have hm3 : eps * a ≥ eps * b := Nat.mul_le_mul_left eps hab
  have hm4 : eps * a ≥ eps * b * c + eps * (eps * (b - c)) := by
    have : eps * a ≥ eps * (b * c + eps * (b - c)) := Nat.mul_le_mul_left eps h_sub2
    rw [Nat.mul_add, ← Nat.mul_assoc eps b c] at this
    exact this
  have e1 : eps * (a - b) * c = eps * a * c - eps * b * c := by rw [Nat.mul_sub, Nat.sub_mul]
  have e2 : eps * (a * b + eps * (a - b) - c) = eps * a * b + eps * (eps * (a - b)) - eps * c := by
    rw [Nat.mul_sub, Nat.mul_add, Nat.mul_assoc eps a b]
  have e3 : a * (eps * (b - c)) = eps * a * b - eps * a * c := by
    rw [Nat.mul_sub eps b c, Nat.mul_sub a (eps * b) (eps * c),
        Nat.mul_left_comm a eps b, Nat.mul_left_comm a eps c,
        ← Nat.mul_assoc eps a b, ← Nat.mul_assoc eps a c]
  have e4 : eps * (a - (b * c + eps * (b - c))) = eps * a - (eps * b * c + eps * (eps * (b - c))) := by
    rw [Nat.mul_sub, Nat.mul_add, Nat.mul_assoc eps b c]
  have e5 : eps * ((eps + 1) * (b - c)) = eps * (eps * (b - c)) + (eps * b - eps * c) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_sub eps b c]
  have e6 : eps * ((a - b) * (2 * c + eps - 1)) =
      (eps * a * c + eps * a * c) - (eps * b * c + eps * b * c) + eps * (eps * (a - b)) - (eps * a - eps * b) := by
    have h_dist : (a - b) * (2 * c + eps - 1) = (a - b) * (2 * c + eps) - (a - b) := by
      rw [Nat.mul_sub, Nat.mul_one]
    have h_ge1 : (a - b) * (2 * c + eps) ≥ a - b := Nat.le_mul_of_pos_right (a - b) (by omega)
    have t1 : eps * ((a - b) * (2 * c)) = (eps * a * c + eps * a * c) - (eps * b * c + eps * b * c) := by
      rw [← Nat.two_mul (eps * a * c), ← Nat.two_mul (eps * b * c)]
      have ta : eps * (a * (2 * c)) = 2 * (eps * a * c) := by
        calc eps * (a * (2 * c)) = (eps * a) * (2 * c) := (Nat.mul_assoc _ _ _).symm
          _ = ((eps * a) * 2) * c := (Nat.mul_assoc _ _ _).symm
          _ = (2 * (eps * a)) * c := by rw [Nat.mul_comm (eps * a) 2]
          _ = 2 * (eps * a * c) := Nat.mul_assoc _ _ _
      have tb : eps * (b * (2 * c)) = 2 * (eps * b * c) := by
        calc eps * (b * (2 * c)) = (eps * b) * (2 * c) := (Nat.mul_assoc _ _ _).symm
          _ = ((eps * b) * 2) * c := (Nat.mul_assoc _ _ _).symm
          _ = (2 * (eps * b)) * c := by rw [Nat.mul_comm (eps * b) 2]
          _ = 2 * (eps * b * c) := Nat.mul_assoc _ _ _
      calc eps * ((a - b) * (2 * c))
        _ = eps * (a * (2 * c) - b * (2 * c)) := by rw [Nat.sub_mul]
        _ = eps * (a * (2 * c)) - eps * (b * (2 * c)) := by rw [Nat.mul_sub]
        _ = 2 * (eps * a * c) - 2 * (eps * b * c) := by rw [ta, tb]
    have t2 : eps * ((a - b) * eps) = eps * (eps * (a - b)) := by rw [Nat.mul_comm (a - b) eps]
    rw [h_dist, Nat.mul_sub, Nat.mul_add (a - b), Nat.mul_add eps, t1, t2, Nat.mul_sub eps a b]
  rw [Nat.add_mul (a * b) (eps * (a - b)) c, Nat.mul_add a (b * c) (eps * (b - c))]
  rw [Nat.mul_assoc a b c, e1, e2, e3, e4, e5, e6]
  have hm5 : eps * c ≤ eps * a * b := Nat.le_trans (by simpa using Nat.mul_le_mul_right c (Nat.mul_le_mul_left eps (by omega : 1 ≤ a))) hm2
  have hm6 : eps * b * c + eps * b * c ≤ eps * a * c + eps * a * c := Nat.add_le_add hm1 hm1
  have hm7 : eps * c ≤ eps * b := Nat.mul_le_mul_left eps hbc
  have hm8 : eps * a - eps * b ≤ (eps * a * c + eps * a * c) - (eps * b * c + eps * b * c) + eps * (eps * (a - b)) := by
    have h_ab_ac : eps * a - eps * b ≤ eps * a * c - eps * b * c := by
      have : (eps * a - eps * b) * 1 ≤ (eps * a - eps * b) * c := Nat.mul_le_mul_left _ hc
      simpa [Nat.sub_mul] using this
    omega
  have h_sub_eps1 : eps * c ≤ eps * a * b + eps * (eps * (a - b)) := Nat.le_add_right_of_le hm5
  have h_sub_eps2 : eps * b * c + eps * (eps * (b - c)) ≤ eps * a := hm4
  have h_dbl : (eps * a * c + eps * a * c) - (eps * b * c + eps * b * c) =
    (eps * a * c - eps * b * c) + (eps * a * c - eps * b * c) := by omega
  rw [h_dbl]
  generalize hx1 : a * (b * c) = x1
  generalize hx2 : eps * a * c = x2
  generalize hx3 : eps * b * c = x3
  generalize hx4 : eps * a * b = x4
  generalize hx5 : eps * (eps * (a - b)) = x5
  generalize hx6 : eps * (eps * (b - c)) = x6
  generalize hx7 : eps * c = x7
  generalize hx8 : eps * b = x8
  generalize hx9 : eps * a = x9
  have hx_ge1 : x2 ≥ x3 := by rw [← hx2, ← hx3]; exact hm1
  have hx_ge2 : x4 ≥ x2 := by rw [← hx4, ← hx2]; exact hm2
  have hx_ge3 : x9 ≥ x8 := by rw [← hx9, ← hx8]; exact hm3
  have hx_ge4 : x9 ≥ x3 + x6 := by rw [← hx9, ← hx3, ← hx6]; exact hm4
  have hx_ge5 : x4 ≥ x7 := by rw [← hx4, ← hx7]; exact hm5
  have hx_ge6 : x8 ≥ x7 := by rw [← hx8, ← hx7]; exact hm7
  have hx_ge7 : x9 - x8 ≤ (x2 - x3) + (x2 - x3) + x5 := by
    rw [← hx9, ← hx8, ← hx2, ← hx3, ← hx5, ← h_dbl]; exact hm8
  
  have hx_ge8 : x2 - x3 + (x2 - x3) + x5 ≥ x9 - x8 := hx_ge7
  rw [← Nat.add_sub_assoc hx_ge6 x6, ← Nat.add_sub_assoc hx_ge8 _]
  have hu : x4 + x5 - x7 + x7 = x4 + x5 := Nat.sub_add_cancel (Nat.le_add_right_of_le hx_ge5)
  have hv : x6 + x8 - x7 + x7 = x6 + x8 := Nat.sub_add_cancel (Nat.le_add_left_of_le hx_ge6)
  have ht : (x1 + (x4 - x2) + (x9 - (x3 + x6)) + (x2 - x3 + (x2 - x3) + x5) - (x9 - x8)) + (x9 - x8) =
      x1 + (x4 - x2) + (x9 - (x3 + x6)) + (x2 - x3 + (x2 - x3) + x5) :=
    Nat.sub_add_cancel (Nat.le_add_left_of_le hx_ge7)
  omega

 
theorem out_of_cone_no_nontrivial_assoc (eps a b c : Nat)
    (heps : eps ≥ 1) (hc : c ≥ 1) (hab : a ≥ b) (hbc : b ≥ c) (hout : a > mulSym eps b c) :
    assocDefectSym eps a b c > 0 := by
  have hid := out_of_cone_associator_identity eps a b c heps hc hab hbc (by omega)
  have h2 : mulSym eps b c = b * c + eps * (b - c) := mulSym_of_ge eps b c hbc
  have h_gt : (a - b) * (2 * c + eps - 1) > (b - c) * (eps + 1) := by
    have h_ab_pos : a - b ≥ 1 := by
      have : b * c ≥ b := Nat.le_mul_of_pos_right b (by omega)
      rw [h2] at hout; omega
    by_cases hbc_eq : b = c
    · subst hbc_eq
      simp only [Nat.sub_self, Nat.zero_mul]
      exact Nat.mul_pos h_ab_pos (by omega)
    · have h_bc_pos : b - c ≥ 1 := by omega
      have h_a_bound : a - b ≥ b * c + eps * (b - c) - b := by
        rw [h2] at hout; omega
      have h_bc_prod : b * c ≥ b := Nat.le_mul_of_pos_right b (by omega)
      have h_eps_bc : eps * (b - c) ≥ b - c := by
        simpa using Nat.mul_le_mul_right (b - c) heps
      have h_ab_gt_bc : a - b > b - c := by omega
      have h1_le : (b - c) * (eps + 1) ≤ (b - c) * (2 * c + eps - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have h2_lt : (b - c) * (2 * c + eps - 1) < (a - b) * (2 * c + eps - 1) :=
        Nat.mul_lt_mul_of_pos_right h_ab_gt_bc (by omega)
      omega
  have h_eps_gt : eps * ((a - b) * (2 * c + eps - 1)) > eps * ((b - c) * (eps + 1)) :=
    Nat.mul_lt_mul_of_pos_left h_gt (by omega)
  have h_comm : eps * ((eps + 1) * (b - c)) = eps * ((b - c) * (eps + 1)) := by
    rw [Nat.mul_comm (eps + 1) (b - c)]
  rw [h_comm] at hid
  unfold assocDefectSym absDiff
  by_cases hge : mulSym eps (mulSym eps a b) c ≥ mulSym eps a (mulSym eps b c)
  · simp [hge]; omega
  · simp [hge]; omega

theorem obs_resonance_family_eps2 (c k : Nat) (hc : c ≥ 1) (hk : k ≥ 1) :
    let b := c + (2 * c + 3) * k
    let a := c + (2 * c + 4) * k
    obsAssocDefect a b c = 0 ∧ obsAssocDefect c b a = 0 := by
  intro b a
  have h1 : obsAssocDefect a b c = 0 :=
    universal_resonance_family_all_eps 2 c k (by omega) hc hk
  refine ⟨h1, ?_⟩
  unfold obsAssocDefect assocDefectSym derivedFrictionQuantum at h1 ⊢
  rw [mulSym_comm 2 c b, mulSym_comm 2 (mulSym 2 b c) a, mulSym_comm 2 b a, mulSym_comm 2 c (mulSym 2 a b)]
  have habs : ∀ x y, absDiff x y = absDiff y x := by intro x y; unfold absDiff; split <;> split <;> omega
  rw [habs]; exact h1

theorem multi_eps_concrete_certificate :
    (obsMul (obsMul 7 6) 1 = 130 ∧ obsMul 7 (obsMul 6 1) = 130 ∧ obsAssocDefect 1 6 7 = 0) ∧
    (obsMul (obsMul 10 9) 2 = 364 ∧ obsMul 10 (obsMul 9 2) = 364 ∧ obsAssocDefect 2 9 10 = 0) ∧
    (obsMul (obsMul 13 12) 3 = 784 ∧ obsMul 13 (obsMul 12 3) = 784 ∧ obsAssocDefect 3 12 13 = 0) ∧
    (obsMul (obsMul 13 11) 1 = 439 ∧ obsMul 13 (obsMul 11 1) = 439 ∧ obsAssocDefect 1 11 13 = 0) ∧
    (assocDefectSym 3 9 7 1 = 0 ∧ assocDefectSym 3 12 10 2 = 0 ∧ assocDefectSym 3 17 13 1 = 0) ∧
    (assocDefectSym 4 11 8 1 = 0 ∧ assocDefectSym 4 14 11 2 = 0 ∧ assocDefectSym 4 21 15 1 = 0) ∧
    (assocDefectSym 5 13 9 1 = 0 ∧ assocDefectSym 5 16 12 2 = 0 ∧ assocDefectSym 5 25 17 1 = 0) := by
  decide

end Level21_1_CompleteAssociatorClassification

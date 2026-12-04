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

theorem obsMul_comm (a b : Nat) : obsMul a b = obsMul b a := by
  unfold obsMul mulSym absDiff derivedFrictionQuantum
  by_cases h1 : a ≥ b <;> by_cases h2 : b ≥ a
  · have heq : a = b := by omega
    subst heq; rfl
  · simp [h1, h2, Nat.mul_comm]
  · simp [h1, h2, Nat.mul_comm]
  · omega
end Level3_ObserverArithmetic

namespace Level19_AssociativeInvarianceAndBracketShift
open Level0_Difference Level3_ObserverArithmetic

def obsAssocDefect (a b c : Nat) : Nat :=
  absDiff (obsMul (obsMul a b) c) (obsMul a (obsMul b c))
end Level19_AssociativeInvarianceAndBracketShift

namespace Level21_CompleteAssociatorClassification

open Level0_Difference Level3_ObserverArithmetic Level19_AssociativeInvarianceAndBracketShift

theorem regular_cone_associator_identity (a b c : Nat)
    (hb : b ≥ 2) (hab : a ≥ b) (hbc : b ≥ c) (hcone : obsMul b c ≥ a) :
    obsMul (obsMul a b) c + 2 * (b - c) * (a - 2) =
    obsMul a (obsMul b c) + 2 * (a - b) * (c + 2) := by
  have h1 : obsMul a b = a * b + 2 * (a - b) := by
    unfold obsMul mulSym absDiff derivedFrictionQuantum; simp [hab]
  have h2 : obsMul b c = b * c + 2 * (b - c) := by
    unfold obsMul mulSym absDiff derivedFrictionQuantum; simp [hbc]
  have hmul_ab : a * b ≥ 1 * 1 := Nat.mul_le_mul (by omega) (by omega)
  have h3 : obsMul a b ≥ c := by rw [h1]; omega
  have h4 : obsMul (obsMul a b) c = obsMul a b * c + 2 * (obsMul a b - c) := by
    unfold obsMul mulSym absDiff derivedFrictionQuantum; simp [h3]
  have h5 : obsMul a (obsMul b c) = a * obsMul b c + 2 * (obsMul b c - a) := by
    unfold obsMul mulSym absDiff derivedFrictionQuantum; simp [hcone]
  rw [h4, h5, h1, h2]
  have h_sub1 : a * b + 2 * (a - b) ≥ c := by omega
  have h_sub2 : b * c + 2 * (b - c) ≥ a := by rw [h2] at hcone; exact hcone
  have hc1 : 2 * (b - c) * (a - 2) + 4 * b + 2 * a * c = 2 * a * b + 4 * c := by
    simp only [Nat.mul_sub, Nat.sub_mul]
    have : 2 * b * a = 2 * a * b := by rw [Nat.mul_assoc, Nat.mul_comm b a, ← Nat.mul_assoc]
    have : 2 * c * a = 2 * a * c := by rw [Nat.mul_assoc, Nat.mul_comm c a, ← Nat.mul_assoc]
    omega
  have hc2 : 2 * (a - b) * (c + 2) + 2 * b * c + 4 * b = 2 * a * c + 4 * a := by
    simp only [Nat.mul_sub, Nat.sub_mul, Nat.mul_add]; omega
  have hc3 : a * (2 * (b - c)) = 2 * a * b - 2 * a * c := by
    rw [Nat.mul_sub, ← Nat.mul_assoc, Nat.mul_comm a 2, ← Nat.mul_assoc, Nat.mul_comm a 2]
  simp only [Nat.add_mul, Nat.mul_add, Nat.sub_mul, Nat.mul_sub]
  rw [Nat.mul_assoc a b c, hc3]
  omega

theorem regular_cone_zero_associator_iff (a b c : Nat)
    (hb : b ≥ 2) (hab : a ≥ b) (hbc : b ≥ c) (hcone : obsMul b c ≥ a) :
    obsAssocDefect a b c = 0 ↔ (a - b) * (c + 2) = (b - c) * (a - 2) := by
  have hid := regular_cone_associator_identity a b c hb hab hbc hcone
  unfold obsAssocDefect absDiff
  constructor
  · intro hdef
    by_cases hge : obsMul (obsMul a b) c ≥ obsMul a (obsMul b c) <;> simp [hge] at hdef <;> omega
  · intro hdioph
    have heq : obsMul (obsMul a b) c = obsMul a (obsMul b c) := by omega
    simp [heq]

theorem step_hyperbolic_balance (c u v : Nat) (hc : c ≥ 2) :
    u * (c + 2) = v * (c + v - 2) ↔
    ((c + v + u) - (c + v)) * (c + 2) = ((c + v) - c) * ((c + v + u) - 2) := by
  have hsub1 : (c + v + u) - (c + v) = u := by omega
  have hsub2 : (c + v) - c = v := by omega
  have hsub3 : c + v + u - 2 = c + v - 2 + u := by omega
  rw [hsub1, hsub2, hsub3, Nat.mul_add]
  constructor <;> intro h <;> omega

theorem two_parameter_universal_resonance_family (k s : Nat) (hk : k ≥ 1) (hs : s ≥ 1) :
    let c := s + 2
    let b := (s + 4) * k + s + 2
    let a := (s + 4) * (k * k) + (s + 4) * k + s + 2
    obsAssocDefect a b c = 0 := by
  intro c b a
  unfold obsAssocDefect obsMul mulSym absDiff derivedFrictionQuantum
  dsimp [a, b, c]
  have h1 : (s + 4) * (k * k) + (s + 4) * k + s + 2 ≥ (s + 4) * k + s + 2 := by omega
  have h2 : (s + 4) * k + s + 2 ≥ s + 2 := by omega
  simp only [h1, h2, ↓reduceIte]
  have sub1 : (s + 4) * (k * k) + (s + 4) * k + s + 2 - ((s + 4) * k + s + 2) = (s + 4) * (k * k) := by omega
  have sub2 : (s + 4) * k + s + 2 - (s + 2) = (s + 4) * k := by omega
  rw [sub1, sub2]
  have h3 : ((s + 4) * (k * k) + (s + 4) * k + s + 2) * ((s + 4) * k + s + 2) + 2 * ((s + 4) * (k * k)) ≥ s + 2 := by
    have : ((s + 4) * (k * k) + (s + 4) * k + s + 2) * ((s + 4) * k + s + 2) ≥ 1 * (s + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  simp only [h3, ↓reduceIte]
  have h_eq :
    (((s + 4) * (k * k) + (s + 4) * k + s + 2) * ((s + 4) * k + s + 2) + 2 * ((s + 4) * (k * k))) * (s + 2) +
    2 * ((((s + 4) * (k * k) + (s + 4) * k + s + 2) * ((s + 4) * k + s + 2) + 2 * ((s + 4) * (k * k))) - (s + 2)) =
    ((s + 4) * (k * k) + (s + 4) * k + s + 2) * (((s + 4) * k + s + 2) * (s + 2) + 2 * ((s + 4) * k)) +
    2 * (if ((s + 4) * k + s + 2) * (s + 2) + 2 * ((s + 4) * k) ≥ (s + 4) * (k * k) + (s + 4) * k + s + 2
         then ((s + 4) * k + s + 2) * (s + 2) + 2 * ((s + 4) * k) - ((s + 4) * (k * k) + (s + 4) * k + s + 2)
         else ((s + 4) * (k * k) + (s + 4) * k + s + 2) - (((s + 4) * k + s + 2) * (s + 2) + 2 * ((s + 4) * k))) := by
    split <;> simp only [Nat.add_mul, Nat.mul_add, Nat.sub_mul, Nat.mul_sub] <;>
    repeat (first | rw [Nat.mul_assoc] | rw [Nat.mul_comm _ (s + 4)] | rw [Nat.mul_comm _ (s + 2)] | rw [Nat.mul_comm _ k]) <;>
    omega
  rw [h_eq]
  simp

theorem dual_two_parameter_resonance_family (k s : Nat) (hk : k ≥ 1) (hs : s ≥ 1) :
    let c := s + 2
    let b := (s + 4) * k + s + 2
    let a := (s + 4) * (k * k) + (s + 4) * k + s + 2
    obsAssocDefect c b a = 0 := by
  intro c b a
  have hcone := two_parameter_universal_resonance_family k s hk hs
  dsimp only at hcone
  unfold obsAssocDefect at hcone ⊢
  rw [obsMul_comm c b, obsMul_comm (obsMul b c) a, obsMul_comm b a, obsMul_comm c (obsMul a b)]
  have habs : ∀ x y, absDiff x y = absDiff y x := by
    intro x y; unfold absDiff; split <;> split <;> omega
  rw [habs]
  exact hcone

theorem grid_resonance_concrete_certificate :
    (obsAssocDefect 13 8 3 = 0) ∧ (obsAssocDefect 3 8 13 = 0) ∧
    (obsAssocDefect 33 13 3 = 0) ∧ (obsAssocDefect 3 13 33 = 0) ∧
    (obsAssocDefect 16 10 4 = 0) ∧ (obsAssocDefect 4 10 16 = 0) := by
  decide

end Level21_CompleteAssociatorClassification

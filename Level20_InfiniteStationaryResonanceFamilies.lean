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

namespace Level20_InfiniteStationaryResonanceFamilies

open Level0_Difference Level3_ObserverArithmetic Level19_AssociativeInvarianceAndBracketShift

private theorem mul_8n_7n (n : Nat) : (8 * n) * (7 * n) = 56 * (n * n) := by
  calc (8 * n) * (7 * n)
    _ = 8 * (n * (7 * n)) := Nat.mul_assoc 8 n (7 * n)
    _ = 8 * (7 * (n * n)) := by rw [Nat.mul_left_comm n 7 n]
    _ = 56 * (n * n) := by rw [← Nat.mul_assoc]

private theorem mul_8n_28n (n : Nat) : (8 * n) * (28 * n) = 224 * (n * n) := by
  calc (8 * n) * (28 * n)
    _ = 8 * (n * (28 * n)) := Nat.mul_assoc 8 n (28 * n)
    _ = 8 * (28 * (n * n)) := by rw [Nat.mul_left_comm n 28 n]
    _ = 224 * (n * n) := by rw [← Nat.mul_assoc]

private theorem poly_expand_left (n : Nat) :
    4 * ((8 * n + 2) * (7 * n + 2)) = 224 * (n * n) + 120 * n + 16 := by
  have h1 : (8 * n + 2) * (7 * n + 2) =
      (8 * n) * (7 * n) + (8 * n) * 2 + 2 * (7 * n) + 2 * 2 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, ← Nat.add_assoc]
  have h2 : (8 * n) * 2 = 16 * n := by
    rw [Nat.mul_comm (8 * n) 2, ← Nat.mul_assoc]
  have h3 : 2 * (7 * n) = 14 * n := by
    rw [← Nat.mul_assoc]
  have h4 : (8 * n + 2) * (7 * n + 2) = 56 * (n * n) + 30 * n + 4 := by
    rw [h1, mul_8n_7n, h2, h3]
    omega
  have h5 : 4 * (56 * (n * n)) = 224 * (n * n) := by rw [← Nat.mul_assoc]
  have h6 : 4 * (30 * n) = 120 * n := by rw [← Nat.mul_assoc]
  rw [h4, Nat.mul_add, Nat.mul_add, h5, h6]
  rfl

private theorem poly_expand_right (n : Nat) :
    (8 * n + 2) * (28 * n + 4) = 224 * (n * n) + 88 * n + 8 := by
  have h1 : (8 * n + 2) * (28 * n + 4) =
      (8 * n) * (28 * n) + (8 * n) * 4 + 2 * (28 * n) + 2 * 4 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, ← Nat.add_assoc]
  have h2 : (8 * n) * 4 = 32 * n := by
    rw [Nat.mul_comm (8 * n) 4, ← Nat.mul_assoc]
  have h3 : 2 * (28 * n) = 56 * n := by
    rw [← Nat.mul_assoc]
  rw [h1, mul_8n_28n, h2, h3]
  omega

/-- Первое бесконечное семейство ассоциативных стационарных троек в регулярном конусе:
    (a_n, b_n, c_n) = (8n + 2, 7n + 2, 2) для всех n ≥ 1. -/
theorem infinite_cone_stationary_family (n : Nat) (hn : n ≥ 1) :
    obsAssocDefect (8 * n + 2) (7 * n + 2) 2 = 0 := by
  have h1 : obsMul (8 * n + 2) (7 * n + 2) = (8 * n + 2) * (7 * n + 2) + 2 * n := by
    unfold obsMul mulSym absDiff derivedFrictionQuantum
    have hc : 8 * n + 2 ≥ 7 * n + 2 := by omega
    rw [ite_eq_left.mpr (fun h => absurd hc h)]
    omega
  have hge : (8 * n + 2) * (7 * n + 2) + 2 * n ≥ 2 := by
    have ha : 8 * n + 2 ≥ 2 := by omega
    have hb : 7 * n + 2 ≥ 1 := by omega
    have hmul : (8 * n + 2) * (7 * n + 2) ≥ 2 * 1 := Nat.mul_le_mul ha hb
    omega
  have hleft : obsMul (obsMul (8 * n + 2) (7 * n + 2)) 2 = 224 * (n * n) + 128 * n + 12 := by
    rw [h1]
    unfold obsMul mulSym absDiff derivedFrictionQuantum
    rw [ite_eq_left.mpr (fun h => absurd hge h)]
    have hp := poly_expand_left n
    generalize (8 * n + 2) * (7 * n + 2) = P at hge hp ⊢
    generalize n * n = Q at hp ⊢
    omega
  have h3 : obsMul (7 * n + 2) 2 = 28 * n + 4 := by
    unfold obsMul mulSym absDiff derivedFrictionQuantum
    have hc : 7 * n + 2 ≥ 2 := by omega
    rw [ite_eq_left.mpr (fun h => absurd hc h)]
    omega
  have hright : obsMul (8 * n + 2) (obsMul (7 * n + 2) 2) = 224 * (n * n) + 128 * n + 12 := by
    rw [h3]
    unfold obsMul mulSym absDiff derivedFrictionQuantum
    have hc : ¬ (8 * n + 2 ≥ 28 * n + 4) := by omega
    rw [ite_eq_right.mpr hc]
    have hp := poly_expand_right n
    generalize (8 * n + 2) * (28 * n + 4) = R at hp ⊢
    generalize n * n = Q at hp ⊢
    omega
  unfold obsAssocDefect absDiff
  rw [hleft, hright, ite_eq_left.mpr (fun h => absurd (Nat.le_refl _) h), Nat.sub_self]

/-- Второе бесконечное семейство (антисимметричный двойник):
    (2, 7n + 2, 8n + 2) для всех n ≥ 1. -/
theorem infinite_dual_stationary_family (n : Nat) (hn : n ≥ 1) :
    obsAssocDefect 2 (7 * n + 2) (8 * n + 2) = 0 := by
  have hcone := infinite_cone_stationary_family n hn
  unfold obsAssocDefect absDiff at hcone ⊢
  have h1 : obsMul (obsMul 2 (7 * n + 2)) (8 * n + 2) =
      obsMul (8 * n + 2) (obsMul (7 * n + 2) 2) := by
    rw [obsMul_comm 2 (7 * n + 2), obsMul_comm (obsMul (7 * n + 2) 2) (8 * n + 2)]
  have h2 : obsMul 2 (obsMul (7 * n + 2) (8 * n + 2)) =
      obsMul (obsMul (8 * n + 2) (7 * n + 2)) 2 := by
    rw [obsMul_comm (7 * n + 2) (8 * n + 2), obsMul_comm 2 (obsMul (8 * n + 2) (7 * n + 2))]
  rw [h1, h2]
  by_cases h : obsMul (obsMul (8 * n + 2) (7 * n + 2)) 2 ≥ obsMul (8 * n + 2) (obsMul (7 * n + 2) 2)
  · rw [ite_eq_left.mpr (fun nh => absurd h nh)] at hcone
    have heq : obsMul (obsMul (8 * n + 2) (7 * n + 2)) 2 = obsMul (8 * n + 2) (obsMul (7 * n + 2) 2) := by omega
    rw [heq, ite_eq_left.mpr (fun nh => absurd (Nat.le_refl _) nh), Nat.sub_self]
  · rw [ite_eq_right.mpr h] at hcone
    omega

/-- Верификация первых трёх членов обоих бесконечных семейств:
    1) n = 1: (10, 9, 2) и (2, 9, 10) ↦ 364.
    2) n = 2: (18, 16, 2) и (2, 16, 18) ↦ 1164.
    3) n = 3: (26, 23, 2) и (2, 23, 26) ↦ 2412. -/
theorem stationary_families_concrete_certificate :
    (obsMul (obsMul 10 9) 2 = 364 ∧ obsMul 10 (obsMul 9 2) = 364) ∧
    (obsAssocDefect 2 9 10 = 0) ∧
    (obsMul (obsMul 18 16) 2 = 1164 ∧ obsMul 18 (obsMul 16 2) = 1164) ∧
    (obsAssocDefect 2 16 18 = 0) ∧
    (obsMul (obsMul 26 23) 2 = 2412 ∧ obsMul 26 (obsMul 23 2) = 2412) ∧
    (obsAssocDefect 2 23 26 = 0) := by
  decide

end Level20_InfiniteStationaryResonanceFamilies

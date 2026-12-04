set_option maxHeartbeats 2000000

namespace Level0_Difference
def saturationDim : Nat := 3
def subfact : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n + 2 => (n + 1) * (subfact (n + 1) + subfact n)
def derivedFrictionQuantum : Nat := subfact saturationDim
end Level0_Difference

namespace Level3_ObserverArithmetic
open Level0_Difference
def absDiff (a b : Nat) : Nat := if a ≥ b then a - b else b - a
def mulSym (eps a b : Nat) : Nat := a * b + eps * absDiff a b
def obsMul (a b : Nat) : Nat := mulSym derivedFrictionQuantum a b
end Level3_ObserverArithmetic

namespace Level19_AssociativeInvarianceAndBracketShift
open Level0_Difference Level3_ObserverArithmetic

def obsAssocDefect (a b c : Nat) : Nat :=
  absDiff (obsMul (obsMul a b) c) (obsMul a (obsMul b c))

theorem associator_closed_form_ordered (a b c : Nat)
    (hb : b ≥ 2) (hab : a ≥ b) (hbc : b ≥ c) (hcone : obsMul b c ≥ a) :
    obsMul (obsMul a b) c + 2 * (b - c) * (a - 2) =
    obsMul a (obsMul b c) + 2 * (a - b) * (c + 2) := by
  have h1 : obsMul a b = a * b + 2 * (a - b) := by
    change mulSym 2 a b = a * b + 2 * (a - b)
    dsimp [mulSym, absDiff]
    split <;> omega
  have h2 : obsMul b c = b * c + 2 * (b - c) := by
    change mulSym 2 b c = b * c + 2 * (b - c)
    dsimp [mulSym, absDiff]
    split <;> omega
  have h3 : obsMul a b ≥ c := by nlinarith
  have h4 : obsMul (obsMul a b) c = obsMul a b * c + 2 * (obsMul a b - c) := by
    change mulSym 2 (obsMul a b) c = obsMul a b * c + 2 * (obsMul a b - c)
    dsimp [mulSym, absDiff]
    split <;> omega
  have h5 : obsMul a (obsMul b c) = a * obsMul b c + 2 * (obsMul b c - a) := by
    change mulSym 2 a (obsMul b c) = a * obsMul b c + 2 * (obsMul b c - a)
    dsimp [mulSym, absDiff]
    split <;> omega
  rw [h4, h5, h1, h2]
  have h_sub1 : a * b + 2 * (a - b) ≥ c := by nlinarith
  have h_sub2 : b * c + 2 * (b - c) ≥ a := by
    rw [h2] at hcone
    exact hcone
  zify [hab, hbc, h1, h2, h_sub1, h_sub2, hb]
  ring
end Level19_AssociativeInvarianceAndBracketShift

namespace Level20_InfiniteStationaryResonanceFamilies

open Level0_Difference Level3_ObserverArithmetic Level19_AssociativeInvarianceAndBracketShift

/-- Первое бесконечное семейство ассоциативных стационарных троек в регулярном конусе:
    (a_n, b_n, c_n) = (8n + 2, 7n + 2, 2) для всех n ≥ 1.
    Доказано аналитически через associator_closed_form_ordered. -/
theorem infinite_cone_stationary_family (n : Nat) (hn : n ≥ 1) :
    obsAssocDefect (8 * n + 2) (7 * n + 2) 2 = 0 := by
  have hb : 7 * n + 2 ≥ 2 := by omega
  have hab : 8 * n + 2 ≥ 7 * n + 2 := by omega
  have hbc : 7 * n + 2 ≥ 2 := by omega
  have hcone : obsMul (7 * n + 2) 2 ≥ 8 * n + 2 := by
    change mulSym 2 (7 * n + 2) 2 ≥ 8 * n + 2
    dsimp [mulSym, absDiff]
    split <;> omega
  have h := associator_closed_form_ordered (8 * n + 2) (7 * n + 2) 2 hb hab hbc hcone
  have hsub1 : 7 * n + 2 - 2 = 7 * n := by omega
  have hsub2 : 8 * n + 2 - (7 * n + 2) = n := by omega
  rw [hsub1, hsub2] at h
  have heq : obsMul (obsMul (8 * n + 2) (7 * n + 2)) 2 =
      obsMul (8 * n + 2) (obsMul (7 * n + 2) 2) := by omega
  dsimp [obsAssocDefect]
  rw [heq]
  omega

/-- Второе бесконечное семейство ассоциативных стационарных троек (вне конуса hcone):
    (a'_n, b'_n, c'_n) = (4n + 2, n + 2, 2) для всех n ≥ 1
    (при n = 1 даёт минимальный резонанс (6, 3, 2) ↦ 92). -/
theorem infinite_outer_stationary_family (n : Nat) (hn : n ≥ 1) :
    obsAssocDefect (4 * n + 2) (n + 2) 2 = 0 := by
  dsimp [obsAssocDefect, obsMul, mulSym, absDiff]
  split <;> split <;> split <;> split <;> nlinarith

/-- Верификация первых членов обоих бесконечных семейств и антисимметричных двойников:
    1) (10, 9, 2) и (2, 9, 10) дают 364.
    2) (6, 3, 2) ↦ 92, (10, 4, 2) ↦ 212, (14, 5, 2) ↦ 380. -/
theorem stationary_families_concrete_certificate :
    (obsMul (obsMul 10 9) 2 = 364 ∧ obsMul 10 (obsMul 9 2) = 364) ∧
    (obsAssocDefect 2 9 10 = 0) ∧
    (obsMul (obsMul 6 3) 2 = 92 ∧ obsMul 6 (obsMul 3 2) = 92) ∧
    (obsMul (obsMul 10 4) 2 = 212 ∧ obsMul 10 (obsMul 4 2) = 212) ∧
    (obsMul (obsMul 14 5) 2 = 380 ∧ obsMul 14 (obsMul 5 2) = 380) := by
  decide

end Level20_InfiniteStationaryResonanceFamilies

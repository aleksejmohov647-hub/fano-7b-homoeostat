/-
  Модуль 3. Двухветвевая нижняя асимптотическая оценка функции распределения атомов `π_ε(N)`
  (согласовано с точной границей `p > 2 * ε + 1` из `ShiftedMagma_02_MagmaAtoms`).
-/

import ShiftedMagma_02_MagmaAtoms

namespace ShiftedMagma

def twoBranchHits (eps M : Nat) : Nat :=
  match M with
  | 0 => 0
  | k + 1 =>
    let hit1 := if decide (k + 1 ≥ 2 * eps + 2) && isPrimeBool (k + 1) then 1 else 0
    let hit2 := if ((k + 1) % 2 == 0) && decide ((k + 1) / 2 > 2 * eps + 1) && isPrimeBool ((k + 1) / 2) then 1 else 0
    twoBranchHits eps k + hit1 + hit2

theorem twoBranchHits_step_le_atoms (eps k : Nat) (heps : eps ≥ 2) :
    (if decide (k + 1 ≥ 2 * eps + 2) && isPrimeBool (k + 1) then 1 else 0) +
    (if ((k + 1) % 2 == 0) && decide ((k + 1) / 2 > 2 * eps + 1) && isPrimeBool ((k + 1) / 2) then 1 else 0) ≤
    (if isAtomBool eps (eps * eps + (k + 1)) then 1 else 0) := by
  by_cases h1 : decide (k + 1 ≥ 2 * eps + 2) && isPrimeBool (k + 1) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    rcases h1 with ⟨hk_ge, hp_true⟩
    have h_not_2 : (((k + 1) % 2 == 0) && decide ((k + 1) / 2 > 2 * eps + 1) && isPrimeBool ((k + 1) / 2)) = false := by
      by_cases hev : (k + 1) % 2 = 0
      · have hq_gt : (k + 1) / 2 ≥ 2 := by omega
        have heq_2q : k + 1 = 2 * ((k + 1) / 2) := by omega
        have hnotp := even_double_not_prime ((k + 1) / 2) hq_gt
        rw [← heq_2q] at hnotp
        simp [hnotp] at hp_true
      · have hbeq : ((k + 1) % 2 == 0) = false := beq_eq_false_iff_ne.mpr hev
        simp [hbeq]
    have hatom : IsAtom eps (eps * eps + (k + 1)) :=
      prime_shift_atom_theorem eps (k + 1) heps (isPrimeBool_sound _ hp_true) (by omega)
    have hatom_b : isAtomBool eps (eps * eps + (k + 1)) = true := isAtomBool_complete eps _ hatom
    simp [hk_ge, hp_true, h_not_2, hatom_b]
  · have h1_f : (decide (k + 1 ≥ 2 * eps + 2) && isPrimeBool (k + 1)) = false := by
      cases hb : (decide (k + 1 ≥ 2 * eps + 2) && isPrimeBool (k + 1)) <;> simp_all
    by_cases h2 : ((k + 1) % 2 == 0) && decide ((k + 1) / 2 > 2 * eps + 1) && isPrimeBool ((k + 1) / 2) = true
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
      rcases h2 with ⟨⟨hev, hq_gt⟩, hq_prime_b⟩
      have hk_eq : k + 1 = 2 * ((k + 1) / 2) := by omega
      have hq_prime := isPrimeBool_sound ((k + 1) / 2) hq_prime_b
      have hatom : IsAtom eps (eps * eps + 2 * ((k + 1) / 2)) :=
        even_shift_atom_paradox eps ((k + 1) / 2) heps hq_gt hq_prime.2
      rw [← hk_eq] at hatom
      have hatom_b : isAtomBool eps (eps * eps + (k + 1)) = true := isAtomBool_complete eps _ hatom
      simp [h1_f, hev, hq_gt, hq_prime_b, hatom_b]
    · have h2_f : (((k + 1) % 2 == 0) && decide ((k + 1) / 2 > 2 * eps + 1) && isPrimeBool ((k + 1) / 2)) = false := by
        cases hb : (((k + 1) % 2 == 0) && decide ((k + 1) / 2 > 2 * eps + 1) && isPrimeBool ((k + 1) / 2)) <;> simp_all
      simp [h1_f, h2_f]

theorem twoBranchHits_le_countAtoms_diff (eps M : Nat) (heps : eps ≥ 2) :
    countAtoms eps (eps * eps) + twoBranchHits eps M ≤ countAtoms eps (eps * eps + M) := by
  induction M with
  | zero =>
    simp only [twoBranchHits]
    omega
  | succ k ih =>
    have h_step : eps * eps + (k + 1) = (eps * eps + k) + 1 := by omega
    rw [h_step]
    simp only [countAtoms, twoBranchHits]
    have h_le := twoBranchHits_step_le_atoms eps k heps
    omega

def branch1Hits (eps M : Nat) : Nat :=
  match M with
  | 0 => 0
  | k + 1 => branch1Hits eps k + if decide (k + 1 ≥ 2 * eps + 2) && isPrimeBool (k + 1) then 1 else 0

theorem branch1Hits_eq_primeCounting (eps M : Nat) (hM : M ≥ 2 * eps + 1) :
    branch1Hits eps M + primeCounting (2 * eps + 1) = primeCounting M := by
  induction M, hM using Nat.le_induction with
  | base =>
    have h_zero : ∀ x : Nat, x ≤ 2 * eps + 1 → branch1Hits eps x = 0 := by
      intro x hx
      induction x with
      | zero => rfl
      | succ y ihy =>
        simp only [branch1Hits]
        have hnot : ¬ (y + 1 ≥ 2 * eps + 2) := by omega
        simp [ihy (by omega), hnot]
    have h0 := h_zero (2 * eps + 1) (Nat.le_refl _)
    omega
  | succ k hk _ =>
    simp only [branch1Hits, primeCounting]
    have hge : k + 1 ≥ 2 * eps + 2 := by omega
    simp [hge]
    omega

def branch2Hits (eps M : Nat) : Nat :=
  match M with
  | 0 => 0
  | k + 1 => branch2Hits eps k + if ((k + 1) % 2 == 0) && decide ((k + 1) / 2 > 2 * eps + 1) && isPrimeBool ((k + 1) / 2) then 1 else 0

theorem branch2Hits_eq_primeCounting (eps M : Nat) (hM : M ≥ 4 * eps + 2) :
    branch2Hits eps M + primeCounting (2 * eps + 1) = primeCounting (M / 2) := by
  induction M, hM using Nat.le_induction with
  | base =>
    have hdiv : (4 * eps + 2) / 2 = 2 * eps + 1 := by omega
    rw [hdiv]
    have h0 : ∀ x : Nat, x ≤ 4 * eps + 2 → branch2Hits eps x = 0 := by
      intro x hx
      induction x with
      | zero => rfl
      | succ y ihy =>
        simp only [branch2Hits]
        have hnot : ¬ ((y + 1) / 2 > 2 * eps + 1) := by omega
        simp [ihy (by omega), hnot]
    have hb0 := h0 (4 * eps + 2) (Nat.le_refl _)
    omega
  | succ k hk ih =>
    simp only [branch2Hits]
    by_cases hev : (k + 1) % 2 = 0
    · have hbeq : ((k + 1) % 2 == 0) = true := beq_iff_eq.mpr hev
      have hdiv_step : (k + 1) / 2 = k / 2 + 1 := by omega
      have hgt : (k + 1) / 2 > 2 * eps + 1 := by omega
      rw [hdiv_step]
      simp only [primeCounting, hbeq, hgt, decide_true, Bool.true_and]
      omega
    · have hbeq : ((k + 1) % 2 == 0) = false := beq_eq_false_iff_ne.mpr hev
      have hdiv_same : (k + 1) / 2 = k / 2 := by omega
      rw [hdiv_same]
      simp [hbeq]
      exact ih

theorem twoBranchHits_split (eps M : Nat) :
    twoBranchHits eps M = branch1Hits eps M + branch2Hits eps M := by
  induction M with
  | zero => rfl
  | succ k ih =>
    simp only [twoBranchHits, branch1Hits, branch2Hits]
    omega

/-- ГЛАВНАЯ ТЕОРЕМА НИЖНЕЙ ГРАНИЦЫ:
    `π_ε(N) + 2 * π(2ε + 1) ≥ π_ε(ε²) + π(N - ε²) + π((N - ε²) / 2)`. -/
theorem full_two_branch_asymptotic_lower_bound (eps N : Nat) (heps : eps ≥ 2)
    (hN : N ≥ eps * eps + 4 * eps + 2) :
    countAtoms eps N + 2 * primeCounting (2 * eps + 1) ≥
      countAtoms eps (eps * eps) + primeCounting (N - eps * eps) + primeCounting ((N - eps * eps) / 2) := by
  have hM1 : N - eps * eps ≥ 2 * eps + 1 := by omega
  have hM2 : N - eps * eps ≥ 4 * eps + 2 := by omega
  have hN_eq : eps * eps + (N - eps * eps) = N := by omega
  have h_atoms := twoBranchHits_le_countAtoms_diff eps (N - eps * eps) heps
  rw [hN_eq] at h_atoms
  rw [twoBranchHits_split] at h_atoms
  have hb1 := branch1Hits_eq_primeCounting eps (N - eps * eps) hM1
  have hb2 := branch2Hits_eq_primeCounting eps (N - eps * eps) hM2
  omega

end ShiftedMagma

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
  by_cases h1 : (decide (k + 1 ≥ 2 * eps + 2) && isPrimeBool (k + 1)) = true
  · have h1_and := h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1_and
    rcases h1_and with ⟨hk_ge, hp_true⟩
    have h_not_2 : (((k + 1) % 2 == 0) && decide ((k + 1) / 2 > 2 * eps + 1) && isPrimeBool ((k + 1) / 2)) = false := by
      by_cases hev : (k + 1) % 2 = 0
      · have hq_gt : (k + 1) / 2 ≥ 2 := by omega
        have heq_2q : k + 1 = 2 * ((k + 1) / 2) := by omega
        have hnotp := even_double_not_prime ((k + 1) / 2) hq_gt
        rw [← heq_2q] at hnotp
        rw [hnotp] at hp_true
        cases hp_true
      · have hbeq : ((k + 1) % 2 == 0) = false := beq_eq_false_iff_ne.mpr hev
        simp only [hbeq, Bool.false_and]
    have hatom : IsAtom eps (eps * eps + (k + 1)) :=
      prime_shift_atom_theorem eps (k + 1) heps (isPrimeBool_sound _ hp_true) (by omega)
    have hatom_b : isAtomBool eps (eps * eps + (k + 1)) = true := isAtomBool_complete eps _ hatom
    simp only [h1, h_not_2, hatom_b, Bool.false_eq_true, ↓reduceIte]
    omega
  · by_cases h2 : (((k + 1) % 2 == 0) && decide ((k + 1) / 2 > 2 * eps + 1) && isPrimeBool ((k + 1) / 2)) = true
    · have h2_and := h2
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2_and
      rcases h2_and with ⟨⟨hev, hq_gt⟩, hq_prime_b⟩
      have hk_eq : k + 1 = 2 * ((k + 1) / 2) := by omega
      have hq_prime := isPrimeBool_sound ((k + 1) / 2) hq_prime_b
      have hatom : IsAtom eps (eps * eps + 2 * ((k + 1) / 2)) :=
        even_shift_atom_paradox eps ((k + 1) / 2) heps hq_gt hq_prime.2
      rw [← hk_eq] at hatom
      have hatom_b : isAtomBool eps (eps * eps + (k + 1)) = true := isAtomBool_complete eps _ hatom
      have h1_f : (decide (k + 1 ≥ 2 * eps + 2) && isPrimeBool (k + 1)) = false :=
        Bool.eq_false_iff.mpr h1
      simp only [h1_f, h2, hatom_b, Bool.false_eq_true, ↓reduceIte]
      omega
    · have h1_f : (decide (k + 1 ≥ 2 * eps + 2) && isPrimeBool (k + 1)) = false :=
        Bool.eq_false_iff.mpr h1
      have h2_f : (((k + 1) % 2 == 0) && decide ((k + 1) / 2 > 2 * eps + 1) && isPrimeBool ((k + 1) / 2)) = false :=
        Bool.eq_false_iff.mpr h2
      simp only [h1_f, h2_f, Bool.false_eq_true, ↓reduceIte]
      omega

theorem twoBranchHits_le_countAtoms_diff (eps M : Nat) (heps : eps ≥ 2) :
    countAtoms eps (eps * eps) + twoBranchHits eps M ≤ countAtoms eps (eps * eps + M) := by
  induction M with
  | zero =>
    rw [Nat.add_zero]
    simp only [twoBranchHits, Nat.add_zero, Nat.le_refl]
  | succ k ih =>
    have h_step : eps * eps + (k + 1) = (eps * eps + k) + 1 := by omega
    rw [h_step]
    simp only [countAtoms, twoBranchHits]
    have h_le := twoBranchHits_step_le_atoms eps k heps
    have h_assoc : countAtoms eps (eps * eps) +
        (twoBranchHits eps k +
          (if decide (k + 1 ≥ 2 * eps + 2) && isPrimeBool (k + 1) then 1 else 0) +
          (if ((k + 1) % 2 == 0) && decide ((k + 1) / 2 > 2 * eps + 1) && isPrimeBool ((k + 1) / 2) then 1 else 0)) =
        (countAtoms eps (eps * eps) + twoBranchHits eps k) +
          ((if decide (k + 1 ≥ 2 * eps + 2) && isPrimeBool (k + 1) then 1 else 0) +
           (if ((k + 1) % 2 == 0) && decide ((k + 1) / 2 > 2 * eps + 1) && isPrimeBool ((k + 1) / 2) then 1 else 0)) := by
      omega
    rw [h_assoc]
    exact Nat.add_le_add ih h_le

def branch1Hits (eps M : Nat) : Nat :=
  match M with
  | 0 => 0
  | k + 1 => branch1Hits eps k + if decide (k + 1 ≥ 2 * eps + 2) && isPrimeBool (k + 1) then 1 else 0

theorem branch1Hits_eq_primeCounting (eps M : Nat) (hM : M ≥ 2 * eps + 1) :
    branch1Hits eps M + primeCounting (2 * eps + 1) = primeCounting M := by
  obtain ⟨d, rfl⟩ : ∃ d, M = (2 * eps + 1) + d := ⟨M - (2 * eps + 1), by omega⟩
  clear hM
  induction d with
  | zero =>
    rw [Nat.add_zero]
    have h_zero : ∀ x : Nat, x ≤ 2 * eps + 1 → branch1Hits eps x = 0 := by
      intro x hx
      induction x with
      | zero => rfl
      | succ y ihy =>
        simp only [branch1Hits]
        have hnot : ¬ (y + 1 ≥ 2 * eps + 2) := by omega
        have hdec : decide (y + 1 ≥ 2 * eps + 2) = false := decide_eq_false hnot
        simp only [ihy (by omega), hdec, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [h_zero (2 * eps + 1) (Nat.le_refl _), Nat.zero_add]
  | succ d ih =>
    have hstep : (2 * eps + 1) + (d + 1) = ((2 * eps + 1) + d) + 1 := by omega
    rw [hstep]
    have hb : branch1Hits eps (((2 * eps + 1) + d) + 1) =
        branch1Hits eps ((2 * eps + 1) + d) +
        (if decide (((2 * eps + 1) + d) + 1 ≥ 2 * eps + 2) && isPrimeBool (((2 * eps + 1) + d) + 1) then 1 else 0) := rfl
    have hp : primeCounting (((2 * eps + 1) + d) + 1) =
        primeCounting ((2 * eps + 1) + d) + (if isPrimeBool (((2 * eps + 1) + d) + 1) then 1 else 0) := rfl
    rw [hb, hp]
    have hge : ((2 * eps + 1) + d) + 1 ≥ 2 * eps + 2 := by omega
    have hdec : decide (((2 * eps + 1) + d) + 1 ≥ 2 * eps + 2) = true := decide_eq_true hge
    simp only [hdec, Bool.true_and]
    rw [← ih]
    omega

def branch2Hits (eps M : Nat) : Nat :=
  match M with
  | 0 => 0
  | k + 1 => branch2Hits eps k + if ((k + 1) % 2 == 0) && decide ((k + 1) / 2 > 2 * eps + 1) && isPrimeBool ((k + 1) / 2) then 1 else 0

theorem branch2Hits_eq_primeCounting (eps M : Nat) (hM : M ≥ 4 * eps + 2) :
    branch2Hits eps M + primeCounting (2 * eps + 1) = primeCounting (M / 2) := by
  obtain ⟨d, rfl⟩ : ∃ d, M = (4 * eps + 2) + d := ⟨M - (4 * eps + 2), by omega⟩
  clear hM
  induction d with
  | zero =>
    rw [Nat.add_zero]
    have hdiv : (4 * eps + 2) / 2 = 2 * eps + 1 := by omega
    rw [hdiv]
    have h0 : ∀ x : Nat, x ≤ 4 * eps + 2 → branch2Hits eps x = 0 := by
      intro x hx
      induction x with
      | zero => rfl
      | succ y ihy =>
        simp only [branch2Hits]
        have hnot : ¬ ((y + 1) / 2 > 2 * eps + 1) := by omega
        have hdec : decide ((y + 1) / 2 > 2 * eps + 1) = false := decide_eq_false hnot
        simp only [ihy (by omega), hdec, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [h0 (4 * eps + 2) (Nat.le_refl _), Nat.zero_add]
  | succ d ih =>
    have hstep : (4 * eps + 2) + (d + 1) = ((4 * eps + 2) + d) + 1 := by omega
    rw [hstep]
    have hb : branch2Hits eps (((4 * eps + 2) + d) + 1) =
        branch2Hits eps ((4 * eps + 2) + d) +
        (if (((4 * eps + 2) + d) + 1) % 2 == 0 &&
            decide ((((4 * eps + 2) + d) + 1) / 2 > 2 * eps + 1) &&
            isPrimeBool ((((4 * eps + 2) + d) + 1) / 2) then 1 else 0) := rfl
    rw [hb]
    by_cases hev : (((4 * eps + 2) + d) + 1) % 2 = 0
    · have hbeq : ((((4 * eps + 2) + d) + 1) % 2 == 0) = true := beq_iff_eq.mpr hev
    · have hbeq : ((((4 * eps + 2) + d) + 1) % 2 == 0) = true := beq_iff_eq.mpr hev
      have hdiv_step : (((4 * eps + 2) + d) + 1) / 2 = ((4 * eps + 2) + d) / 2 + 1 := by omega
      rw [hdiv_step]
      have hgt : ((4 * eps + 2) + d) / 2 + 1 > 2 * eps + 1 := by omega
      have hdec : decide (((4 * eps + 2) + d) / 2 + 1 > 2 * eps + 1) = true := decide_eq_true hgt
      have hp : primeCounting (((4 * eps + 2) + d) / 2 + 1) =
          primeCounting (((4 * eps + 2) + d) / 2) + (if isPrimeBool (((4 * eps + 2) + d) / 2 + 1) then 1 else 0) := rfl
      rw [hp]
      simp only [hbeq, hdec, Bool.true_and]
      rw [← ih]
      omega

    · have hbeq : ((((4 * eps + 2) + d) + 1) % 2 == 0) = false := beq_eq_false_iff_ne.mpr hev
      have hdiv_same : (((4 * eps + 2) + d) + 1) / 2 = ((4 * eps + 2) + d) / 2 := by omega
      rw [hdiv_same]
      simp only [hbeq, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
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

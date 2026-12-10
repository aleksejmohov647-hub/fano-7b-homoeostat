/-
  Модуль 4. Уточнённая верхняя структурная классификация атомов `ε² + k`
  (исключение полупростых чисел со сбалансированными делителями).
-/

import ShiftedMagma_02_MagmaAtoms

namespace ShiftedMagma

theorem sufficient_composite_criterion (eps u v : Nat) (_heps : eps ≥ 2)
    (hv : v ≥ eps + 2) (hu : u ≥ 2) (hbal : u + 2 * eps ≥ v) :
    IsComposite eps (eps * eps + u * v) := by
  refine ⟨u + eps, v - eps, by omega, by omega, ?_⟩
  unfold op
  have hab : u + eps ≥ v - eps := by omega
  simp only [hab, ↓reduceIte]
  have hv_eq : v = (v - eps) + eps := by omega
  have hadiff : (u + eps) - (v - eps) = u + 2 * eps - v := by omega
  rw [hadiff]
  have hmul1 : (u + eps) * (v - eps) = u * (v - eps) + eps * (v - eps) :=
    Nat.add_mul u eps (v - eps)
  have hmul2 : u * v = u * (v - eps) + u * eps := by
    calc u * v = u * ((v - eps) + eps) := by rw [← hv_eq]
      _ = u * (v - eps) + u * eps := Nat.mul_add u (v - eps) eps
  have hdiff_sum : (u + 2 * eps - v) + (v - eps) = u + eps := by omega
  have hmul3 : eps * (u + 2 * eps - v) + eps * (v - eps) = eps * (u + eps) := by
    rw [← Nat.mul_add, hdiff_sum]
  have hmul4 : eps * (u + eps) = eps * u + eps * eps := Nat.mul_add eps u eps
  have hcomm : u * eps = eps * u := Nat.mul_comm u eps
  omega

theorem atom_no_balanced_factorization (eps k : Nat) (heps : eps ≥ 2)
    (hatom : IsAtom eps (eps * eps + k)) :
    ∀ u v : Nat, u * v = k → u ≥ 2 → v ≥ eps + 2 → v > u + 2 * eps := by
  intro u v huv hu hv
  by_cases hle : v ≤ u + 2 * eps
  · have hbal : u + 2 * eps ≥ v := by omega
    have hcomp := sufficient_composite_criterion eps u v heps hv hu hbal
    rw [huv] at hcomp
    exact absurd hcomp hatom.2
  · omega

def HasAtLeastThreeFactors (k : Nat) : Prop :=
  ∃ a b c : Nat, a ≥ 2 ∧ b ≥ 2 ∧ c ≥ 2 ∧ k = a * b * c

inductive AtomShiftClassPure (eps k : Nat) : Prop
  | prime : IsPrime k → AtomShiftClassPure eps k
  | smallSemiPrime (p q : Nat) :
      IsPrime p → IsPrime q → p ≤ eps + 1 → k = p * q → AtomShiftClassPure eps k
  | higherOmegaSkew :
      HasAtLeastThreeFactors k →
      (∀ u v : Nat, u * v = k → u ≥ 2 → v ≥ eps + 2 → v > u + 2 * eps) →
      AtomShiftClassPure eps k

/-- ГЛАВНАЯ ТЕОРЕМА ВЕРХНЕЙ СТРУКТУРНОЙ ГРАНИЦЫ:
    Каждый атом `n = ε² + k` (`k ≥ 2`) является либо простым, либо полупростым `p * q`
    с `p ≤ ε + 1`, либо числом с `Ω(k) ≥ 3` без сбалансированного делителя. -/
theorem atom_shift_classification_pure (eps k : Nat) (heps : eps ≥ 2) (hk : k ≥ 2)
    (hatom : IsAtom eps (eps * eps + k)) :
    AtomShiftClassPure eps k := by
  have hnob := atom_no_balanced_factorization eps k heps hatom
  have hp_spec := minDiv_spec k hk
  rcases hp_spec with ⟨hp2, _hpk, hkmod, hp_prime⟩
  have hkm : k = minDiv k * (k / minDiv k) := by
    have h1 := Nat.div_add_mod k (minDiv k)
    rw [hkmod, Nat.add_zero] at h1
    exact h1.symm
  by_cases hm1 : k / minDiv k = 1
  · have hkp : k = minDiv k := by
      rw [hm1, Nat.mul_one] at hkm
      exact hkm
    rw [hkp]
    exact AtomShiftClassPure.prime hp_prime
  · have hm2 : k / minDiv k ≥ 2 := by
      have hm0 : k / minDiv k ≠ 0 := by
        intro h0
        rw [h0, Nat.mul_zero] at hkm
        omega
      have hm1_ge : k / minDiv k ≥ 1 := Nat.pos_of_ne_zero hm0
      omega
    have hq_spec := minDiv_spec (k / minDiv k) hm2
    rcases hq_spec with ⟨hq2, _hqm, hmmod, hq_prime⟩
    have hmr : k / minDiv k = minDiv (k / minDiv k) * ((k / minDiv k) / minDiv (k / minDiv k)) := by
      have h1 := Nat.div_add_mod (k / minDiv k) (minDiv (k / minDiv k))
      rw [hmmod, Nat.add_zero] at h1
      exact h1.symm
    by_cases hr1 : (k / minDiv k) / minDiv (k / minDiv k) = 1
    · have hmq : k / minDiv k = minDiv (k / minDiv k) := by
        rw [hr1, Nat.mul_one] at hmr
        exact hmr
      have hkpq : k = minDiv k * minDiv (k / minDiv k) :=
        hkm.trans (congrArg (minDiv k * ·) hmq)
      have hpq : minDiv k ≤ minDiv (k / minDiv k) := by
        by_cases hgt : minDiv k > minDiv (k / minDiv k)
        · exfalso
          have hq_lt_p : minDiv (k / minDiv k) < minDiv k := hgt
          have hq_dvd_k : k % minDiv (k / minDiv k) = 0 :=
            mod_zero_of_mul_eq (hkpq.trans (Nat.mul_comm _ _))
          have hp_min := findMinDiv_props k k 2 (by omega) hk (by omega) (fun _ _ h => by omega)
          exact hp_min.2.2.2 (minDiv (k / minDiv k)) hq2 hq_lt_p hq_dvd_k
        · exact Nat.le_of_not_gt hgt
      by_cases hp_le : minDiv k ≤ eps + 1
      · exact AtomShiftClassPure.smallSemiPrime
          (minDiv k) (minDiv (k / minDiv k)) hp_prime hq_prime hp_le hkpq
      · exfalso
        have hv : minDiv k ≥ eps + 2 := Nat.succ_le_of_lt (Nat.lt_of_not_le hp_le)
        have huv : minDiv (k / minDiv k) * minDiv k = k :=
          (Nat.mul_comm _ _).trans hkpq.symm
        have hgt := hnob (minDiv (k / minDiv k)) (minDiv k) huv hq2 hv
        have hle2 : minDiv k ≤ minDiv (k / minDiv k) + 2 * eps :=
          Nat.le_trans hpq (Nat.le_add_right _ _)
        exact Nat.not_lt_of_ge hle2 hgt
    · have hr2 : (k / minDiv k) / minDiv (k / minDiv k) ≥ 2 := by
        have hr0 : (k / minDiv k) / minDiv (k / minDiv k) ≠ 0 := by
          intro h0
          rw [h0, Nat.mul_zero] at hmr
          omega
        have hr1_ge : (k / minDiv k) / minDiv (k / minDiv k) ≥ 1 := Nat.pos_of_ne_zero hr0
        omega
      have h3 : HasAtLeastThreeFactors k := by
        refine ⟨minDiv k, minDiv (k / minDiv k), (k / minDiv k) / minDiv (k / minDiv k),
          hp2, hq2, hr2, ?_⟩
        calc k = minDiv k * (k / minDiv k) := hkm
          _ = minDiv k * (minDiv (k / minDiv k) * ((k / minDiv k) / minDiv (k / minDiv k))) :=
            congrArg (minDiv k * ·) hmr
          _ = minDiv k * minDiv (k / minDiv k) * ((k / minDiv k) / minDiv (k / minDiv k)) :=
            (Nat.mul_assoc _ _ _).symm
      exact AtomShiftClassPure.higherOmegaSkew h3 hnob

end ShiftedMagma

/-
  Модуль 6. Полная характеризация гармонического семейства Плана `H_{ε+1}`
  и No-Go теорема о невозможности глобальной линеаризации сдвинутой магмы.
-/

import ShiftedMagma_02_MagmaAtoms

namespace ShiftedMagma

/-- 1. ЗАКРЫТИЕ ЗАМЕЧАНИЯ ПЛАНА (ВЕРХНЯЯ ГРАНИЦА `m ≥ ε + 2`):
    При `m ≥ ε + 2` и `m ≤ p ≤ m + 2ε` число `ε² + m * p` ВСЕГДА составное в магме,
    так как делители `(u = m, v = p)` попадают в окно разложения. -/
theorem large_multiple_not_atom (eps m p : Nat) (_heps : eps ≥ 2)
    (hm : m ≥ eps + 2) (hp : p ≥ m) (hp_upper : p ≤ m + 2 * eps) :
    IsComposite eps (eps * eps + m * p) := by
  refine ⟨p + eps, m - eps, by omega, by omega, ?_⟩
  unfold op
  have hab : p + eps ≥ m - eps := by omega
  simp only [hab, ↓reduceIte]
  have hm_eq : m = (m - eps) + eps := by omega
  have hadiff : (p + eps) - (m - eps) = p + 2 * eps - m := by omega
  rw [hadiff]
  have hmul1 : (p + eps) * (m - eps) = p * (m - eps) + eps * (m - eps) :=
    Nat.add_mul p eps (m - eps)
  have hmul2 : m * p = p * m := Nat.mul_comm m p
  have hmul3 : p * m = p * (m - eps) + p * eps := by
    calc p * m = p * ((m - eps) + eps) := by rw [← hm_eq]
      _ = p * (m - eps) + p * eps := Nat.mul_add p (m - eps) eps
  have hdiff_sum : (p + 2 * eps - m) + (m - eps) = p + eps := by omega
  have hmul4 : eps * (p + 2 * eps - m) + eps * (m - eps) = eps * (p + eps) := by
    rw [← Nat.mul_add, hdiff_sum]
  have hmul5 : eps * (p + eps) = eps * p + eps * eps := Nat.mul_add eps p eps
  have hcomm : p * eps = eps * p := Nat.mul_comm p eps
  omega

/-- Вспомогательная лемма о делении на простое число на чистом ядре Lean 4. -/
theorem prime_dvd_mul_pure (p u v : Nat) (hp : IsPrime p) (hdvd : p ∣ u * v) :
    p ∣ u ∨ p ∣ v := by
  by_cases hpu : p ∣ u
  · exact Or.inl hpu
  · right
    have hg_dvd_p : Nat.gcd p u ∣ p := Nat.gcd_dvd_left p u
    have hg_dvd_u : Nat.gcd p u ∣ u := Nat.gcd_dvd_right p u
    have hp_pos : p > 0 := by have := hp.1; omega
    have hg_le : Nat.gcd p u ≤ p := Nat.le_of_dvd hp_pos hg_dvd_p
    have hg_ne_p : Nat.gcd p u ≠ p := by
      intro heq
      rw [heq] at hg_dvd_u
      exact hpu hg_dvd_u
    have hg_ne_zero : Nat.gcd p u ≠ 0 := by
      intro h0
      rw [h0] at hg_dvd_p
      rcases hg_dvd_p with ⟨c, hc⟩
      omega
    have hg1 : Nat.gcd p u = 1 := by
      by_cases hgt1 : Nat.gcd p u ≥ 2
      · exfalso
        rcases hg_dvd_p with ⟨c, hc⟩
        have hc2 : c ≥ 2 := by
          rcases c with _ | _ | c
          · simp at hc; omega
          · simp at hc; omega
          · omega
        exact hp.2 hgt1 hc2 hc.symm
      · omega
    exact Nat.Coprime.dvd_of_dvd_mul_left hg1 hdvd

/-- 2. ГАРМОНИЧЕСКОЕ СЕМЕЙСТВО ПЛАНА (`1 ≤ m ≤ ε + 1`):
    Для любого `1 ≤ m ≤ ε + 1` и простого `p > (ε + 1) * (2ε + 1)`
    число `ε² + m * p` является строго неразложимым атомом магмы. -/
theorem planat_harmonic_family_atom (eps m p : Nat) (heps : eps ≥ 2)
    (hm1 : m ≥ 1) (hm2 : m ≤ eps + 1)
    (hp : IsPrime p) (hp_large : p > (eps + 1) * (2 * eps + 1)) :
    IsAtom eps (eps * eps + m * p) := by
  have hp_ge2 : p ≥ 2 := hp.1
  have hmp_ge1 : m * p ≥ 1 := Nat.mul_pos (by omega) (by omega)
  refine ⟨by omega, ?_⟩
  rintro ⟨a, b, ha, hb, hop⟩
  rcases op_eq_shift_factors eps a b (m * p) hmp_ge1 ha hb hop with ⟨ha_ge, hb_ge, hprod⟩
  have hu1 : a - eps ≥ 1 := by omega
  have hv_gt : b + eps ≥ eps + 2 := by omega
  have hdiv : p ∣ (a - eps) * (b + eps) := ⟨m, by omega⟩
  cases prime_dvd_mul_pure p (a - eps) (b + eps) hp hdiv with
  | inl hpu =>
    rcases hpu with ⟨c, hc⟩
    have hc1 : c ≥ 1 := by
      rcases c with _ | c
      · simp at hc; omega
      · omega
    have hu_ge_p : a - eps ≥ p := by
      calc p = p * 1 := (Nat.mul_one p).symm
        _ ≤ p * c := Nat.mul_le_mul_left p hc1
        _ = a - eps := hc.symm
    have hmul_le : p * (eps + 2) ≤ (a - eps) * (b + eps) := by
      calc p * (eps + 2) ≤ (a - eps) * (eps + 2) := Nat.mul_le_mul_right (eps + 2) hu_ge_p
        _ ≤ (a - eps) * (b + eps) := Nat.mul_le_mul_left (a - eps) hv_gt
    have hmp_lt : m * p < p * (eps + 2) := by
      calc m * p ≤ (eps + 1) * p := Nat.mul_le_mul_right p hm2
        _ = p * (eps + 1) := Nat.mul_comm _ _
        _ < p * (eps + 2) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  | inr hpv =>
    rcases hpv with ⟨c, hc⟩
    have hc1 : c ≥ 1 := by
      rcases c with _ | c
      · simp at hc; omega
      · omega
    have hv_ge_p : b + eps ≥ p := by
      calc p = p * 1 := (Nat.mul_one p).symm
        _ ≤ p * c := Nat.mul_le_mul_left p hc1
        _ = b + eps := hc.symm
    have hmul_le : (a - eps) * p ≤ (a - eps) * (b + eps) := Nat.mul_le_mul_left (a - eps) hv_ge_p
    have hu_le_m : a - eps ≤ m := by
      by_cases hum : a - eps ≤ m
      · exact hum
      · exfalso
        have hu_gt_m : m + 1 ≤ a - eps := by omega
        have h1 : (m + 1) * p ≤ (a - eps) * p := Nat.mul_le_mul_right p hu_gt_m
        have h2 : m * p + p = (m + 1) * p := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
    have hp_bound : p ≤ (eps + 1) * (2 * eps + 1) := by
      have h_split : (eps + 1) * (2 * eps + 1) = (eps + 1) + (eps + 1) * (2 * eps) := by
        rw [Nat.mul_add, Nat.mul_one]
      have h_ge2 : 1 * (2 * eps) ≤ (eps + 1) * (2 * eps) :=
        Nat.mul_le_mul_right (2 * eps) (by omega)
      omega
    omega

/-- 3. NO-GO ТЕОРЕМА (ПАРАДОКС ЛОКАЛЬНОЙ КЛАССИЧНОСТИ):
    Несмотря на локальное тождество `(a ∘_ε b) - ε² = (a - ε)(b + ε)`,
    НЕ СУЩЕСТВУЕТ никакой биекции `f : Nat → Nat`, превращающей `(Nat, op eps)`
    в ассоциативную структуру `star`. -/
theorem no_global_associative_relabeling (eps : Nat) (heps : eps ≥ 1) :
    ¬ ∃ (f : Nat → Nat) (star : Nat → Nat → Nat),
      (∀ x y, f x = f y → x = y) ∧
      (∀ x y z, star (star x y) z = star x (star y z)) ∧
      (∀ a b, f (op eps a b) = star (f a) (f b)) := by
  rintro ⟨f, star, hf_inj, hstar_assoc, hhom⟩
  have h_op_assoc : ∀ a b c, op eps (op eps a b) c = op eps a (op eps b c) := by
    intro a b c
    apply hf_inj
    rw [hhom, hhom, hstar_assoc, ← hhom, ← hhom]
  have h_eps2 : op eps eps eps = eps * eps := by
    unfold op
    simp only [Nat.le_refl, ↓reduceIte]
    omega
  have h_inner : op eps eps (eps + 1) = eps * (eps + 1) + eps := by
    unfold op
    have hnot : ¬ (eps ≥ eps + 1) := by omega
    simp only [hnot, ↓reduceIte]
    omega
  have heq := h_op_assoc eps eps (eps + 1)
  rw [h_eps2, h_inner] at heq
  by_cases he1 : eps = 1
  · subst he1
    simp only [Nat.mul_one, Nat.one_mul] at heq
    unfold op at heq
    decide
  · have he2 : eps ≥ 2 := by omega
    have hge_lhs : eps * eps ≥ eps + 1 := by
      have : eps * eps ≥ 2 * eps := Nat.mul_le_mul_right eps he2
      omega
    have h_lhs : op eps (eps * eps) (eps + 1) =
        (eps * eps) * (eps + 1) - eps * (eps * eps - (eps + 1)) + eps * eps := by
      unfold op
      simp only [hge_lhs, ↓reduceIte]
    have h_not_rhs : ¬ (eps ≥ eps * (eps + 1) + eps) := by
      have : eps * (eps + 1) ≥ 1 * (eps + 1) := Nat.mul_le_mul_right (eps + 1) heps
      omega
    have h_rhs : op eps eps (eps * (eps + 1) + eps) =
        eps * (eps * (eps + 1) + eps) + eps * (eps * (eps + 1) + eps - eps) + eps * eps := by
      unfold op
      simp only [h_not_rhs, ↓reduceIte]
    rw [h_lhs, h_rhs] at heq
    have hm1 : (eps * eps) * (eps + 1) = (eps * eps) * eps + eps * eps := by
      rw [Nat.mul_add, Nat.mul_one]
    have hm2 : eps * (eps + 1) = eps * eps + eps := by
      rw [Nat.mul_add, Nat.mul_one]
    have hm3 : eps * (eps * eps) = (eps * eps) * eps := Nat.mul_comm eps (eps * eps)
    have hsub_l : eps * (eps * eps - (eps + 1)) = (eps * eps) * eps - (eps * eps + eps) := by
      rw [Nat.mul_sub_left_distrib, hm3, hm2]
    have h_lhs_simp : (eps * eps) * (eps + 1) - eps * (eps * eps - (eps + 1)) + eps * eps =
        (eps * eps) * eps + eps * eps - ((eps * eps) * eps - (eps * eps + eps)) + eps * eps := by
      rw [hm1, hsub_l]
    have h_rhs1 : eps * (eps * (eps + 1) + eps) = (eps * eps) * eps + 2 * (eps * eps) := by
      rw [Nat.mul_add, hm2, Nat.mul_add, hm3]
      omega
    have h_rhs2 : eps * (eps * (eps + 1) + eps - eps) = (eps * eps) * eps + eps * eps := by
      have hsub : eps * (eps + 1) + eps - eps = eps * (eps + 1) := Nat.add_sub_cancel _ _
      rw [hsub, hm2, Nat.mul_add, hm3]
    have h_rhs_simp : eps * (eps * (eps + 1) + eps) + eps * (eps * (eps + 1) + eps - eps) + eps * eps =
        (eps * eps) * eps + 2 * (eps * eps) + ((eps * eps) * eps + eps * eps) + eps * eps := by
      rw [h_rhs1, h_rhs2]
    rw [h_lhs_simp, h_rhs_simp] at heq
    have he2_pos : eps * eps ≥ 1 * eps := Nat.mul_le_mul_right eps heps
    omega

end ShiftedMagma

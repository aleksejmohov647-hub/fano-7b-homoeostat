/-!
  7VL: Scaled Preorder Inversion Paradox (4n x 3n != 3n x 4n) & 7n/12 Loop Identity
  Standalone Extension Module for Arbitrary Scale n >= 1

  Author: Alex Mokhov (ORCID: 0009-0005-7759-1974)
  Environment: Standalone Lean 4 (Init only, zero external dependencies, zero sorry)
-/

namespace DiscreteTime7VL_ScaledInversion

/-! ### 1. Minimal Fano Plane PG(2,2) Invariants (7 Points, 3 Vacuum Flags, 12 Orbit Flags) -/

def fanoIncident (p l : Fin 7) : Bool :=
  let d := (p.val + 7 - l.val) % 7
  d == 0 || d == 1 || d == 3

def allFin7 : List (Fin 7) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
   ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]

def fanoFlags : List (Fin 7 × Fin 7) :=
  (allFin7.flatMap fun p => allFin7.map fun l => (p, l)).filter fun (p, l) =>
    fanoIncident p l

def F_vac : List (Fin 7 × Fin 7) :=
  fanoFlags.filter fun (_, l) => l == 0

def H_12 : List (Fin 7 × Fin 7) :=
  fanoFlags.filter fun (p, l) => !fanoIncident p 0 && l != 0

/-! ### 2. Scaled Fibered Preorders (4n x 3n vs 3n x 4n) -/

structure ScaledBulkFlag (n : Nat) where
  point : Fin (4 * n)
  fiberIdx : Fin (3 * n)
  deriving DecidableEq

structure ScaledDualBulkFlag (n : Nat) where
  base : Fin (3 * n)
  fiberIdx : Fin (4 * n)
  deriving DecidableEq

def scaledFlagLe {n : Nat} (a b : ScaledBulkFlag n) : Prop := a.point = b.point
def scaledDualFlagLe {n : Nat} (a b : ScaledDualBulkFlag n) : Prop := a.base = b.base

/-- Inductive Pigeonhole Principle: no injection exists from Fin (4 * n) into Fin (3 * n) for n >= 1 -/
theorem no_inj_four_mul_to_three_mul : ∀ (k : Nat) (g : Fin (4 * (k + 1)) → Fin (3 * (k + 1))),
    ¬ (∀ i j, g i = g j → i = j)
  | 0, g, hinj => by
    have h01 : g ⟨0, by decide⟩ ≠ g ⟨1, by decide⟩ := fun h => by
      have := hinj _ _ h; cases this
    have h02 : g ⟨0, by decide⟩ ≠ g ⟨2, by decide⟩ := fun h => by
      have := hinj _ _ h; cases this
    have h03 : g ⟨0, by decide⟩ ≠ g ⟨3, by decide⟩ := fun h => by
      have := hinj _ _ h; cases this
    have h12 : g ⟨1, by decide⟩ ≠ g ⟨2, by decide⟩ := fun h => by
      have := hinj _ _ h; cases this
    have h13 : g ⟨1, by decide⟩ ≠ g ⟨3, by decide⟩ := fun h => by
      have := hinj _ _ h; cases this
    have h23 : g ⟨2, by decide⟩ ≠ g ⟨3, by decide⟩ := fun h => by
      have := hinj _ _ h; cases this
    rcases g ⟨0, by decide⟩ with ⟨b0, hb0⟩
    rcases g ⟨1, by decide⟩ with ⟨b1, hb1⟩
    rcases g ⟨2, by decide⟩ with ⟨b2, hb2⟩
    rcases g ⟨3, by decide⟩ with ⟨b3, hb3⟩
    simp [Fin.ext_iff] at h01 h02 h03 h12 h13 h23
    omega
  | k + 1, g, hinj => by
    let m := 3 * (k + 1)
    let u0 : Fin (4 * (k + 2)) := ⟨4 * (k + 1), by omega⟩
    let u1 : Fin (4 * (k + 2)) := ⟨4 * (k + 1) + 1, by omega⟩
    let u2 : Fin (4 * (k + 2)) := ⟨4 * (k + 1) + 2, by omega⟩
    let u3 : Fin (4 * (k + 2)) := ⟨4 * (k + 1) + 3, by omega⟩
    have hu01 : (g u0).val ≠ (g u1).val := fun h => by
      have := hinj u0 u1 (Fin.ext h); simp [u0, u1] at this
    have hu02 : (g u0).val ≠ (g u2).val := fun h => by
      have := hinj u0 u2 (Fin.ext h); simp [u0, u2] at this
    have hu03 : (g u0).val ≠ (g u3).val := fun h => by
      have := hinj u0 u3 (Fin.ext h); simp [u0, u3] at this
    have hu12 : (g u1).val ≠ (g u2).val := fun h => by
      have := hinj u1 u2 (Fin.ext h); simp [u1, u2] at this
    have hu13 : (g u1).val ≠ (g u3).val := fun h => by
      have := hinj u1 u3 (Fin.ext h); simp [u1, u3] at this
    have hu23 : (g u2).val ≠ (g u3).val := fun h => by
      have := hinj u2 u3 (Fin.ext h); simp [u2, u3] at this
    have hb0 : (g u0).val < m + 3 := (g u0).isLt
    have hb1 : (g u1).val < m + 3 := (g u1).isLt
    have hb2 : (g u2).val < m + 3 := (g u2).isLt
    have hb3 : (g u3).val < m + 3 := (g u3).isLt
    have h_not_all_top : ¬ ((g u0).val ≥ m ∧ (g u1).val ≥ m ∧ (g u2).val ≥ m ∧ (g u3).val ≥ m) := by
      rintro ⟨h0, h1, h2, h3⟩
      omega
    let w0 : Fin (4 * (k + 2)) :=
      if (g u0).val < m then u0
      else if (g u1).val < m then u1
      else if (g u2).val < m then u2
      else u3
    let w1 : Fin (4 * (k + 2)) :=
      if (g u1).val < m ∧ u1 ≠ w0 then u1
      else if (g u2).val < m ∧ u2 ≠ w0 then u2
      else u3
    let w2 : Fin (4 * (k + 2)) :=
      if (g u2).val < m ∧ u2 ≠ w0 ∧ u2 ≠ w1 then u2
      else u3
    have hw0_lt : (g w0).val < m := by
      dsimp [w0]
      by_cases c0 : (g u0).val < m
      · simp [c0]
      · by_cases c1 : (g u1).val < m
        · simp [c0, c1]
        · by_cases c2 : (g u2).val < m
          · simp [c0, c1, c2]
          · simp [c0, c1, c2]; omega
    have hw1_lt : (g w1).val < m := by
      dsimp [w1, w0]
      by_cases c0 : (g u0).val < m <;> by_cases c1 : (g u1).val < m <;> by_cases c2 : (g u2).val < m <;>
        simp [c0, c1, c2, u0, u1, u2, u3] <;> omega
    have hw2_lt : (g w2).val < m := by
      dsimp [w2, w1, w0]
      by_cases c0 : (g u0).val < m <;> by_cases c1 : (g u1).val < m <;> by_cases c2 : (g u2).val < m <;>
        simp [c0, c1, c2, u0, u1, u2, u3] <;> omega
    let g' : Fin (4 * (k + 1)) → Fin m := fun i =>
      let ii : Fin (4 * (k + 2)) := ⟨i.val, by omega⟩
      let y := g ii
      if h : y.val < m then ⟨y.val, h⟩
      else if y.val == m then ⟨(g w0).val, hw0_lt⟩
      else if y.val == m + 1 then ⟨(g w1).val, hw1_lt⟩
      else ⟨(g w2).val, hw2_lt⟩
    apply no_inj_four_mul_to_three_mul k g'
    intro i j hij
    have hi_lt : i.val < 4 * (k + 1) := i.isLt
    have hj_lt : j.val < 4 * (k + 1) := j.isLt
    let ii : Fin (4 * (k + 2)) := ⟨i.val, by omega⟩
    let jj : Fin (4 * (k + 2)) := ⟨j.val, by omega⟩
    have hw0_ge : w0.val ≥ 4 * (k + 1) := by
      dsimp [w0]
      by_cases c0 : (g u0).val < m <;> by_cases c1 : (g u1).val < m <;> by_cases c2 : (g u2).val < m <;>
        simp [c0, c1, c2, u0, u1, u2, u3]
    have hw1_ge : w1.val ≥ 4 * (k + 1) := by
      dsimp [w1, w0]
      by_cases c0 : (g u0).val < m <;> by_cases c1 : (g u1).val < m <;> by_cases c2 : (g u2).val < m <;>
        simp [c0, c1, c2, u0, u1, u2, u3]
    have hw2_ge : w2.val ≥ 4 * (k + 1) := by
      dsimp [w2, w1, w0]
      by_cases c0 : (g u0).val < m <;> by_cases c1 : (g u1).val < m <;> by_cases c2 : (g u2).val < m <;>
        simp [c0, c1, c2, u0, u1, u2, u3]
    have hw_distinct_01 : (g u0).val ≥ m ∨ (g u1).val ≥ m ∨ (g u2).val ≥ m → w0 ≠ w1 := by
      intro hor
      dsimp [w0, w1]
      by_cases c0 : (g u0).val < m <;> by_cases c1 : (g u1).val < m <;> by_cases c2 : (g u2).val < m <;>
        simp [c0, c1, c2, u0, u1, u2, u3] at hor ⊢ <;> omega
    have hw_distinct_02 : ((g u0).val ≥ m ∧ (g u1).val ≥ m) ∨ ((g u0).val ≥ m ∧ (g u2).val ≥ m) ∨ ((g u1).val ≥ m ∧ (g u2).val ≥ m) → w0 ≠ w2 := by
      intro hor
      dsimp [w0, w2, w1]
      by_cases c0 : (g u0).val < m <;> by_cases c1 : (g u1).val < m <;> by_cases c2 : (g u2).val < m <;>
        simp [c0, c1, c2, u0, u1, u2, u3] at hor ⊢ <;> omega
    have hw_distinct_12 : ((g u0).val ≥ m ∧ (g u1).val ≥ m) ∨ ((g u0).val ≥ m ∧ (g u2).val ≥ m) ∨ ((g u1).val ≥ m ∧ (g u2).val ≥ m) → w1 ≠ w2 := by
      intro hor
      dsimp [w1, w2, w0]
      by_cases c0 : (g u0).val < m <;> by_cases c1 : (g u1).val < m <;> by_cases c2 : (g u2).val < m <;>
        simp [c0, c1, c2, u0, u1, u2, u3] at hor ⊢ <;> omega
    have hval : (g' i).val = (g' j).val := congrArg Fin.val hij
    dsimp [g'] at hval
    by_cases hgi : (g ii).val < m <;> by_cases hgj : (g jj).val < m
    · simp [hgi, hgj] at hval
      have : ii = jj := hinj ii jj (Fin.ext hval)
      exact Fin.ext (congrArg Fin.val this)
    · exfalso
      simp [hgi, hgj] at hval
      split at hval
      · have : ii = w0 := hinj ii w0 (Fin.ext hval); omega
      · split at hval
        · have : ii = w1 := hinj ii w1 (Fin.ext hval); omega
        · have : ii = w2 := hinj ii w2 (Fin.ext hval); omega
    · exfalso
      simp [hgi, hgj] at hval
      split at hval
      · have : w0 = jj := hinj w0 jj (Fin.ext hval); omega
      · split at hval
        · have : w1 = jj := hinj w1 jj (Fin.ext hval); omega
        · have : w2 = jj := hinj w2 jj (Fin.ext hval); omega
    · have hbi := (g ii).isLt
      have hbj := (g jj).isLt
      have heq_g : g ii = g jj := by
        apply Fin.ext
        by_cases him : (g ii).val == m <;> by_cases hjm : (g jj).val == m
        · simp at him hjm; omega
        · exfalso
          by_cases him1 : (g ii).val == m + 1
          · simp at him him1; omega
          · simp [hgi, hgj, him, hjm, him1] at hval
            have hw : w0 = w2 := hinj w0 w2 (Fin.ext hval)
            apply hw_distinct_02
            · left; constructor
              · simp at him; omega
              · simp at hjm him1; omega
            · exact hw
        · exfalso
          by_cases hjm1 : (g jj).val == m + 1
          · simp at hjm hjm1; omega
          · simp [hgi, hgj, him, hjm, hjm1] at hval
            have hw : w2 = w0 := hinj w2 w0 (Fin.ext hval)
            apply hw_distinct_02
            · left; constructor
              · simp at hjm; omega
              · simp at him hjm1; omega
            · exact hw.symm
        · by_cases him1 : (g ii).val == m + 1 <;> by_cases hjm1 : (g jj).val == m + 1
          · simp at him1 hjm1; omega
          · exfalso
            simp [hgi, hgj, him, hjm, him1] at hval
            have hw : w1 = w2 := hinj w1 w2 (Fin.ext hval)
            apply hw_distinct_12
            · right; right; constructor
              · simp at him1; omega
              · simp at him hjm hjm1; omega
            · exact hw
          · exfalso
            simp [hgi, hgj, him, hjm, hjm1] at hval
            have hw : w2 = w1 := hinj w2 w1 (Fin.ext hval)
            apply hw_distinct_12
            · right; right; constructor
              · simp at hjm1; omega
              · simp at him hjm him1; omega
            · exact hw.symm
          · simp at him him1 hjm hjm1; omega
      have : ii = jj := hinj ii jj heq_g
      exact Fin.ext (congrArg Fin.val this)
termination_by k => k

/-- Scaled Topological Time Obstruction in PreOrd:
    For ANY scale n >= 1, (4*n) x (3*n) and (3*n) x (4*n) are non-isomorphic. -/
theorem no_order_iso_scaled_4n_3n (n : Nat) (hn : n ≥ 1) :
    ¬ ∃ (f : ScaledBulkFlag n → ScaledDualBulkFlag n),
      ∀ a b : ScaledBulkFlag n, (scaledFlagLe a b ↔ scaledDualFlagLe (f a) (f b)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1k : 1 + k = k + 1 := Nat.add_comm 1 k
  rw [h1k]
  rintro ⟨f, hiff⟩
  have hfib : 0 < 3 * (k + 1) := by omega
  let g : Fin (4 * (k + 1)) → Fin (3 * (k + 1)) := fun i =>
    (f ⟨i, ⟨0, hfib⟩⟩).base
  apply no_inj_four_mul_to_three_mul k g
  intro i j hij
  have hbase : scaledDualFlagLe (f ⟨i, ⟨0, hfib⟩⟩) (f ⟨j, ⟨0, hfib⟩⟩) := hij
  have hpt : scaledFlagLe ⟨i, ⟨0, hfib⟩⟩ ⟨j, ⟨0, hfib⟩⟩ := (hiff _ _).mpr hbase
  exact hpt

/-- Scaled 7n/12 Loop Asymmetry Identity (cleared of denominator 12):
    4 * (4 * n) - 3 * (3 * n) = 7 * n, connecting scale n to Fano points (7) and |A_4| (12). -/
theorem scaled_four_thirds_loop_identity (n : Nat) :
    4 * (4 * n) - 3 * (3 * n) = F_vac.length * n + 4 * n ∧
    4 * (4 * n) - 3 * (3 * n) = allFin7.length * n ∧
    (4 * n) * (3 * n) = H_12.length * (n * n) := by
  have hvac : F_vac.length = 3 := by decide
  have hall7 : allFin7.length = 7 := by decide
  have hh12 : H_12.length = 12 := by decide
  rw [hvac, hall7, hh12]
  refine ⟨by omega, by omega, ?_⟩
  calc (4 * n) * (3 * n)
      = (4 * 3) * (n * n) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ = 12 * (n * n) := rfl

end DiscreteTime7VL_ScaledInversion

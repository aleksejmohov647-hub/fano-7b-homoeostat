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

/-- General Pigeonhole Principle: no injection exists from Fin a into Fin b when b < a -/
theorem no_inj_of_lt : ∀ (b a : Nat) (g : Fin a → Fin b),
    b < a → ¬ (∀ i j, g i = g j → i = j)
  | 0, a, g, hlt, _ => by
    have : 0 < a := hlt
    exact Nat.not_lt_zero _ (g ⟨0, this⟩).isLt
  | b + 1, a, g, hlt, hinj => by
    have ha : 1 ≤ a := by omega
    let last : Fin a := ⟨a - 1, by omega⟩
    have h_exists_top : ∃ x : Fin a, (g x).val = b := by
      by_cases h_no : ∀ x : Fin a, (g x).val ≠ b
      · exfalso
        let g' : Fin a → Fin b := fun x =>
          have hlt_b1 : (g x).val < b + 1 := (g x).isLt
          have hne_b : (g x).val ≠ b := h_no x
          ⟨(g x).val, by omega⟩
        apply no_inj_of_lt b a g' (by omega)
        intro i j hij
        have hval : (g i).val = (g j).val := congrArg Fin.val hij
        exact hinj i j (Fin.ext hval)
      · exact Classical.not_forall_not.mp h_no
    obtain ⟨w, hw⟩ := h_exists_top
    let g' : Fin (a - 1) → Fin b := fun i =>
      let idx : Fin a := if i.val < w.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
      have hidx_ne_w : idx ≠ w := by
        dsimp [idx]
        split
        · intro heq; have := congrArg Fin.val heq; omega
        · intro heq; have := congrArg Fin.val heq; omega
      have hval_ne_b : (g idx).val ≠ b := fun h =>
        hidx_ne_w (hinj idx w (Fin.ext (h.trans hw.symm)))
      have hval_lt : (g idx).val < b + 1 := (g idx).isLt
      ⟨(g idx).val, by omega⟩
    apply no_inj_of_lt b (a - 1) g' (by omega)
    intro i j hij
    let idxI : Fin a := if i.val < w.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
    let idxJ : Fin a := if j.val < w.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
    have hval : (g idxI).val = (g idxJ).val := congrArg Fin.val hij
    have hidx_eq : idxI = idxJ := hinj idxI idxJ (Fin.ext hval)
    have hidx_val : idxI.val = idxJ.val := congrArg Fin.val hidx_eq
    dsimp [idxI, idxJ] at hidx_val
    by_cases hi : i.val < w.val <;> by_cases hj : j.val < w.val
    · simp [hi, hj] at hidx_val; exact Fin.ext hidx_val
    · simp [hi, hj] at hidx_val; omega
    · simp [hi, hj] at hidx_val; omega
    · simp [hi, hj] at hidx_val; exact Fin.ext (by omega)
termination_by b => b

/-- Inductive Pigeonhole Principle: no injection exists from Fin (4 * n) into Fin (3 * n) for n >= 1 -/
theorem no_inj_four_mul_to_three_mul (k : Nat) (g : Fin (4 * (k + 1)) → Fin (3 * (k + 1))) :
    ¬ (∀ i j, g i = g j → i = j) :=
  no_inj_of_lt (3 * (k + 1)) (4 * (k + 1)) g (by omega)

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

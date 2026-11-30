namespace DiscreteTime7VL_ScaledInversion

/-! ### Scaled Preorder Inversion Paradox (4n x 3n != 3n x 4n) & 7n/12 Loop Identity
    Standalone Lean 4 Certificate (Init only, zero external dependencies, zero sorry) -/

/-- Classic Pigeonhole Principle: no injective function exists from `Fin a` to `Fin b` when `b < a`. -/
theorem no_inj_of_lt : ∀ (b a : Nat), b < a → ∀ (g : Fin a → Fin b), Function.Injective g → False
  | 0, a, hlt, g, _ =>
    have h0 : 0 < a := hlt
    Fin.elim0 (g ⟨0, h0⟩)
  | b + 1, 0, hlt, _, _ => by omega
  | b + 1, a + 1, hlt, g, hinj =>
    let last : Fin (a + 1) := ⟨a, Nat.lt_succ_self a⟩
    let g' : Fin a → Fin b := fun i =>
      let idx : Fin (a + 1) := ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      let y := g idx
      if hlt_y : y.val < b then
        ⟨y.val, hlt_y⟩
      else
        ⟨(g last).val, by
          have hne_idx : idx ≠ last := by
            intro heq
            have hval : idx.val = last.val := congrArg (fun x : Fin (a + 1) => x.val) heq
            dsimp [idx, last] at hval
            omega
          have hne_val : y.val ≠ (g last).val := by
            intro hval
            exact hne_idx (hinj (Fin.ext hval))
          have hy_lt : y.val < b + 1 := y.isLt
          have hlast_lt : (g last).val < b + 1 := (g last).isLt
          omega⟩
    have hinj' : Function.Injective g' := by
      intro i j hij
      let idxI : Fin (a + 1) := ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      let idxJ : Fin (a + 1) := ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      have hval : (g' i).val = (g' j).val := congrArg (fun x : Fin b => x.val) hij
      dsimp [g'] at hval
      by_cases hi_lt : (g idxI).val < b <;> by_cases hj_lt : (g idxJ).val < b
      · rw [dif_pos hi_lt, dif_pos hj_lt] at hval
        dsimp at hval
        have hidx_eq : idxI = idxJ := hinj (Fin.ext hval)
        have hival : idxI.val = idxJ.val := congrArg (fun x : Fin (a + 1) => x.val) hidx_eq
        exact Fin.ext hival
      · rw [dif_pos hi_lt, dif_neg hj_lt] at hval
        dsimp at hval
        have hidx_eq : idxI = last := hinj (Fin.ext hval)
        have hival : idxI.val = last.val := congrArg (fun x : Fin (a + 1) => x.val) hidx_eq
        dsimp [idxI, last] at hival
        omega
      · rw [dif_neg hi_lt, dif_pos hj_lt] at hval
        dsimp at hval
        have hidx_eq : last = idxJ := hinj (Fin.ext hval)
        have hjval : last.val = idxJ.val := congrArg (fun x : Fin (a + 1) => x.val) hidx_eq
        dsimp [idxJ, last] at hjval
        omega
      · have hi_eq_b : (g idxI).val = b := by
          have := (g idxI).isLt; omega
        have hj_eq_b : (g idxJ).val = b := by
          have := (g idxJ).isLt; omega
        have hidx_eq : idxI = idxJ := hinj (Fin.ext (hi_eq_b.trans hj_eq_b.symm))
        have hival : idxI.val = idxJ.val := congrArg (fun x : Fin (a + 1) => x.val) hidx_eq
        exact Fin.ext hival
    no_inj_of_lt b a (by omega) g' hinj'

/-- Inductive Pigeonhole Principle (`no_inj_four_mul_to_three_mul` in Theorem 1):
    No injection exists from `Fin (4 * n)` into `Fin (3 * n)` for any `n >= 1`. -/
theorem no_inj_four_mul_to_three_mul (n : Nat) (hn : n ≥ 1) :
    ∀ (g : Fin (4 * n) → Fin (3 * n)), Function.Injective g → False :=
  no_inj_of_lt (3 * n) (4 * n) (by omega)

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

/-- Scaled Topological Time Obstruction in `PreOrd` (`no_order_iso_scaled_4n_3n` in Theorem 1):
    For ANY scale `n >= 1`, `(4*n) x (3*n)` and `(3*n) x (4*n)` are non-isomorphic preorders. -/
theorem no_order_iso_scaled_4n_3n (n : Nat) (hn : n ≥ 1) :
    ¬ ∃ (f : ScaledBulkFlag n → ScaledDualBulkFlag n),
      ∀ a b : ScaledBulkFlag n, (scaledFlagLe a b ↔ scaledDualFlagLe (f a) (f b)) := by
  rintro ⟨f, hiff⟩
  have hfib : 0 < 3 * n := by omega
  let g : Fin (4 * n) → Fin (3 * n) := fun i =>
    (f ⟨i, ⟨0, hfib⟩⟩).base
  apply no_inj_four_mul_to_three_mul n hn g
  intro i j hij
  have hbase : scaledDualFlagLe (f ⟨i, ⟨0, hfib⟩⟩) (f ⟨j, ⟨0, hfib⟩⟩) := hij
  exact (hiff _ _).mpr hbase

/-- Standalone Fano Plane PG(2,2) flag definitions for self-contained CI verification -/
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

/-- Scaled 7n/12 Loop Asymmetry Identity (`scaled_four_thirds_loop_identity` in Theorem 1):
    `4 * (4 * n) - 3 * (3 * n) = 7 * n`, coupling arbitrary scale `n` to Fano points (7) and `|A_4|` (12). -/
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

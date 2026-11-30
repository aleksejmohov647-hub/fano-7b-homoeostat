/-
  DiscreteTime7VL_ScaledInversion_Addon.lean
  Formal verification of scaled order-isomorphism obstruction (4n x 3n and 3n x 4n)
  and the 7n/12 Fano-H12 loop identity in Lean 4 (zero external dependencies).
-/

namespace DiscreteTime7VL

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
            have hval := congrArg Fin.val heq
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
      have hval : (g' i).val = (g' j).val := congrArg Fin.val hij
      dsimp [g'] at hval
      split at hval
      · rename_i hi_lt
        split at hval
        · rename_i hj_lt
          dsimp at hval
          have hidx_eq : idxI = idxJ := hinj (Fin.ext hval)
          have hival : i.val = j.val := congrArg Fin.val hidx_eq
          exact Fin.ext hival
        · rename_i hj_ge
          dsimp at hval
          have hidx_eq : idxI = last := hinj (Fin.ext hval)
          have hival : i.val = a := congrArg Fin.val hidx_eq
          omega
      · rename_i hi_ge
        split at hval
        · rename_i hj_lt
          dsimp at hval
          have hidx_eq : last = idxJ := hinj (Fin.ext hval)
          have hjval : a = j.val := congrArg Fin.val hidx_eq
          omega
        · rename_i hj_ge
          have hi_eq_b : (g idxI).val = b := by
            have := (g idxI).isLt; omega
          have hj_eq_b : (g idxJ).val = b := by
            have := (g idxJ).isLt; omega
          have hidx_eq : idxI = idxJ := hinj (Fin.ext (hi_eq_b.trans hj_eq_b.symm))
          have hival : i.val = j.val := congrArg Fin.val hidx_eq
          exact Fin.ext hival
    no_inj_of_lt b a (by omega) g' hinj'

/-- No injective map exists from `Fin (4 * n)` into `Fin (3 * n)` for any `n >= 1`. -/
theorem no_inj_four_mul_to_three_mul (n : Nat) (hn : 1 ≤ n) :
    ∀ (g : Fin (4 * n) → Fin (3 * n)), Function.Injective g → False :=
  no_inj_of_lt (3 * n) (4 * n) (by omega)

/-- Scaled Order-Isomorphism Obstruction: no bijection exists between `Fin (4 * n)` and `Fin (3 * n)` for `n >= 1`. -/
theorem no_order_iso_scaled_4n_3n (n : Nat) (hn : 1 ≤ n) :
    ¬ ∃ (f : Fin (4 * n) → Fin (3 * n)) (g : Fin (3 * n) → Fin (4 * n)),
      (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) := by
  rintro ⟨f, g, hgf, _⟩
  have hinj : Function.Injective f := by
    intro x₁ x₂ h
    have := congrArg g h
    simpa [hgf] using this
  exact no_inj_four_mul_to_three_mul n hn f hinj

/-- Scaled 7n/12 Fano-H12 Loop Identity: `(4n + 3n) / 12n = 7 / 12` in exact natural cross-multiplication. -/
theorem scaled_four_thirds_loop_identity (n : Nat) :
    (4 * n + 3 * n) * 12 = 7 * (12 * n) := by
  omega

end DiscreteTime7VL

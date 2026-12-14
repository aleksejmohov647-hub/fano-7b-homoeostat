/-!
  Kritov_03d3b6_SoNBasisCommutator.lean (v3)
  Elementary Rotation Generators J_{ab} & Lie Bracket [J_{uv}, J_{vw}] = J_{uw}
  Pure Lean 4 (Init only, zero Mathlib, zero sorry, zero custom axioms)
-/

namespace Kritov03d3b6

def matMul {N : Nat} (A B : Fin N → Fin N → Int) (i j : Fin N) : Int :=
  (List.finRange N).foldl (fun acc m => acc + A i m * B m j) 0

def lieBracket {N : Nat} (A B : Fin N → Fin N → Int) (i j : Fin N) : Int :=
  matMul A B i j - matMul B A i j

/-- Kronecker delta `δ i j : Int`. -/
def delta {N : Nat} (i j : Fin N) : Int :=
  if i = j then 1 else 0

/-- Elementary rotation generator `J u v = E_{u,v} - E_{v,u}` in `so(N)`. -/
def J {N : Nat} (u v i j : Fin N) : Int :=
  delta u i * delta v j - delta v i * delta u j

theorem J_skew {N : Nat} (u v i j : Fin N) :
    J u v i j = - J u v j i := by
  unfold J delta
  split <;> split <;> split <;> split <;> first | contradiction | omega

theorem J_antisymm {N : Nat} (u v i j : Fin N) :
    J v u i j = - J u v i j := by
  unfold J delta
  split <;> split <;> split <;> split <;> first | contradiction | omega

theorem J_diag_zero {N : Nat} (u i j : Fin N) :
    J u u i j = 0 := by
  unfold J
  omega

/-- Self-contained proof that injective `map` preserves `List.Nodup`. -/
theorem nodup_map_inj {α β : Type} (f : α → β) (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨hx, hxs⟩
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_inj f hinj hxs⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    have hyx : y = x := hinj y x hfy
    exact hx (hyx ▸ hy)

/-- Self-contained proof that `List.finRange N` has no duplicates and contains every `v : Fin N`. -/
theorem mem_finRange_aux : ∀ (N : Nat) (v : Fin N), v ∈ List.finRange N
  | 0, v => Fin.elim0 v
  | n + 1, ⟨0, _⟩ => by
    simp [List.finRange_succ]
  | n + 1, ⟨k + 1, hk⟩ => by
    simp only [List.finRange_succ, List.mem_cons, List.mem_map]
    right
    refine ⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩, mem_finRange_aux n _, rfl⟩

theorem nodup_finRange_aux : ∀ (N : Nat), (List.finRange N).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
    rw [List.finRange_succ, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨x, _, hx⟩
      injection hx
    · exact nodup_map_inj Fin.succ
        (fun a b h => Fin.ext (Nat.succ.inj (Fin.val_eq_of_eq h)))
        (nodup_finRange_aux n)

/-- Helper: `foldl` where at most one index `k ∈ l` contributes `f k` and all others contribute `0`. -/
theorem foldl_single_hit {α : Type} [DecidableEq α] (l : List α) (k : α) (f : α → Int) (init : Int)
    (hmem : k ∈ l) (hnodup : l.Nodup)
    (hzero : ∀ m, m ≠ k → f m = 0) :
    l.foldl (fun acc m => acc + f m) init = init + f k := by
  induction l generalizing init with
  | nil => cases hmem
  | cons x xs ih =>
    rw [List.foldl_cons]
    have hnd : x ∉ xs ∧ xs.Nodup := List.nodup_cons.mp hnodup
    by_cases hxk : x = k
    · subst hxk
      have hrest : ∀ m ∈ xs, f m = 0 := by
        intro m hm
        apply hzero m
        intro hmx
        exact hnd.1 (hmx ▸ hm)
      have hfold0 : ∀ (ys : List α) (c : Int), (∀ m ∈ ys, f m = 0) →
          ys.foldl (fun acc m => acc + f m) c = c := by
        intro ys
        induction ys with
        | nil => intro c _; rfl
        | cons y ys' ihy =>
          intro c hy
          rw [List.foldl_cons, hy y (List.mem_cons_self ..), Int.add_zero]
          exact ihy c (fun m hm => hy m (List.mem_cons_of_mem y hm))
      exact hfold0 xs (init + f x) hrest
    · have hmem' : k ∈ xs := by
        rcases List.mem_cons.mp hmem with h1 | h2
        · exact absurd h1.symm hxk
        · exact h2
      rw [ih (init + f x) hmem' hnd.2, hzero x hxk]
      omega

/-- Matrix multiplication of `J u v` and `J v w` for distinct `u, v, w`:
    `(J u v * J v w) i j = δ u i * δ w j`. -/
theorem matMul_J_adj {N : Nat} (u v w : Fin N)
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) (i j : Fin N) :
    matMul (J u v) (J v w) i j = delta u i * delta w j := by
  unfold matMul
  rw [foldl_single_hit (List.finRange N) v
    (fun m => J u v i m * J v w m j) 0
    (mem_finRange_aux N v) (nodup_finRange_aux N)]
  · unfold J delta
    split <;> split <;> split <;> split <;> first | contradiction | omega
  · intro m hmv
    unfold J delta
    split <;> split <;> split <;> split <;> first | contradiction | omega

/-- Matrix multiplication in reverse order `(J v w * J u v) i j = δ w i * δ u j` for distinct `u, v, w`. -/
theorem matMul_J_adj_rev {N : Nat} (u v w : Fin N)
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) (i j : Fin N) :
    matMul (J v w) (J u v) i j = delta w i * delta u j := by
  unfold matMul
  rw [foldl_single_hit (List.finRange N) v
    (fun m => J v w i m * J u v m j) 0
    (mem_finRange_aux N v) (nodup_finRange_aux N)]
  · unfold J delta
    split <;> split <;> split <;> split <;> first | contradiction | omega
  · intro m hmv
    unfold J delta
    split <;> split <;> split <;> split <;> first | contradiction | omega

/-- Fundamental Lie Bracket Edge Composition Theorem for `so(N)`:
    `[J_{uv}, J_{vw}] = J_{uw}` for any three distinct vertices `u, v, w : Fin N`. -/
theorem lieBracket_J_adj {N : Nat} (u v w : Fin N)
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) (i j : Fin N) :
    lieBracket (J u v) (J v w) i j = J u w i j := by
  unfold lieBracket
  rw [matMul_J_adj u v w huv hvw huw i j,
      matMul_J_adj_rev u v w huv hvw huw i j]
  unfold J
  omega

end Kritov03d3b6

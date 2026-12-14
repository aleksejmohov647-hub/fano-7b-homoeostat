/-!
  Kritov_03d3b6_SoNBasisCommutator.lean (v11)
  Elementary Rotation Generators J_{ab}, Lie Bracket [J_{uv}, J_{vw}] = J_{uw}, & Lie Span Closure
  Pure Lean 4 (Init only, zero Mathlib, zero sorry, zero custom axioms)
-/

namespace Kritov03d3b6

def sumNat : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumNat k f + f k

theorem sumNat_single (k target : Nat) (f : Nat → Int)
    (ht : target < k) (hzero : ∀ m, m < k → m ≠ target → f m = 0) :
    sumNat k f = f target := by
  induction k with
  | zero => exact absurd ht (Nat.not_lt_zero target)
  | succ n ih =>
    unfold sumNat
    by_cases hnt : n = target
    · subst hnt
      have hpre : ∀ m, m < n → f m = 0 := fun m hm =>
        hzero m (Nat.lt_succ_of_lt hm) (Nat.ne_of_lt hm)
      have hsum0 : ∀ (r : Nat), (∀ m, m < r → f m = 0) → sumNat r f = 0 := by
        intro r
        induction r with
        | zero => intro _; rfl
        | succ m' ihm =>
          intro hr
          unfold sumNat
          rw [ihm (fun x hx => hr x (Nat.lt_succ_of_lt hx)), hr m' (Nat.lt_succ_self m')]
          rfl
      rw [hsum0 n hpre, Int.zero_add]
    · have ht' : target < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ht) (Ne.symm hnt)
      rw [ih ht' (fun m hm hne => hzero m (Nat.lt_succ_of_lt hm) hne),
          hzero n (Nat.lt_succ_self n) hnt, Int.add_zero]

def matMul {N : Nat} (A B : Fin N → Fin N → Int) (i j : Fin N) : Int :=
  sumNat N (fun m => if hm : m < N then A i ⟨m, hm⟩ * B ⟨m, hm⟩ j else 0)

def lieBracket {N : Nat} (A B : Fin N → Fin N → Int) (i j : Fin N) : Int :=
  matMul A B i j - matMul B A i j

def matNeg {N : Nat} (A : Fin N → Fin N → Int) (i j : Fin N) : Int :=
  - A i j

/-- Elementary rotation generator `J u v = E_{u,v} - E_{v,u}` (zero when `u = v`). -/
def J {N : Nat} (u v i j : Fin N) : Int :=
  if u = v then 0
  else if u = i ∧ v = j then 1
  else if v = i ∧ u = j then -1
  else 0

theorem J_skew {N : Nat} (u v i j : Fin N) :
    J u v i j = - J u v j i := by
  unfold J
  by_cases huv : u = v
  · rw [ite_eq_left huv]; rfl
  · rw [ite_eq_right huv]
    by_cases h1 : u = i ∧ v = j
    · rcases h1 with ⟨rfl, rfl⟩
      rw [ite_eq_left (⟨rfl, rfl⟩ : u = u ∧ v = v),
          ite_eq_right (fun (h : u = v ∧ v = u) => huv h.1),
          ite_eq_left (⟨rfl, rfl⟩ : v = v ∧ u = u)]
      rfl
    · by_cases h2 : v = i ∧ u = j
      · rcases h2 with ⟨rfl, rfl⟩
        rw [ite_eq_right h1,
            ite_eq_left (⟨rfl, rfl⟩ : v = v ∧ u = u),
            ite_eq_left (⟨rfl, rfl⟩ : u = u ∧ v = v)]
        rfl
      · have h1' : ¬ (u = j ∧ v = i) := fun ⟨a, b⟩ => h2 ⟨b, a⟩
        have h2' : ¬ (v = j ∧ u = i) := fun ⟨a, b⟩ => h1 ⟨b, a⟩
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1', ite_eq_right h2']
        rfl

theorem J_antisymm {N : Nat} (u v i j : Fin N) :
    J v u i j = - J u v i j := by
  unfold J
  by_cases huv : u = v
  · subst huv; rw [ite_eq_left (rfl : u = u)]; rfl
  · have hvu : v ≠ u := Ne.symm huv
    rw [ite_eq_right hvu, ite_eq_right huv]
    by_cases h1 : u = i ∧ v = j
    · rcases h1 with ⟨rfl, rfl⟩
      rw [ite_eq_right (fun (h : v = u ∧ u = v) => hvu h.1),
          ite_eq_left (⟨rfl, rfl⟩ : u = u ∧ v = v),
          ite_eq_left (⟨rfl, rfl⟩ : u = u ∧ v = v)]
      rfl
    · by_cases h2 : v = i ∧ u = j
      · rcases h2 with ⟨rfl, rfl⟩
        rw [ite_eq_left (⟨rfl, rfl⟩ : v = v ∧ u = u),
            ite_eq_right h1,
            ite_eq_left (⟨rfl, rfl⟩ : v = v ∧ u = u)]
        rfl
      · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h1, ite_eq_right h2]
        rfl

theorem J_diag_zero {N : Nat} (u i j : Fin N) :
    J u u i j = 0 := by
  unfold J
  rw [ite_eq_left (rfl : u = u)]

theorem matMul_J_adj {N : Nat} (u v w : Fin N)
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) (i j : Fin N) :
    matMul (J u v) (J v w) i j = if u = i ∧ w = j then 1 else 0 := by
  unfold matMul
  rw [sumNat_single N v.val _ v.isLt]
  · split
    · have hv_eq : (⟨v.val, v.isLt⟩ : Fin N) = v := rfl
      rw [hv_eq]
      unfold J
      rw [ite_eq_right huv, ite_eq_right hvw]
      by_cases hui : u = i
      · subst hui
        rw [ite_eq_left (⟨rfl, rfl⟩ : u = u ∧ v = v)]
        by_cases hwj : w = j
        · subst hwj
          rw [ite_eq_left (⟨rfl, rfl⟩ : v = v ∧ w = w),
              ite_eq_left (⟨rfl, rfl⟩ : u = u ∧ w = w)]
          rfl
        · rw [ite_eq_right (fun (h : v = v ∧ w = j) => hwj h.2),
              ite_eq_right (fun (h : w = v ∧ v = j) => hvw h.1.symm),
              ite_eq_right (fun (h : u = u ∧ w = j) => hwj h.2)]
          rfl
      · rw [ite_eq_right (fun (h : u = i ∧ v = v) => hui h.1),
            ite_eq_right (fun (h : v = i ∧ u = v) => huv h.2),
            ite_eq_right (fun (h : u = i ∧ w = j) => hui h.1)]
        omega
    · next hnot => exact absurd v.isLt hnot
  · intro m hm hmv
    split
    · unfold J
      have hvm : v ≠ ⟨m, hm⟩ := fun h => hmv (congrArg Fin.val h).symm
      rw [ite_eq_right huv, ite_eq_right hvw,
          ite_eq_right (fun (h : u = i ∧ v = ⟨m, hm⟩) => hvm h.2),
          ite_eq_right (fun (h : v = i ∧ u = ⟨m, hm⟩) => huv (h.2.trans hvm.symm))]
      omega
    · next hnot => exact absurd hm hnot

theorem matMul_J_adj_rev {N : Nat} (u v w : Fin N)
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) (i j : Fin N) :
    matMul (J v w) (J u v) i j = if w = i ∧ u = j then 1 else 0 := by
  unfold matMul
  rw [sumNat_single N v.val _ v.isLt]
  · split
    · have hv_eq : (⟨v.val, v.isLt⟩ : Fin N) = v := rfl
      rw [hv_eq]
      unfold J
      rw [ite_eq_right hvw, ite_eq_right huv]
      by_cases hwi : w = i
      · subst hwi
        rw [ite_eq_left (⟨rfl, rfl⟩ : w = w ∧ v = v)]
        by_cases huj : u = j
        · subst huj
          rw [ite_eq_left (⟨rfl, rfl⟩ : u = u ∧ v = v),
              ite_eq_left (⟨rfl, rfl⟩ : w = w ∧ u = u)]
          rfl
        · rw [ite_eq_right (fun (h : u = v ∧ v = j) => huv h.1),
              ite_eq_right (fun (h : v = v ∧ u = j) => huj h.2),
              ite_eq_right (fun (h : w = w ∧ u = j) => huj h.2)]
          rfl
      · rw [ite_eq_right (fun (h : w = i ∧ v = v) => hwi h.1),
            ite_eq_right (fun (h : v = i ∧ w = v) => hvw h.2),
            ite_eq_right (fun (h : w = i ∧ u = j) => hwi h.1)]
        omega
    · next hnot => exact absurd v.isLt hnot
  · intro m hm hmv
    split
    · unfold J
      have hvm : v ≠ ⟨m, hm⟩ := fun h => hmv (congrArg Fin.val h).symm
      rw [ite_eq_right hvw, ite_eq_right huv,
          ite_eq_right (fun (h : v = i ∧ w = ⟨m, hm⟩) => hvw (h.2.trans hvm.symm)),
          ite_eq_right (fun (h : w = i ∧ v = ⟨m, hm⟩) => hvm h.2)]
      omega
    · next hnot => exact absurd hm hnot

/-- Fundamental Lie Bracket Edge Composition Theorem (entrywise):
    `[J_{uv}, J_{vw}] = J_{uw}` for any three distinct vertices `u, v, w : Fin N`. -/
theorem lieBracket_J_adj {N : Nat} (u v w : Fin N)
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) (i j : Fin N) :
    lieBracket (J u v) (J v w) i j = J u w i j := by
  unfold lieBracket
  rw [matMul_J_adj u v w huv hvw huw i j,
      matMul_J_adj_rev u v w huv hvw huw i j]
  unfold J
  rw [ite_eq_right huw]
  by_cases h1 : u = i ∧ w = j
  · rcases h1 with ⟨rfl, rfl⟩
    rw [ite_eq_left (⟨rfl, rfl⟩ : u = u ∧ w = w),
        ite_eq_right (fun (h : w = u ∧ u = w) => huw h.1.symm),
        ite_eq_left (⟨rfl, rfl⟩ : u = u ∧ w = w)]
    rfl
  · by_cases h2 : w = i ∧ u = j
    · rcases h2 with ⟨rfl, rfl⟩
      rw [ite_eq_right (fun (h : u = w ∧ w = u) => huw h.1),
          ite_eq_left (⟨rfl, rfl⟩ : w = w ∧ u = u),
          ite_eq_left (⟨rfl, rfl⟩ : w = w ∧ u = u)]
      rfl
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]
      rfl

/-- Matrix-level equality `[J_{uv}, J_{vw}] = J_{uw}`. -/
theorem lieBracket_J_adj_mat {N : Nat} (u v w : Fin N)
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    lieBracket (J u v) (J v w) = J u w := by
  funext i j
  exact lieBracket_J_adj u v w huv hvw huw i j

/-- Inductive Lie closure of a generating edge set `edges : List (Fin N × Fin N)`. -/
inductive InLieSpan {N : Nat} (edges : List (Fin N × Fin N)) :
    (Fin N → Fin N → Int) → Prop
  | base {u v : Fin N} : (u, v) ∈ edges → InLieSpan edges (J u v)
  | neg {A : Fin N → Fin N → Int} : InLieSpan edges A → InLieSpan edges (matNeg A)
  | bracket {A B : Fin N → Fin N → Int} :
      InLieSpan edges A → InLieSpan edges B → InLieSpan edges (lieBracket A B)

theorem inLieSpan_edge_symm {N : Nat} (edges : List (Fin N × Fin N)) {u v : Fin N}
    (h : InLieSpan edges (J u v)) : InLieSpan edges (J v u) := by
  rw [J_antisymm_mat u v]
  exact InLieSpan.neg h

theorem inLieSpan_edge_trans {N : Nat} (edges : List (Fin N × Fin N)) {u v w : Fin N}
    (huv_span : InLieSpan edges (J u v))
    (hvw_span : InLieSpan edges (J v w)) :
    InLieSpan edges (J u w) := by
  by_cases huv : u = v
  · subst huv; exact hvw_span
  · by_cases hvw : v = w
    · subst hvw; exact huv_span
    · by_cases huw : u = w
      · subst huw
        have h_zero : lieBracket (J u v) (J u v) = J u u := by
          funext i j
          unfold lieBracket
          rw [J_diag_zero u i j]
          omega
        rw [← h_zero]
        exact InLieSpan.bracket huv_span huv_span
      · rw [← lieBracket_J_adj_mat u v w huv hvw huw]
        exact InLieSpan.bracket huv_span hvw_span

end Kritov03d3b6

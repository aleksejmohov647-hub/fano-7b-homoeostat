/-!
  Kritov_03d3b6_SoNBasisCommutator.lean (v6)
  Elementary Rotation Generators J_{ab} & Lie Bracket [J_{uv}, J_{vw}] = J_{uw}
  Pure Lean 4 (Init only, zero Mathlib, zero sorry, zero custom axioms)
-/

namespace Kritov03d3b6

/-- Recursive sum of `f : Nat → Int` over `0 .. k - 1`. -/
def sumNat : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumNat k f + f k

/-- If `f m = 0` for all `m < k` with `m ≠ target`, and `target < k`, then `sumNat k f = f target`. -/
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

/-- Matrix multiplication of `N × N` integer matrices via `sumNat`. -/
def matMul {N : Nat} (A B : Fin N → Fin N → Int) (i j : Fin N) : Int :=
  sumNat N (fun m =>
    if hm : m < N then A i ⟨m, hm⟩ * B ⟨m, hm⟩ j else 0)

/-- Lie bracket `[A, B] = A * B - B * A`. -/
def lieBracket {N : Nat} (A B : Fin N → Fin N → Int) (i j : Fin N) : Int :=
  matMul A B i j - matMul B A i j

/-- Elementary rotation generator `J u v = E_{u,v} - E_{v,u}` in `so(N)` without products of deltas. -/
def J {N : Nat} (u v i j : Fin N) : Int :=
  if u = i ∧ v = j then 1
  else if v = i ∧ u = j then -1
  else 0

theorem J_skew {N : Nat} (u v i j : Fin N) :
    J u v i j = - J u v j i := by
  unfold J
  by_cases h1 : u = i ∧ v = j
  · rcases h1 with ⟨rfl, rfl⟩
    by_cases huv : u = v
    · subst huv
      rw [if_pos ⟨rfl, rfl⟩]
      rfl
    · have h2 : ¬ (v = u ∧ u = v) := fun ⟨a, _⟩ => huv a.symm
      rw [if_pos ⟨rfl, rfl⟩, if_neg (fun ⟨a, _⟩ => huv a), if_pos ⟨rfl, rfl⟩]
      rfl
  · by_cases h2 : v = i ∧ u = j
    · rcases h2 with ⟨rfl, rfl⟩
      by_cases huv : u = v
      · subst huv
        exact absurd ⟨rfl, rfl⟩ h1
      · have h1' : ¬ (v = u ∧ u = v) := fun ⟨a, _⟩ => huv a.symm
        rw [if_neg h1, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩]
        rfl
    · have h1' : ¬ (u = j ∧ v = i) := fun ⟨a, b⟩ => h2 ⟨b, a⟩
      have h2' : ¬ (v = j ∧ u = i) := fun ⟨a, b⟩ => h1 ⟨b, a⟩
      rw [if_neg h1, if_neg h2, if_neg h1', if_neg h2']
      rfl

theorem J_antisymm {N : Nat} (u v i j : Fin N) :
    J v u i j = - J u v i j := by
  unfold J
  by_cases h1 : u = i ∧ v = j
  · rcases h1 with ⟨rfl, rfl⟩
    by_cases huv : u = v
    · subst huv
      rw [if_pos ⟨rfl, rfl⟩]
      rfl
    · have h2 : ¬ (v = u ∧ u = v) := fun ⟨a, _⟩ => huv a.symm
      rw [if_neg h2, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩]
      rfl
  · by_cases h2 : v = i ∧ u = j
    · rcases h2 with ⟨rfl, rfl⟩
      by_cases huv : u = v
      · subst huv
        exact absurd ⟨rfl, rfl⟩ h1
      · rw [if_pos ⟨rfl, rfl⟩, if_neg h1, if_pos ⟨rfl, rfl⟩]
        rfl
    · rw [if_neg h2, if_neg h1, if_neg h1, if_neg h2]
      rfl

theorem J_diag_zero {N : Nat} (u i j : Fin N) :
    J u u i j = 0 := by
  unfold J
  by_cases h : u = i ∧ u = j
  · rw [if_pos h]
    omega
  · rw [if_neg h, if_neg h]

theorem matMul_J_adj {N : Nat} (u v w : Fin N)
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) (i j : Fin N) :
    matMul (J u v) (J v w) i j = if u = i ∧ w = j then 1 else 0 := by
  unfold matMul
  rw [sumNat_single N v.val _ v.isLt]
  · rw [dif_pos v.isLt]
    unfold J
    by_cases hui : u = i
    · subst hui
      have hvi : ¬ (v = u ∧ u = v) := fun ⟨a, _⟩ => huv a.symm
      rw [if_pos ⟨rfl, rfl⟩]
      by_cases hwj : w = j
      · subst hwj
        rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩]
        rfl
      · have hvwj : ¬ (v = v ∧ w = j) := fun ⟨_, b⟩ => hwj b
        have hwvj : ¬ (w = v ∧ v = j) := fun ⟨a, _⟩ => hvw a.symm
        have huwj : ¬ (u = u ∧ w = j) := fun ⟨_, b⟩ => hwj b
        rw [if_neg hvwj, if_neg hwvj, if_neg huwj]
        rfl
    · have huiv : ¬ (u = i ∧ v = v) := fun ⟨a, _⟩ => hui a
      have hviu : ¬ (v = i ∧ u = v) := fun ⟨_, b⟩ => huv b
      have huwi : ¬ (u = i ∧ w = j) := fun ⟨a, _⟩ => hui a
      rw [if_neg huiv, if_neg hviu, if_neg huwi]
      omega
  · intro m hm hmv
    rw [dif_pos hm]
    unfold J
    have hvm : v ≠ ⟨m, hm⟩ := fun h => hmv (congrArg Fin.val h)
    have h1 : ¬ (u = i ∧ v = ⟨m, hm⟩) := fun ⟨_, b⟩ => hvm b
    have h2 : ¬ (v = i ∧ u = ⟨m, hm⟩) := fun ⟨_, b⟩ => huv (b.trans hvm.symm)
    rw [if_neg h1, if_neg h2]
    omega

theorem matMul_J_adj_rev {N : Nat} (u v w : Fin N)
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) (i j : Fin N) :
    matMul (J v w) (J u v) i j = if w = i ∧ u = j then 1 else 0 := by
  unfold matMul
  rw [sumNat_single N v.val _ v.isLt]
  · rw [dif_pos v.isLt]
    unfold J
    by_cases hwi : w = i
    · subst hwi
      rw [if_pos ⟨rfl, rfl⟩]
      by_cases huj : u = j
      · subst huj
        rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩]
        rfl
      · have huvj : ¬ (u = v ∧ v = j) := fun ⟨a, _⟩ => huv a
        have hvuj : ¬ (v = v ∧ u = j) := fun ⟨_, b⟩ => huj b
        have hwuj : ¬ (w = w ∧ u = j) := fun ⟨_, b⟩ => huj b
        rw [if_neg huvj, if_neg hvuj, if_neg hwuj]
        rfl
    · have hwiv : ¬ (w = i ∧ v = v) := fun ⟨a, _⟩ => hwi a
      have hviw : ¬ (v = i ∧ w = v) := fun ⟨_, b⟩ => hvw b
      have hwui : ¬ (w = i ∧ u = j) := fun ⟨a, _⟩ => hwi a
      rw [if_neg hwiv, if_neg hviw, if_neg hwui]
      omega
  · intro m hm hmv
    rw [dif_pos hm]
    unfold J
    have hvm : v ≠ ⟨m, hm⟩ := fun h => hmv (congrArg Fin.val h)
    have h1 : ¬ (v = i ∧ w = ⟨m, hm⟩) := fun ⟨_, b⟩ => hvw (b.trans hvm.symm)
    have h2 : ¬ (w = i ∧ v = ⟨m, hm⟩) := fun ⟨_, b⟩ => hvm b
    rw [if_neg h1, if_neg h2]
    omega

/-- Fundamental Lie Bracket Edge Composition Theorem for `so(N)`:
    `[J_{uv}, J_{vw}] = J_{uw}` for any three distinct vertices `u, v, w : Fin N`. -/
theorem lieBracket_J_adj {N : Nat} (u v w : Fin N)
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) (i j : Fin N) :
    lieBracket (J u v) (J v w) i j = J u w i j := by
  unfold lieBracket
  rw [matMul_J_adj u v w huv hvw huw i j,
      matMul_J_adj_rev u v w huv hvw huw i j]
  unfold J
  by_cases h1 : u = i ∧ w = j
  · rcases h1 with ⟨rfl, rfl⟩
    have h2 : ¬ (w = u ∧ u = w) := fun ⟨a, _⟩ => huw a.symm
    rw [if_pos ⟨rfl, rfl⟩, if_neg h2, if_pos ⟨rfl, rfl⟩]
    rfl
  · by_cases h2 : w = i ∧ u = j
    · rcases h2 with ⟨rfl, rfl⟩
      rw [if_neg h1, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩]
      rfl
    · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
      rfl

end Kritov03d3b6

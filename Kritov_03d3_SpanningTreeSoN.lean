/-!
  Kritov_03d3_SpanningTreeSoN.lean — General Spanning Tree Theorem for so(N)
  Pure Lean 4 (Init only, zero Mathlib, zero sorry, zero custom axioms)
-/

namespace Kritov03d3

def kron {N : Nat} (a b : Fin N) : Int :=
  if a = b then 1 else 0

def bivector {N : Nat} (i j u v : Fin N) : Int :=
  kron i u * kron j v - kron j u * kron i v

def matMul {N : Nat} (A B : Fin N → Fin N → Int) (u v : Fin N) : Int :=
  (List.finRange N).foldl (fun acc m => acc + A u m * B m v) 0

def lieBracket {N : Nat} (A B : Fin N → Fin N → Int) (u v : Fin N) : Int :=
  matMul A B u v - matMul B A u v

theorem bivector_antisymm {N : Nat} (i j u v : Fin N) :
    bivector i j u v = - bivector j i u v := by
  unfold bivector kron
  by_cases h1 : i = u <;> by_cases h2 : j = v <;>
  by_cases h3 : i = v <;> by_cases h4 : j = u <;>
  simp_all <;> omega

theorem bivector_skew {N : Nat} (i j u v : Fin N) :
    bivector i j u v = - bivector i j v u := by
  unfold bivector kron
  by_cases h1 : i = u <;> by_cases h2 : j = v <;>
  by_cases h3 : i = v <;> by_cases h4 : j = u <;>
  simp_all <;> omega

/-- Linear independence / Kronecker-dual evaluation for upper-triangular pairs `i < j, u < v`:
    `B(i, j)_{u, v} = 1` if `i = u ∧ j = v`, and `0` otherwise. -/
theorem bivector_upper_dual {N : Nat} (i j u v : Fin N)
    (hij : i.val < j.val) (huv : u.val < v.val) :
    bivector i j u v = if i = u ∧ j = v then 1 else 0 := by
  unfold bivector kron
  by_cases hiu : i = u <;> by_cases hjv : j = v
  · subst hiu; subst hjv
    have hne : u ≠ v := fun h => by rw [h] at huv; omega
    simp [hne]
  · subst hiu
    have hju : j ≠ u := fun h => by rw [h] at hij; omega
    simp [hjv, hju]
  · subst hjv
    have hiv : i ≠ v := fun h => by rw [h] at hij; omega
    simp [hiu, hiv]
  · simp [hiu, hjv]

theorem foldl_add_init {α : Type} (g : α → Int) (l : List α) (c : Int) :
    l.foldl (fun acc m => acc + g m) c = c + l.foldl (fun acc m => acc + g m) 0 := by
  induction l generalizing c with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (c + g x), ih (0 + g x)]
    omega

theorem foldl_kron_zero {N : Nat} (f : Fin N → Int) (a : Fin N) :
    ∀ (l : List (Fin N)), (∀ m ∈ l, m ≠ a) →
      l.foldl (fun acc m => acc + f m * kron a m) 0 = 0 := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro hall
    have hxa : x ≠ a := hall x (List.mem_cons_self ..)
    have hax : ¬ (a = x) := fun h => hxa h.symm
    simp only [List.foldl_cons, kron, hax, ↓reduceIte, Int.mul_zero, Int.add_zero]
    exact ih (fun m hm => hall m (List.mem_cons_of_mem x hm))

theorem foldl_kron_unique {N : Nat} (f : Fin N → Int) (a : Fin N) :
    ∀ (l : List (Fin N)), a ∈ l → l.Nodup →
      l.foldl (fun acc m => acc + f m * kron a m) 0 = f a := by
  intro l
  induction l with
  | nil => intro hmem; simp at hmem
  | cons x xs ih =>
    intro hmem hnd
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    rw [foldl_add_init (fun m => f m * kron a m) xs]
    by_cases hax : a = x
    · subst hax
      have hzero := foldl_kron_zero f a xs (fun m hm hma => hnd.1 (hma ▸ hm))
      rw [hzero]
      simp [kron]
    · have hmem' : a ∈ xs := by
        cases List.mem_cons.mp hmem with
        | inl h => exact absurd h hax
        | inr h => exact h
      rw [ih hmem' hnd.2]
      simp [kron, hax]

theorem sum_kron_right {N : Nat} (f : Fin N → Int) (a : Fin N) :
    (List.finRange N).foldl (fun acc m => acc + f m * kron a m) 0 = f a := by
  have hmem : a ∈ List.finRange N := List.mem_finRange a
  have hnodup : (List.finRange N).Nodup := by
    rw [List.finRange, List.nodup_ofFn]
    intro i j hij
    exact hij
  exact foldl_kron_unique f a (List.finRange N) hmem hnodup

theorem matMul_bivector_closed {N : Nat} (i j k u v : Fin N) :
    matMul (bivector i j) (bivector j k) u v =
      kron i u * kron j j * kron k v - kron i u * kron k j * kron j v -
      kron j u * kron j i * kron k v + kron j u * kron k i * kron j v := by
  unfold matMul bivector
  have hsplit : ∀ (g1 g2 g3 g4 : Fin N → Int) (l : List (Fin N)) (init : Int),
      l.foldl (fun acc m => acc + (g1 m - g2 m - g3 m + g4 m)) init =
      init + l.foldl (fun a m => a + g1 m) 0 - l.foldl (fun a m => a + g2 m) 0 -
      l.foldl (fun a m => a + g3 m) 0 + l.foldl (fun a m => a + g4 m) 0 := by
    intro g1 g2 g3 g4 l
    induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons]
      rw [ih, foldl_add_init g1 xs, foldl_add_init g2 xs,
          foldl_add_init g3 xs, foldl_add_init g4 xs]
      omega
  have hrw :
      (List.finRange N).foldl
        (fun acc m => acc + (kron i u * kron j m - kron j u * kron i m) *
          (kron j m * kron k v - kron k m * kron j v)) 0 =
      (List.finRange N).foldl
        (fun acc m => acc +
          (((kron i u * kron k v) * kron j m) * kron j m -
           ((kron i u * kron j v) * kron j m) * kron k m -
           ((kron j u * kron k v) * kron i m) * kron j m +
           ((kron j u * kron j v) * kron i m) * kron k m)) 0 := by
    congr 1; funext acc m
    unfold kron
    by_cases h1 : i = u <;> by_cases h2 : j = m <;>
    by_cases h3 : j = u <;> by_cases h4 : i = m <;>
    by_cases h5 : k = v <;> by_cases h6 : k = m <;>
    by_cases h7 : j = v <;> simp_all
  rw [hrw, hsplit,
      sum_kron_right (fun m => (kron i u * kron k v) * kron j m) j,
      sum_kron_right (fun m => (kron i u * kron j v) * kron j m) k,
      sum_kron_right (fun m => (kron j u * kron k v) * kron i m) j,
      sum_kron_right (fun m => (kron j u * kron j v) * kron i m) k]
  unfold kron
  by_cases h1 : i = u <;> by_cases h3 : k = v <;> by_cases h4 : k = j <;>
  by_cases h5 : j = v <;> by_cases h6 : j = u <;>
  by_cases h7 : j = i <;> by_cases h8 : k = i <;>
  simp_all [eq_comm]

/-- Product `B(j, k) * B(i, j)` vanishes identically when `i, j, k` are pairwise distinct. -/
theorem matMul_bivector_reverse_zero {N : Nat} (i j k u v : Fin N)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    matMul (bivector j k) (bivector i j) u v = 0 := by
  unfold matMul bivector
  have hzero : ∀ (l : List (Fin N)),
      l.foldl (fun acc m => acc + (kron j u * kron k m - kron k u * kron j m) *
        (kron i m * kron j v - kron j m * kron i v)) 0 = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons m ms ih =>
      simp only [List.foldl_cons]
      have hterm : (kron j u * kron k m - kron k u * kron j m) *
          (kron i m * kron j v - kron j m * kron i v) = 0 := by
        unfold kron
        by_cases hkm : k = m
        · subst hkm
          have hjm : ¬ (j = k) := hjk
          have him : ¬ (i = k) := hik
          simp [hjm, him]
        · by_cases hjm : j = m
          · subst hjm
            have hkm' : ¬ (k = j) := fun h => hjk h.symm
            have him' : ¬ (i = j) := hij
            simp [hkm', him']
          · simp [hkm, hjm]
      rw [hterm, Int.add_zero, ih]
  exact hzero (List.finRange N)

/-- Fundamental Triangle Commutator Identity: `[B(i,j), B(j,k)] = B(i,k)`
    for ANY `N : Nat` and ANY pairwise distinct `i, j, k : Fin N`. -/
theorem bivector_commutator_triangle {N : Nat} (i j k : Fin N)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (u v : Fin N) :
    lieBracket (bivector i j) (bivector j k) u v = bivector i k u v := by
  unfold lieBracket
  rw [matMul_bivector_closed i j k u v,
      matMul_bivector_reverse_zero i j k u v hij hjk hik]
  unfold bivector kron
  have hkj : ¬ (k = j) := fun h => hjk h.symm
  have hji : ¬ (j = i) := fun h => hij h.symm
  have hki : ¬ (k = i) := fun h => hik h.symm
  simp [hij, hjk, hik, hkj, hji, hki]

inductive LieGenerated {N : Nat} (G : Fin N → Fin N → Prop) :
    (Fin N → Fin N → Int) → Prop where
  | edge {i j : Fin N} (h : G i j) : LieGenerated G (bivector i j)
  | neg {A : Fin N → Fin N → Int} (hA : LieGenerated G A) :
      LieGenerated G (fun u v => - A u v)
  | bracket {A B : Fin N → Fin N → Int}
      (hA : LieGenerated G A) (hB : LieGenerated G B) :
      LieGenerated G (lieBracket A B)

inductive ConnectedIn {N : Nat} (G : Fin N → Fin N → Prop) : Fin N → Fin N → Prop where
  | step {i j : Fin N} (h : G i j ∨ G j i) : ConnectedIn G i j
  | trans {i j k : Fin N} (h1 : ConnectedIn G i j) (h2 : ConnectedIn G j k) :
      ConnectedIn G i k

/-- Main Spanning-Tree Generation Theorem for Arbitrary `so(N)`:
    For ANY `N : Nat` and ANY connected graph `G` (in particular, any spanning tree
    of `N - 1` edges), every elementary bivector `B(u, v)` (`u ≠ v`) is generated
    by Lie brackets of edge rotations of `G`. -/
theorem spanning_tree_generates_soN {N : Nat} (G : Fin N → Fin N → Prop)
    {u v : Fin N} (hconn : ConnectedIn G u v) (huv : u ≠ v) :
    LieGenerated G (bivector u v) := by
  induction hconn with
  | @step a b h =>
    rcases h with hab | hba
    · exact LieGenerated.edge hab
    · have hneg := LieGenerated.neg (LieGenerated.edge hba)
      have heq : (fun x y => - bivector b a x y) = bivector a b := by
        funext x y
        rw [bivector_antisymm b a]
        simp
      rwa [heq] at hneg
  | @trans a b c hab hbc iha ihc =>
    by_cases hab_eq : a = b
    · subst hab_eq; exact ihc huv
    · by_cases hbc_eq : b = c
      · subst hbc_eq; exact iha huv
      · have hbr := LieGenerated.bracket (iha hab_eq) (ihc hbc_eq)
        have htri : lieBracket (bivector a b) (bivector b c) = bivector a c := by
          funext x y
          exact bivector_commutator_triangle a b c hab_eq hbc_eq huv x y
        rwa [htri] at hbr

end Kritov03d3

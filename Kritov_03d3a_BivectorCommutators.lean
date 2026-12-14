/-!
  Kritov_03d3a_BivectorCommutators.lean — Foundations of so(N) from Skew-Zero Core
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

/-- 1. Skew-Zero Core: `B(i, i) = 0`, `B(i, j) = -B(j, i)`, `B(i, j)^T = -B(i, j)`. -/
theorem bivector_diag_zero {N : Nat} (i u v : Fin N) :
    bivector i i u v = 0 := by
  unfold bivector
  omega

theorem bivector_antisymm {N : Nat} (i j u v : Fin N) :
    bivector i j u v = - bivector j i u v := by
  unfold bivector
  omega

theorem bivector_skew {N : Nat} (i j u v : Fin N) :
    bivector i j u v = - bivector i j v u := by
  unfold bivector
  rw [Int.mul_comm (kron i v) (kron j u), Int.mul_comm (kron j v) (kron i u)]
  omega

/-- 2. Kronecker-Dual Evaluation (`B(i, j)_{u, v} = δ_{iu} δ_{jv}` for `i < j, u < v`). -/
theorem bivector_upper_dual {N : Nat} (i j u v : Fin N)
    (hij : i.val < j.val) (huv : u.val < v.val) :
    bivector i j u v = if i = u ∧ j = v then 1 else 0 := by
  unfold bivector kron
  by_cases hiu : i = u <;> by_cases hjv : j = v
  · have hne : u ≠ v := fun h => by rw [h] at huv; omega
    simp [hiu, hjv, hne]
  · have hju : j ≠ u := fun h => by
      have hji : j = i := h.trans hiu.symm
      rw [hji] at hij; omega
    simp [hiu, hjv, hju]
  · have hiv : i ≠ v := fun h => by
      have hij' : i = j := h.trans hjv.symm
      rw [hij'] at hij; omega
    simp [hiu, hjv, hiv]
  · have hju : j ≠ u := fun h => by
      have hv_lt : v.val < u.val := by rw [← h] at hij; exact hij
      omega
    simp [hiu, hjv, hju]

def upperPairs (N : Nat) : List (Fin N × Fin N) :=
  (List.finRange N).flatMap fun i =>
    (List.finRange N).filterMap fun j =>
      if i.val < j.val then some (i, j) else none

/-- 3. Linear Independence of All Basis Bivectors in `so(N)` for Arbitrary `N`. -/
theorem bivectors_linearly_independent {N : Nat} (c : Fin N → Fin N → Int)
    (hzero : ∀ u v : Fin N,
      (upperPairs N).foldl (fun acc p => acc + c p.1 p.2 * bivector p.1 p.2 u v) 0 = 0) :
    ∀ i j : Fin N, i.val < j.val → c i j = 0 := by
  intro i j hij
  have hmem : (i, j) ∈ upperPairs N := by
    unfold upperPairs
    rw [List.mem_flatMap]
    refine ⟨i, List.mem_finRange i, ?_⟩
    rw [List.mem_filterMap]
    refine ⟨j, List.mem_finRange j, ?_⟩
    simp [hij]
  have heval : ∀ (l : List (Fin N × Fin N)) (init : Int),
      (∀ p ∈ l, p.1.val < p.2.val) →
      l.foldl (fun acc p => acc + c p.1 p.2 * bivector p.1 p.2 i j) init =
      init + c i j * (l.count (i, j) : Int) := by
    intro l
    induction l with
    | nil => intro init _; simp
    | cons p ps ih =>
      intro init hall
      simp only [List.foldl_cons, List.count_cons]
      have hp : p.1.val < p.2.val := hall p (List.mem_cons_self ..)
      have hps : ∀ q ∈ ps, q.1.val < q.2.val := fun q hq => hall q (List.mem_cons_of_mem p hq)
      rw [ih _ hps, bivector_upper_dual p.1 p.2 i j hp hij]
      by_cases hpi : p = (i, j)
      · subst hpi
        simp only [↓reduceIte, Int.mul_one, beq_self_eq_true]
        rw [Int.natCast_add, Int.mul_add]
        simp only [Int.natCast_one, Int.mul_one]
        omega
      · have hne : ¬ (p.1 = i ∧ p.2 = j) := fun ⟨h1, h2⟩ => hpi (Prod.ext h1 h2)
        have hbeq : (p == (i, j)) = false := beq_eq_false_iff_ne.mpr hpi
        have hif0 : (if p.1 = i ∧ p.2 = j then (1 : Int) else 0) = 0 :=
          ite_eq_right.mpr (fun h => absurd h hne)
        rw [hif0, hbeq]
        simp
  have hall_upper : ∀ p ∈ upperPairs N, p.1.val < p.2.val := by
    intro p hp
    unfold upperPairs at hp
    rcases List.mem_flatMap.mp hp with ⟨a, _, ha⟩
    rcases List.mem_filterMap.mp ha with ⟨b, _, hb⟩
    split at hb
    · injection hb with hpeq; subst hpeq; assumption
    · cases hb
  have hcnt_pos : 1 ≤ (upperPairs N).count (i, j) := List.count_pos_iff.mpr hmem
  have hres := heval (upperPairs N) 0 hall_upper
  rw [hzero i j] at hres
  have hmul0 : c i j * ((upperPairs N).count (i, j) : Int) = 0 := by omega
  rcases Int.mul_eq_zero.mp hmul0 with hc | hcnt0
  · exact hc
  · omega

theorem foldl_add_init {α : Type} (g : α → Int) (l : List α) (c : Int) :
    l.foldl (fun acc m => acc + g m) c = c + l.foldl (fun acc m => acc + g m) 0 := by
  induction l generalizing c with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (c + g x), ih (0 + g x)]
    omega

/-- 4. Zero-Dependency Structural Induction for `sum_kron_right`. -/
theorem sum_kron_right {N : Nat} (f : Fin N → Int) (a : Fin N) :
    (List.finRange N).foldl (fun acc m => acc + f m * kron a m) 0 = f a := by
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  let mkFin (m : Nat) : Fin N := ⟨m % N, Nat.mod_lt m hN⟩
  have hlist : (List.range N).map mkFin = List.finRange N := by
    apply List.ext_getElem
    · simp
    · intro idx h1 _
      have hidx : idx < N := by simpa using h1
      apply Fin.ext
      simp [mkFin, Nat.mod_eq_of_lt hidx]
  suffices ∀ (k : Nat), k ≤ N →
      ((List.range k).map mkFin).foldl (fun acc m => acc + f m * kron a m) 0 =
      if a.val < k then f a else 0 by
    have hfull := this N (Nat.le_refl N)
    have hfa : (if a.val < N then f a else 0) = f a :=
      ite_eq_left.mpr (fun h => absurd a.isLt h)
    rw [hlist, hfa] at hfull
    exact hfull
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hk' : k ≤ N := Nat.le_of_succ_le hk
    rw [List.range_succ, List.map_append, List.foldl_append, ih hk']
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, kron, Fin.ext_iff]
    have hmod : (mkFin k).val = k := Nat.mod_eq_of_lt hk
    rw [hmod]
    by_cases hak : a.val = k
    · subst hak
      have h1 : (if a.val < a.val then f a else 0) = 0 :=
        ite_eq_right.mpr (fun h => absurd h (Nat.lt_irrefl _))
      have h2 : (if a.val = a.val then (1 : Int) else 0) = 1 :=
        ite_eq_left.mpr (fun h => absurd rfl h)
      have h3 : (if a.val < a.val + 1 then f a else 0) = f a :=
        ite_eq_left.mpr (fun h => absurd (Nat.lt_succ_self _) h)
      rw [h1, h2, h3]
      simp only [Int.zero_add, Int.mul_one]
      congr 1
      exact Fin.ext hmod
    · have hiff : a.val < k + 1 ↔ a.val < k := ⟨fun h => by omega, fun h => by omega⟩
      by_cases hlt : a.val < k
      · have h1 : (if a.val < k then f a else 0) = f a :=
          ite_eq_left.mpr (fun h => absurd hlt h)
        have h2 : (if a.val = k then (1 : Int) else 0) = 0 :=
          ite_eq_right.mpr (fun h => absurd h hak)
        have h3 : (if a.val < k + 1 then f a else 0) = f a :=
          ite_eq_left.mpr (fun h => absurd (hiff.mpr hlt) h)
        rw [h1, h2, h3]
        simp
      · have hlt1 : ¬ (a.val < k + 1) := fun h => hlt (hiff.mp h)
        have h1 : (if a.val < k then f a else 0) = 0 :=
          ite_eq_right.mpr (fun h => absurd h hlt)
        have h2 : (if a.val = k then (1 : Int) else 0) = 0 :=
          ite_eq_right.mpr (fun h => absurd h hak)
        have h3 : (if a.val < k + 1 then f a else 0) = 0 :=
          ite_eq_right.mpr (fun h => absurd h hlt1)
        rw [h1, h2, h3]
        simp

end Kritov03d3

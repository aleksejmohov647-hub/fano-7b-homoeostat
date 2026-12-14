/-!
  Kritov_03d3b2_LieBracketClosure.lean — Part 2 of 4: General Lie Bracket Closure of so(N)
  Pure Lean 4 (Init only, zero Mathlib, zero sorry, zero custom axioms)
-/

namespace Kritov03d3b2

def kron {N : Nat} (a b : Fin N) : Int :=
  if a = b then 1 else 0

def unitMat {N : Nat} (a b u v : Fin N) : Int :=
  kron a u * kron b v

def bivector {N : Nat} (a b u v : Fin N) : Int :=
  unitMat a b u v - unitMat b a u v

def matMul {N : Nat} (A B : Fin N → Fin N → Int) (u v : Fin N) : Int :=
  (List.finRange N).foldl (fun acc m => acc + A u m * B m v) 0

def lieBracket {N : Nat} (A B : Fin N → Fin N → Int) (u v : Fin N) : Int :=
  matMul A B u v - matMul B A u v

theorem kron_symm {N : Nat} (a b : Fin N) : kron a b = kron b a := by
  unfold kron
  by_cases hab : a = b
  · subst hab; simp
  · have hba : b ≠ a := Ne.symm hab
    simp [hab, hba]

theorem sum_kron_left {N : Nat} (c : Fin N) (g : Fin N → Int) :
    (List.finRange N).foldl (fun acc m => acc + kron c m * g m) 0 = g c := by
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
  let mkFin (m : Nat) : Fin N := ⟨m % N, Nat.mod_lt m hN⟩
  have hlist : (List.range N).map mkFin = List.finRange N := by
    apply List.ext_getElem
    · simp
    · intro idx h1 _
      have hidx : idx < N := by simpa using h1
      apply Fin.ext
      simp [mkFin, Nat.mod_eq_of_lt hidx]
  suffices ∀ (k : Nat), k ≤ N →
      ((List.range k).map mkFin).foldl (fun acc m => acc + kron c m * g m) 0 =
      if c.val < k then g c else 0 by
    have hfull := this N (Nat.le_refl N)
    rw [hlist] at hfull
    simpa [c.isLt] using hfull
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
    by_cases hck : c.val = k
    · subst hck
      have hnot : ¬ (c.val < c.val) := Nat.lt_irrefl _
      have hsucc : c.val < c.val + 1 := Nat.lt_succ_self _
      have hfin : mkFin c.val = c := Fin.ext hmod
      simp only [hnot, hsucc, hfin, ↓reduceIte, Int.zero_add, Int.one_mul]
    · have hiff : c.val < k + 1 ↔ c.val < k := ⟨fun h => by omega, fun h => by omega⟩
      by_cases hlt : c.val < k
      · have hlt1 : c.val < k + 1 := hiff.mpr hlt
        simp [hlt, hck, hlt1]
      · have hlt1 : ¬ (c.val < k + 1) := fun h => hlt (hiff.mp h)
        simp [hlt, hck, hlt1]

theorem foldl_sub_split {α : Type} (f g : α → Int) (l : List α) :
    l.foldl (fun acc m => acc + (f m - g m)) 0 =
    l.foldl (fun acc m => acc + f m) 0 - l.foldl (fun acc m => acc + g m) 0 := by
  suffices ∀ (c1 c2 : Int),
      l.foldl (fun acc m => acc + (f m - g m)) (c1 - c2) =
      l.foldl (fun acc m => acc + f m) c1 - l.foldl (fun acc m => acc + g m) c2 by
    simpa using this 0 0
  induction l with
  | nil => intro c1 c2; simp
  | cons x xs ih =>
    intro c1 c2
    simp only [List.foldl_cons]
    have hassoc : c1 - c2 + (f x - g x) = (c1 + f x) - (c2 + g x) := by omega
    rw [hassoc, ih]

theorem foldl_const_mul {α : Type} (c : Int) (f : α → Int) (l : List α) :
    l.foldl (fun acc m => acc + c * f m) 0 = c * l.foldl (fun acc m => acc + f m) 0 := by
  suffices ∀ (init : Int),
      l.foldl (fun acc m => acc + c * f m) (c * init) =
      c * l.foldl (fun acc m => acc + f m) init by
    simpa using this 0
  induction l with
  | nil => intro init; simp
  | cons x xs ih =>
    intro init
    simp only [List.foldl_cons]
    rw [← Int.mul_add, ih]

theorem matMul_sub_left {N : Nat} (A B C : Fin N → Fin N → Int) (u v : Fin N) :
    matMul (fun x y => A x y - B x y) C u v = matMul A C u v - matMul B C u v := by
  unfold matMul
  simp only [Int.sub_mul]
  exact foldl_sub_split (fun m => A u m * C m v) (fun m => B u m * C m v) _

theorem matMul_sub_right {N : Nat} (A B C : Fin N → Fin N → Int) (u v : Fin N) :
    matMul A (fun x y => B x y - C x y) u v = matMul A B u v - matMul A C u v := by
  unfold matMul
  simp only [Int.mul_sub]
  exact foldl_sub_split (fun m => A u m * B m v) (fun m => A u m * C m v) _

theorem unitMat_mul {N : Nat} (a b c d u v : Fin N) :
    matMul (unitMat a b) (unitMat c d) u v = kron b c * unitMat a d u v := by
  unfold matMul unitMat
  have hterm : ∀ m : Fin N,
      (kron a u * kron b m) * (kron c m * kron d v) =
      (kron a u * kron d v) * (kron b m * kron c m) := by
    intro m
    simp only [Int.mul_assoc]
    rw [← Int.mul_assoc (kron b m), Int.mul_comm (kron b m * kron c m) (kron d v)]
  simp only [hterm]
  rw [foldl_const_mul, sum_kron_left b (kron c), kron_symm c b]
  exact Int.mul_comm (kron a u * kron d v) (kron b c)

theorem bivector_matMul {N : Nat} (a b c d u v : Fin N) :
    matMul (bivector a b) (bivector c d) u v =
      kron b c * unitMat a d u v
    - kron b d * unitMat a c u v
    - kron a c * unitMat b d u v
    + kron a d * unitMat b c u v := by
  unfold bivector
  rw [matMul_sub_left, matMul_sub_right, matMul_sub_right]
  rw [unitMat_mul a b c d u v, unitMat_mul a b d c u v,
      unitMat_mul b a c d u v, unitMat_mul b a d c u v]
  omega

/-- 1. General Lie Bracket Closure of `so(N)`:
    `[B(a, b), B(c, d)] = δ_{bc} B(a, d) - δ_{bd} B(a, c) - δ_{ac} B(b, d) + δ_{ad} B(b, c)`. -/
theorem bivector_commutator_general {N : Nat} (a b c d u v : Fin N) :
    lieBracket (bivector a b) (bivector c d) u v =
      kron b c * bivector a d u v
    - kron b d * bivector a c u v
    - kron a c * bivector b d u v
    + kron a d * bivector b c u v := by
  unfold lieBracket
  rw [bivector_matMul a b c d u v, bivector_matMul c d a b u v]
  unfold bivector
  rw [kron_symm c a, kron_symm c b, kron_symm d a, kron_symm d b]
  rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
  omega

/-- 2. Disjoint Rotations Commute (`{a, b} ∩ {c, d} = ∅ → [B(a, b), B(c, d)] = 0`). -/
theorem bivector_commutator_disjoint {N : Nat} (a b c d u v : Fin N)
    (hbc : b ≠ c) (hbd : b ≠ d) (hac : a ≠ c) (had : a ≠ d) :
    lieBracket (bivector a b) (bivector c d) u v = 0 := by
  rw [bivector_commutator_general]
  unfold kron
  have kbc : (if b = c then (1 : Int) else 0) = 0 := ite_eq_right (fun h => absurd h hbc)
  have kbd : (if b = d then (1 : Int) else 0) = 0 := ite_eq_right (fun h => absurd h hbd)
  have kac : (if a = c then (1 : Int) else 0) = 0 := ite_eq_right (fun h => absurd h hac)
  have kad : (if a = d then (1 : Int) else 0) = 0 := ite_eq_right (fun h => absurd h had)
  rw [kbc, kbd, kac, kad]
  simp

/-- 3. Shared-Index Transitivity Bracket `[B(i, k), B(k, j)] = B(i, j)` for distinct `i, k, j`. -/
theorem bivector_commutator_shared {N : Nat} (i k j u v : Fin N)
    (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j) :
    lieBracket (bivector i k) (bivector k j) u v = bivector i j u v := by
  rw [bivector_commutator_general]
  unfold kron
  have hkk : (if k = k then (1 : Int) else 0) = 1 := by simp
  have hkj0 : (if k = j then (1 : Int) else 0) = 0 := ite_eq_right (fun h => absurd h hkj)
  have hik0 : (if i = k then (1 : Int) else 0) = 0 := ite_eq_right (fun h => absurd h hik)
  have hij0 : (if i = j then (1 : Int) else 0) = 0 := ite_eq_right (fun h => absurd h hij)
  rw [hkk, hkj0, hik0, hij0]
  simp

end Kritov03d3b2

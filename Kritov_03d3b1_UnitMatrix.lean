/-!
  Kritov_03d3b1_UnitMatrix.lean — Part 1 of 4: Matrix Unit Algebra E_{ij} in gl(N)
  Pure Lean 4 (Init only, zero Mathlib, zero sorry, zero custom axioms)
-/

namespace Kritov03d3b1

def kron {N : Nat} (a b : Fin N) : Int :=
  if a = b then 1 else 0

/-- Elementary matrix unit `(E_{a,b})_{u,v} = δ_{au} δ_{bv}`. -/
def unitMat {N : Nat} (a b u v : Fin N) : Int :=
  kron a u * kron b v

/-- Skew-symmetric bivector `B(a, b) = E_{a,b} - E_{b,a}`. -/
def bivector {N : Nat} (a b u v : Fin N) : Int :=
  unitMat a b u v - unitMat b a u v

def matMul {N : Nat} (A B : Fin N → Fin N → Int) (u v : Fin N) : Int :=
  (List.finRange N).foldl (fun acc m => acc + A u m * B m v) 0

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

/-- 1. Bilinearity of Matrix Multiplication under Subtraction. -/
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

/-- 2. Fundamental Matrix Unit Multiplication Law: `E_{a,b} * E_{c,d} = δ_{bc} E_{a,d}`. -/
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

/-- 3. Clean 4-Line Corollary for Bivector Multiplication `B(a, b) * B(c, d)`. -/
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

end Kritov03d3b1

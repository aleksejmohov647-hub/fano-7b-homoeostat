/-!
# Cl40_Theorem2_MinGen

Standalone Lean 4 (`Init` only, zero Mathlib, zero `sorry`, zero custom axioms)
formalization of the combinatorial criterion, exact subset counts (`65 = 3^4 - 2^4`
total generating subsets, minimum size `5 = 4 + 1`, and `32 = 4 * 2^3` minimal
generating subsets), and Lie-closure obstruction laws for Theorem 2 of
Kritov & Mokhov on `Cl(4, 0)` in `so(14)`.

Bit encoding of a subset `G ⊆ {A0, A1, A2, A3, B0, B1, B2, B3}` as `mask < 256`:
* bit `j` (`0 ≤ j < 4`) selects left action `A_j`;
* bit `j + 4` (`0 ≤ j < 4`) selects right action `B_j`.
-/

namespace Cl40Theorem2

abbrev Idx := Fin 14
abbrev Mat14 := Idx → Idx → Int

def matZero : Mat14 := fun _ _ => 0
def matAdd (X Y : Mat14) : Mat14 := fun i j => X i j + Y i j
def matSub (X Y : Mat14) : Mat14 := fun i j => X i j - Y i j
def matSmul (c : Int) (X : Mat14) : Mat14 := fun i j => c * X i j

def sum14 (f : Idx → Int) : Int :=
  f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
  f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ +
  f ⟨8, by decide⟩ + f ⟨9, by decide⟩ + f ⟨10, by decide⟩ + f ⟨11, by decide⟩ +
  f ⟨12, by decide⟩ + f ⟨13, by decide⟩

def matMul (X Y : Mat14) : Mat14 := fun i j =>
  sum14 (fun k => X i k * Y k j)

def matComm (X Y : Mat14) : Mat14 :=
  matSub (matMul X Y) (matMul Y X)

/-- Skew-symmetry predicate characterizing `so(14)` inside `Mat14`. -/
def IsSkew (X : Mat14) : Prop :=
  ∀ r c : Idx, X r c = - X c r

/-- Whether left action `A_j` is selected in `mask`. -/
def hasA (mask : Nat) (j : Fin 4) : Bool :=
  mask.testBit j.val

/-- Whether right action `B_j` is selected in `mask`. -/
def hasB (mask : Nat) (j : Fin 4) : Bool :=
  mask.testBit (j.val + 4)

/-- Number of selected actions in `mask` across all 8 generators. -/
def maskCard (mask : Nat) : Nat :=
  (if mask.testBit 0 then 1 else 0) +
  (if mask.testBit 1 then 1 else 0) +
  (if mask.testBit 2 then 1 else 0) +
  (if mask.testBit 3 then 1 else 0) +
  (if mask.testBit 4 then 1 else 0) +
  (if mask.testBit 5 then 1 else 0) +
  (if mask.testBit 6 then 1 else 0) +
  (if mask.testBit 7 then 1 else 0)

/-- Theorem 2 criterion for `Cl(4, 0)`: every index `j ∈ {0, 1, 2, 3}` has at
    least one selected action (`A_j` = bit `j`, `B_j` = bit `j + 4`), and some
    index `r` has both. -/
def isGeneratingMask (mask : Nat) : Bool :=
  (mask.testBit 0 || mask.testBit 4) &&
  (mask.testBit 1 || mask.testBit 5) &&
  (mask.testBit 2 || mask.testBit 6) &&
  (mask.testBit 3 || mask.testBit 7) &&
  ((mask.testBit 0 && mask.testBit 4) ||
   (mask.testBit 1 && mask.testBit 5) ||
   (mask.testBit 2 && mask.testBit 6) ||
   (mask.testBit 3 && mask.testBit 7))

/-- Reference 5-generator mask `{A0, A1, A2, A3, B0}` (`0b0001_1111 = 31`). -/
def refMask5 : Nat := 31

/-- Balanced binary-tree traversal over `[lo, lo + 2^depth)`.
    Recursion depth is strictly `depth` (`8` for `256` masks). -/
private def allTreeAux (p : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, lo => p lo
  | d + 1, half, lo =>
      let h := half / 2
      allTreeAux p d h lo && allTreeAux p d h (lo + half)

private def countTreeAux (p : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, _, lo => if p lo then 1 else 0
  | d + 1, half, lo =>
      let h := half / 2
      countTreeAux p d h lo + countTreeAux p d h (lo + half)

private def all256 (p : Nat → Bool) : Bool :=
  allTreeAux p 8 128 0

private def count256 (p : Nat → Bool) : Nat :=
  countTreeAux p 8 128 0

/-- Bitwise inclusion `m1 ⊆ m2`. -/
def maskSubset (m1 m2 : Nat) : Bool :=
  (m1 &&& m2) == m1

/-- Dropping any single selected generator `i ∈ {0..7}` from `m` fails generation.
    When `m.testBit i = true`, clearing bit `i` equals subtracting `2 ^ i`. -/
def noSingleBitDropGenerates (m : Nat) : Bool :=
  (!m.testBit 0 || !isGeneratingMask (m - 1)) &&
  (!m.testBit 1 || !isGeneratingMask (m - 2)) &&
  (!m.testBit 2 || !isGeneratingMask (m - 4)) &&
  (!m.testBit 3 || !isGeneratingMask (m - 8)) &&
  (!m.testBit 4 || !isGeneratingMask (m - 16)) &&
  (!m.testBit 5 || !isGeneratingMask (m - 32)) &&
  (!m.testBit 6 || !isGeneratingMask (m - 64)) &&
  (!m.testBit 7 || !isGeneratingMask (m - 128))

theorem refMask5_is_minimal_generating :
    isGeneratingMask refMask5 = true ∧
    maskCard refMask5 = 5 ∧
    all256 (fun m =>
      !(maskSubset m refMask5 && (m != refMask5)) || !isGeneratingMask m) = true := by
  decide

/-- No subset of size `≤ 4` satisfies the Theorem 2 generation condition. -/
theorem no_generating_subset_le_four :
    all256 (fun m => !isGeneratingMask m || decide (5 ≤ maskCard m)) = true := by
  decide

/-- Exact counts across all `2 ^ 8 = 256` subsets of `{A0..A3, B0..B3}`:
    * `65 = 3 ^ 4 - 2 ^ 4 = 81 - 16` generating subsets in total;
    * `32 = 4 * 2 ^ 3` minimal generating subsets of size `5 = 4 + 1`. -/
theorem theorem2_counts :
    count256 isGeneratingMask = 65 ∧
    count256 (fun m => isGeneratingMask m && (maskCard m == 5)) = 32 ∧
    3 ^ 4 - 2 ^ 4 = 65 ∧
    4 * 2 ^ (4 - 1) = 32 := by
  decide

/-- Upward monotonicity of `isGeneratingMask` across single-bit additions. -/
theorem isGeneratingMask_step_mono :
    all256 (fun m =>
      !isGeneratingMask m ||
      ((m.testBit 0 || isGeneratingMask (m + 1)) &&
       (m.testBit 1 || isGeneratingMask (m + 2)) &&
       (m.testBit 2 || isGeneratingMask (m + 4)) &&
       (m.testBit 3 || isGeneratingMask (m + 8)) &&
       (m.testBit 4 || isGeneratingMask (m + 16)) &&
       (m.testBit 5 || isGeneratingMask (m + 32)) &&
       (m.testBit 6 || isGeneratingMask (m + 64)) &&
       (m.testBit 7 || isGeneratingMask (m + 128)))) = true := by
  decide

/-- Across all `256` masks, a generating subset is minimal under single-generator
    deletion if and only if it has size `5`. -/
theorem minimal_iff_size_five :
    all256 (fun m =>
      (isGeneratingMask m && noSingleBitDropGenerates m) ==
      (isGeneratingMask m && (maskCard m == 5))) = true := by
  decide


/-- Word mask `u.val + 1 ∈ {1, ..., 14}` contains generator index `j : Fin 4`. -/
def wordHasBit (j : Fin 4) (u : Idx) : Bool :=
  (u.val + 1).testBit j.val

/-- Obstruction 1 (missing index `j`): `X` preserves the subspace of words
    containing generator `j` (no transition from `wordHasBit j col = true` to
    `wordHasBit j row = false`). -/
def PreservesBit (j : Fin 4) (X : Mat14) : Prop :=
  ∀ row col : Idx, wordHasBit j col = true → wordHasBit j row = false → X row col = 0

private theorem sum14_eq_zero (f : Idx → Int) (h : ∀ k : Idx, f k = 0) :
    sum14 f = 0 := by
  simp only [sum14, h]
  rfl

private theorem sum14_add (f g : Idx → Int) :
    sum14 (fun k => f k + g k) = sum14 f + sum14 g := by
  simp only [sum14]
  omega

private theorem sum14_sub (f g : Idx → Int) :
    sum14 (fun k => f k - g k) = sum14 f - sum14 g := by
  simp only [sum14]
  omega

private theorem sum14_mul_left (c : Int) (f : Idx → Int) :
    sum14 (fun k => c * f k) = c * sum14 f := by
  simp only [sum14, Int.mul_add]

private theorem sum14_mul_right (f : Idx → Int) (c : Int) :
    sum14 (fun k => f k * c) = sum14 f * c := by
  simp only [sum14, Int.add_mul]

private theorem sum14_comm (f : Idx → Idx → Int) :
    sum14 (fun i => sum14 (fun j => f i j)) =
    sum14 (fun j => sum14 (fun i => f i j)) := by
  simp only [sum14]
  omega

private theorem matMul_add_left (A B C : Mat14) (r c : Idx) :
    matMul (matAdd A B) C r c = matMul A C r c + matMul B C r c := by
  unfold matMul matAdd
  have h : (fun k => (A r k + B r k) * C k c) = (fun k => A r k * C k c + B r k * C k c) :=
    funext fun k => Int.add_mul (A r k) (B r k) (C k c)
  rw [h, sum14_add]

private theorem matMul_add_right (A B C : Mat14) (r c : Idx) :
    matMul A (matAdd B C) r c = matMul A B r c + matMul A C r c := by
  unfold matMul matAdd
  have h : (fun k => A r k * (B k c + C k c)) = (fun k => A r k * B k c + A r k * C k c) :=
    funext fun k => Int.mul_add (A r k) (B k c) (C k c)
  rw [h, sum14_add]

private theorem matMul_sub_left (A B C : Mat14) (r c : Idx) :
    matMul (matSub A B) C r c = matMul A C r c - matMul B C r c := by
  unfold matMul matSub
  have h : (fun k => (A r k - B r k) * C k c) = (fun k => A r k * C k c - B r k * C k c) :=
    funext fun k => Int.sub_mul (A r k) (B r k) (C k c)
  rw [h, sum14_sub]

private theorem matMul_sub_right (A B C : Mat14) (r c : Idx) :
    matMul A (matSub B C) r c = matMul A B r c - matMul A C r c := by
  unfold matMul matSub
  have h : (fun k => A r k * (B k c - C k c)) = (fun k => A r k * B k c - A r k * C k c) :=
    funext fun k => Int.mul_sub (A r k) (B k c) (C k c)
  rw [h, sum14_sub]

private theorem matMul_assoc (A B C : Mat14) (r c : Idx) :
    matMul (matMul A B) C r c = matMul A (matMul B C) r c := by
  unfold matMul
  have hL : (fun m => sum14 (fun k => A r k * B k m) * C m c) =
      (fun m => sum14 (fun k => A r k * (B k m * C m c))) := by
    funext m
    rw [← sum14_mul_right]
    congr 1
    funext k
    exact Int.mul_assoc (A r k) (B k m) (C m c)
  have hR : (fun k => A r k * sum14 (fun m => B k m * C m c)) =
      (fun k => sum14 (fun m => A r k * (B k m * C m c))) := by
    funext k
    rw [← sum14_mul_left]
  rw [hL, hR, sum14_comm]

theorem isSkew_zero : IsSkew matZero := by
  intro r c
  rfl

theorem isSkew_add {X Y : Mat14} (hX : IsSkew X) (hY : IsSkew Y) :
    IsSkew (matAdd X Y) := by
  intro r c
  dsimp only [matAdd]
  rw [hX r c, hY r c]
  omega

theorem isSkew_sub {X Y : Mat14} (hX : IsSkew X) (hY : IsSkew Y) :
    IsSkew (matSub X Y) := by
  intro r c
  dsimp only [matSub]
  rw [hX r c, hY r c]
  omega

theorem isSkew_smul (s : Int) {X : Mat14} (hX : IsSkew X) :
    IsSkew (matSmul s X) := by
  intro r c
  dsimp only [matSmul]
  rw [hX r c, Int.mul_neg]

theorem isSkew_comm {X Y : Mat14} (hX : IsSkew X) (hY : IsSkew Y) :
    IsSkew (matComm X Y) := by
  intro r c
  have hflip : ∀ A B : Mat14, IsSkew A → IsSkew B →
      matMul A B r c = matMul B A c r := by
    intro A B hA hB
    unfold matMul
    congr 1
    funext k
    rw [hA r k, hB k c, Int.neg_mul_neg, Int.mul_comm]
  dsimp only [matComm, matSub]
  rw [hflip X Y hX hY, hflip Y X hY hX]
  omega

theorem preservesBit_zero (j : Fin 4) : PreservesBit j matZero := by
  intro _ _ _ _
  rfl

theorem preservesBit_add {j : Fin 4} {X Y : Mat14}
    (hX : PreservesBit j X) (hY : PreservesBit j Y) :
    PreservesBit j (matAdd X Y) := by
  intro r c hc hr
  dsimp only [matAdd]
  rw [hX r c hc hr, hY r c hc hr]
  rfl

theorem preservesBit_sub {j : Fin 4} {X Y : Mat14}
    (hX : PreservesBit j X) (hY : PreservesBit j Y) :
    PreservesBit j (matSub X Y) := by
  intro r c hc hr
  dsimp only [matSub]
  rw [hX r c hc hr, hY r c hc hr]
  rfl

theorem preservesBit_smul {j : Fin 4} (s : Int) {X : Mat14}
    (hX : PreservesBit j X) :
    PreservesBit j (matSmul s X) := by
  intro r c hc hr
  dsimp only [matSmul]
  rw [hX r c hc hr, Int.mul_zero]

theorem preservesBit_mul {j : Fin 4} {X Y : Mat14}
    (hX : PreservesBit j X) (hY : PreservesBit j Y) :
    PreservesBit j (matMul X Y) := by
  intro r c hc hr
  unfold matMul
  apply sum14_eq_zero
  intro k
  cases hk : wordHasBit j k
  · rw [hY k c hc hk, Int.mul_zero]
  · rw [hX r k hk hr, Int.zero_mul]

/-- The subspace-preservation obstruction for a missing index `j` is closed
    under the Lie bracket `[X, Y]`. -/
theorem preservesBit_comm {j : Fin 4} {X Y : Mat14}
    (hX : PreservesBit j X) (hY : PreservesBit j Y) :
    PreservesBit j (matComm X Y) :=
  preservesBit_sub (preservesBit_mul hX hY) (preservesBit_mul hY hX)

/-- Obstruction 2 (one action per index): centralizer of an operator `S`
    (`S * X = X * S`), capturing `D_J T` in the proof of Theorem 2. -/
def CommutesWith (S X : Mat14) : Prop :=
  ∀ r c : Idx, matMul S X r c = matMul X S r c

theorem commutesWith_zero (S : Mat14) : CommutesWith S matZero := by
  intro r c
  unfold matMul matZero
  rw [sum14_eq_zero _ (fun k => Int.mul_zero (S r k)),
      sum14_eq_zero _ (fun k => Int.zero_mul (S k c))]

theorem commutesWith_add {S X Y : Mat14}
    (hX : CommutesWith S X) (hY : CommutesWith S Y) :
    CommutesWith S (matAdd X Y) := by
  intro r c
  rw [matMul_add_right, matMul_add_left, hX r c, hY r c]

theorem commutesWith_sub {S X Y : Mat14}
    (hX : CommutesWith S X) (hY : CommutesWith S Y) :
    CommutesWith S (matSub X Y) := by
  intro r c
  rw [matMul_sub_right, matMul_sub_left, hX r c, hY r c]

theorem commutesWith_smul (k : Int) {S X : Mat14}
    (hX : CommutesWith S X) :
    CommutesWith S (matSmul k X) := by
  intro r c
  have hL : matMul S (matSmul k X) r c = k * matMul S X r c := by
    unfold matMul matSmul
    have hswap : (fun m => S r m * (k * X m c)) = (fun m => k * (S r m * X m c)) := by
      funext m
      rw [← Int.mul_assoc, Int.mul_comm (S r m) k, Int.mul_assoc]
    rw [hswap, sum14_mul_left]
  have hR : matMul (matSmul k X) S r c = k * matMul X S r c := by
    unfold matMul matSmul
    have hassoc : (fun m => k * X r m * S m c) = (fun m => k * (X r m * S m c)) :=
      funext fun m => Int.mul_assoc k (X r m) (S m c)
    rw [hassoc, sum14_mul_left]
  rw [hL, hR, hX r c]

/-- The centralizer of `S = D_J T` is closed under the Lie bracket `[X, Y]`. -/
theorem commutesWith_comm {S X Y : Mat14}
    (hX : CommutesWith S X) (hY : CommutesWith S Y) :
    CommutesWith S (matComm X Y) := by
  have hmul : ∀ {A B : Mat14}, CommutesWith S A → CommutesWith S B →
      CommutesWith S (matMul A B) := by
    intro A B hA hB r c
    have h1 : matMul S A = matMul A S := funext fun i => funext (hA i)
    have h2 : matMul S B = matMul B S := funext fun i => funext (hB i)
    rw [← matMul_assoc S A B r c, h1, matMul_assoc A S B r c, h2, ← matMul_assoc A B S r c]
  exact commutesWith_sub (hmul hX hY) (hmul hY hX)

end Cl40Theorem2

#print axioms Cl40Theorem2.refMask5_is_minimal_generating
#print axioms Cl40Theorem2.no_generating_subset_le_four
#print axioms Cl40Theorem2.theorem2_counts
#print axioms Cl40Theorem2.minimal_iff_size_five
#print axioms Cl40Theorem2.isSkew_comm
#print axioms Cl40Theorem2.preservesBit_comm
#print axioms Cl40Theorem2.commutesWith_comm

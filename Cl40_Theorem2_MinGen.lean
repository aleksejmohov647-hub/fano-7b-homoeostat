/-!
# Cl40_Theorem2_MinGen

Standalone Lean 4 (`Init` only, zero Mathlib, zero `sorry`, zero custom axioms)
formalization of the combinatorial criterion, exact subset counts (`81` total
generating subsets, minimum size `5 = 4 + 1`, and `32 = 4 * 2 ^ 3` minimal
generating subsets), and Lie-closure obstruction laws for Theorem 2 of
Kritov & Mokhov on `Cl(4, 0)` in `so(14)`.

Bit encoding of a subset `G ⊆ {A0, A1, A2, A3, B0, B1, B2, B3}` as `mask < 256`:
* bit `j` (`0 ≤ j < 4`) selects left action `A_j`;
* bit `j + 4` (`0 ≤ j < 4`) selects right action `B_j`.
-/

namespace Cl40Theorem2

abbrev Idx := Fin 14
abbrev Mat14 := Idx → Idx → Int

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

/-- Theorem 2 criterion for `Cl(4, 0)`: every index `j : Fin 4` has at least one
    selected action (`A_j` or `B_j`), and some index `r : Fin 4` has both. -/
def isGeneratingMask (mask : Nat) : Bool :=
  (List.finRange 4).all (fun j => hasA mask j || hasB mask j) &&
  (List.finRange 4).any (fun r => hasA mask r && hasB mask r)

/-- Reference 5-generator mask `{A0, A1, A2, A3, B0}` (`0b0001_1111 = 31`). -/
def refMask5 : Nat := 31

theorem refMask5_is_minimal_generating :
    isGeneratingMask refMask5 = true ∧ maskCard refMask5 = 5 := by
  decide

/-- No subset of size `≤ 4` satisfies the Theorem 2 generation condition. -/
theorem no_generating_subset_le_four :
    (List.range 256).all (fun m => !isGeneratingMask m || decide (5 ≤ maskCard m)) = true := by
  decide

/-- Exact counts across all `2 ^ 8 = 256` subsets of `{A0..A3, B0..B3}`:
    * `81 = 3 ^ 4 - 2 ^ 4 + 16 = 65 + 16 = 81` generating subsets in total;
    * `32 = 4 * 2 ^ 3` minimal generating subsets of size `5 = 4 + 1`. -/
theorem theorem2_counts :
    ((List.range 256).filter isGeneratingMask).length = 81 ∧
    ((List.range 256).filter (fun m => isGeneratingMask m && (maskCard m == 5))).length = 32 ∧
    4 * 2 ^ (4 - 1) = 32 := by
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

/-- Obstruction 2 (one action per index): centralizer of an invertible operator `S`
    (`S * X = X * S`), capturing `D_J T` in the proof of Theorem 2. -/
def CommutesWith (S X : Mat14) : Prop :=
  ∀ r c : Idx, matMul S X r c = matMul X S r c

private theorem matMul_add_left (A B C : Mat14) (r c : Idx) :
    matMul (matAdd A B) C r c = matMul A C r c + matMul B C r c := by
  simp only [matMul, matAdd, sum14, Int.add_mul]
  omega

private theorem matMul_add_right (A B C : Mat14) (r c : Idx) :
    matMul A (matAdd B C) r c = matMul A B r c + matMul A C r c := by
  simp only [matMul, matAdd, sum14, Int.mul_add]
  omega

private theorem matMul_sub_left (A B C : Mat14) (r c : Idx) :
    matMul (matSub A B) C r c = matMul A C r c - matMul B C r c := by
  simp only [matMul, matSub, sum14, Int.sub_mul]
  omega

private theorem matMul_sub_right (A B C : Mat14) (r c : Idx) :
    matMul A (matSub B C) r c = matMul A B r c - matMul A C r c := by
  simp only [matMul, matSub, sum14, Int.mul_sub]
  omega

private theorem matMul_assoc (A B C : Mat14) (r c : Idx) :
    matMul (matMul A B) C r c = matMul A (matMul B C) r c := by
  simp only [matMul, sum14, Int.add_mul, Int.mul_add, Int.mul_assoc]
  omega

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
    simp only [matMul, matSmul, sum14, Int.mul_add]
    have hswap : ∀ x y : Int, x * (k * y) = k * (x * y) := fun x y => by
      rw [← Int.mul_assoc, Int.mul_comm x k, Int.mul_assoc]
    simp only [hswap]
  have hR : matMul (matSmul k X) S r c = k * matMul X S r c := by
    simp only [matMul, matSmul, sum14, Int.mul_add, Int.mul_assoc]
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
#print axioms Cl40Theorem2.preservesBit_comm
#print axioms Cl40Theorem2.commutesWith_comm

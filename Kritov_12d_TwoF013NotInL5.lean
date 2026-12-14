/-
  Kritov_12d_TwoF013NotInL5.lean
  Micro-module 4 (Pure Lean 4, zero Mathlib dependencies):
  Soundness bridge, closure of Invariant9 under +, -, smul, congr,
  all 5 Cl(4,0) generators satisfying Invariant9, and exclusion of 2 * F(0,13).
-/

namespace IntegralLatticeCl40FinalExclusion

abbrev Idx := Fin 14
abbrev Mat14 := Idx → Idx → Int

def matAdd (X Y : Mat14) : Mat14 := fun i j => X i j + Y i j
def matSub (X Y : Mat14) : Mat14 := fun i j => X i j - Y i j
def matSmul (c : Int) (X : Mat14) : Mat14 := fun i j => c * X i j

def E (u v : Idx) : Mat14 := fun i j => if i = u ∧ j = v then 1 else 0
def F (u v : Idx) : Mat14 := fun i j => E u v i j - E v u i j

def i0 : Idx := ⟨0, by decide⟩
def i1 : Idx := ⟨1, by decide⟩
def i2 : Idx := ⟨2, by decide⟩
def i3 : Idx := ⟨3, by decide⟩
def i4 : Idx := ⟨4, by decide⟩
def i5 : Idx := ⟨5, by decide⟩
def i6 : Idx := ⟨6, by decide⟩
def i7 : Idx := ⟨7, by decide⟩
def i8 : Idx := ⟨8, by decide⟩
def i9 : Idx := ⟨9, by decide⟩
def i10 : Idx := ⟨10, by decide⟩
def i11 : Idx := ⟨11, by decide⟩
def i12 : Idx := ⟨12, by decide⟩
def i13 : Idx := ⟨13, by decide⟩

def F013 : Mat14 := F i0 i13

def compIdx (u : Idx) : Idx := ⟨13 - u.val, by omega⟩

def tau (X : Mat14) : Int :=
  X i0 i13 + X i1 i12 + X i2 i11 + X i3 i10 + X i4 i9 + X i5 i8 + X i6 i7

def Invariant9 (X : Mat14) : Prop :=
  (∀ i j, X i j = - X j i) ∧
  (∀ u v, (X u v - X (compIdx u) (compIdx v)) % 2 = 0) ∧
  (∀ u, X u (compIdx u) % 2 = 0) ∧
  (tau X % 4 = 0)

def all14 (p : Idx → Bool) : Bool :=
  p i0 && p i1 && p i2 && p i3 && p i4 && p i5 && p i6 &&
  p i7 && p i8 && p i9 && p i10 && p i11 && p i12 && p i13

theorem forall_fin14 {p : Idx → Bool} (h : all14 p = true) : ∀ i : Idx, p i = true := by
  simp only [all14, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
  intro ⟨k, hk⟩
  match k with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5
  | 6 => exact h6
  | 7 => exact h7
  | 8 => exact h8
  | 9 => exact h9
  | 10 => exact h10
  | 11 => exact h11
  | 12 => exact h12
  | 13 => exact h13

def checkInv9 (X : Mat14) : Bool :=
  all14 (fun i => all14 (fun j => X i j == - X j i)) &&
  all14 (fun u => all14 (fun v => (X u v - X (compIdx u) (compIdx v)) % 2 == 0)) &&
  all14 (fun u => X u (compIdx u) % 2 == 0) &&
  (tau X % 4 == 0)

theorem inv9_of_checkInv9 {X : Mat14} (h : checkInv9 X = true) : Invariant9 X := by
  simp only [checkInv9, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hskew, hcomp⟩, hanti⟩, htau⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    have hij := forall_fin14 (forall_fin14 hskew i) j
    simpa [beq_iff_eq] using hij
  · intro u v
    have huv := forall_fin14 (forall_fin14 hcomp u) v
    simpa [beq_iff_eq] using huv
  · intro u
    have hu := forall_fin14 hanti u
    simpa [beq_iff_eq] using hu
  · exact htau

/-! ### Pure Lean 4 Arithmetic Helpers & Closure Properties -/

theorem mul_mod2_zero (c x : Int) (hx : x % 2 = 0) : (c * x) % 2 = 0 := by
  have hk : x = 2 * (x / 2) := by omega
  apply (Int.dvd_iff_emod_eq_zero (a := 2) (b := c * x)).mp
  refine ⟨c * (x / 2), ?_⟩
  calc c * x = c * (2 * (x / 2)) := by rw [hk]
    _ = 2 * (c * (x / 2)) := by rw [Int.mul_left_comm]

theorem mul_mod4_zero (c x : Int) (hx : x % 4 = 0) : (c * x) % 4 = 0 := by
  have hk : x = 4 * (x / 4) := by omega
  apply (Int.dvd_iff_emod_eq_zero (a := 4) (b := c * x)).mp
  refine ⟨c * (x / 4), ?_⟩
  calc c * x = c * (4 * (x / 4)) := by rw [hk]
    _ = 4 * (c * (x / 4)) := by rw [Int.mul_left_comm]

theorem inv9_add {X Y : Mat14} (hX : Invariant9 X) (hY : Invariant9 Y) :
    Invariant9 (matAdd X Y) := by
  rcases hX with ⟨hX1, hX2, hX3, hX4⟩
  rcases hY with ⟨hY1, hY2, hY3, hY4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j; simp only [matAdd, hX1 i j, hY1 i j]; omega
  · intro u v
    have a := hX2 u v; have b := hY2 u v
    simp only [matAdd]; omega
  · intro u
    have a := hX3 u; have b := hY3 u
    simp only [matAdd]; omega
  · have a := hX4; have b := hY4
    have htau : tau (matAdd X Y) = tau X + tau Y := by simp only [tau, matAdd]; omega
    omega

theorem inv9_sub {X Y : Mat14} (hX : Invariant9 X) (hY : Invariant9 Y) :
    Invariant9 (matSub X Y) := by
  rcases hX with ⟨hX1, hX2, hX3, hX4⟩
  rcases hY with ⟨hY1, hY2, hY3, hY4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j; simp only [matSub, hX1 i j, hY1 i j]; omega
  · intro u v
    have a := hX2 u v; have b := hY2 u v
    simp only [matSub]; omega
  · intro u
    have a := hX3 u; have b := hY3 u
    simp only [matSub]; omega
  · have a := hX4; have b := hY4
    have htau : tau (matSub X Y) = tau X - tau Y := by simp only [tau, matSub]; omega
    omega

theorem inv9_smul (c : Int) {X : Mat14} (hX : Invariant9 X) :
    Invariant9 (matSmul c X) := by
  rcases hX with ⟨hX1, hX2, hX3, hX4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j; simp only [matSmul, hX1 i j, Int.mul_neg]
  · intro u v
    simp only [matSmul, ← Int.mul_sub]
    exact mul_mod2_zero c _ (hX2 u v)
  · intro u
    simp only [matSmul]
    exact mul_mod2_zero c _ (hX3 u)
  · have htau : tau (matSmul c X) = c * tau X := by
      simp only [tau, matSmul, ← Int.mul_add]
    rw [htau]
    exact mul_mod4_zero c _ hX4

theorem inv9_congr {X Y : Mat14} (heq : ∀ i j, X i j = Y i j) (hX : Invariant9 X) :
    Invariant9 Y := by
  rcases hX with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j; rw [← heq i j, ← heq j i]; exact h1 i j
  · intro u v; rw [← heq u v, ← heq (compIdx u) (compIdx v)]; exact h2 u v
  · intro u; rw [← heq u (compIdx u)]; exact h3 u
  · have htau : tau Y = tau X := by simp only [tau, heq]
    rw [htau]; exact h4

/-! ### Cl(4,0) Generators & Verification -/

def popcount4 (m : Nat) : Nat :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) + ((m >>> 3) &&& 1)

def clSign (a b : Nat) : Int :=
  let swaps :=
    ((b &&& 1) * popcount4 (a >>> 1)) +
    (((b >>> 1) &&& 1) * popcount4 (a >>> 2)) +
    (((b >>> 2) &&& 1) * popcount4 (a >>> 3))
  if swaps % 2 == 0 then 1 else -1

def phaseFactor (mc : Nat) : Int :=
  if popcount4 mc % 2 == 1 then 1 else -1

def genA_raw (j : Fin 4) : Mat14 := fun row col =>
  let bCol := col.val + 1
  let bRow := row.val + 1
  let bitJ := 1 <<< j.val
  let bProd := bitJ ^^^ bCol
  if bProd == bRow then phaseFactor bCol * clSign bitJ bCol else 0

def genB_raw (j : Fin 4) : Mat14 := fun row col =>
  let bCol := col.val + 1
  let bRow := row.val + 1
  let bitJ := 1 <<< j.val
  let bProd := bCol ^^^ bitJ
  if bProd == bRow then phaseFactor bCol * clSign bCol bitJ else 0

def A0 : Mat14 := genA_raw ⟨0, by decide⟩
def A1 : Mat14 := genA_raw ⟨1, by decide⟩
def A2 : Mat14 := genA_raw ⟨2, by decide⟩
def A3 : Mat14 := genA_raw ⟨3, by decide⟩
def B0 : Mat14 := genB_raw ⟨0, by decide⟩

theorem inv9_A0 : Invariant9 A0 := inv9_of_checkInv9 (by decide +kernel)
theorem inv9_A1 : Invariant9 A1 := inv9_of_checkInv9 (by decide +kernel)
theorem inv9_A2 : Invariant9 A2 := inv9_of_checkInv9 (by decide +kernel)
theorem inv9_A3 : Invariant9 A3 := inv9_of_checkInv9 (by decide +kernel)
theorem inv9_B0 : Invariant9 B0 := inv9_of_checkInv9 (by decide +kernel)

/-! ### Main Non-Membership Theorem -/

theorem not_inv9_two_F013 : ¬ Invariant9 (matSmul 2 F013) := by
  intro h
  rcases h with ⟨_, _, _, htau⟩
  have hval : tau (matSmul 2 F013) % 4 = 2 := by decide +kernel
  omega

end IntegralLatticeCl40FinalExclusion

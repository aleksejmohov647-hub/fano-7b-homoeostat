/-
  Kritov_12c_Invariant9Bridge.lean
  Micro-module 3: Soundness bridge checkInv9 X = true -> Invariant9 X,
  O(1) Grid14 cached generators from Kritov_11, and exclusion of 2 * F(0,13).
-/

namespace IntegralLatticeCl40Inv9Bridge

abbrev Idx := Fin 14
abbrev Mat14 := Idx → Idx → Int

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
  all14 (fun i => all14 (fun j => decide (X i j = - X j i))) &&
  all14 (fun u => all14 (fun v => decide ((X u v - X (compIdx u) (compIdx v)) % 2 = 0))) &&
  all14 (fun u => decide (X u (compIdx u) % 2 = 0)) &&
  decide (tau X % 4 = 0)

theorem inv9_of_checkInv9 {X : Mat14} (h : checkInv9 X = true) : Invariant9 X := by
  simp only [checkInv9, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hskew, hcomp⟩, hanti⟩, htau⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    exact of_decide_eq_true (forall_fin14 (forall_fin14 hskew i) j)
  · intro u v
    exact of_decide_eq_true (forall_fin14 (forall_fin14 hcomp u) v)
  · intro u
    exact of_decide_eq_true (forall_fin14 hanti u)
  · exact of_decide_eq_true htau

structure Row14 where
  c0 : Int; c1 : Int; c2 : Int; c3 : Int; c4 : Int; c5 : Int; c6 : Int
  c7 : Int; c8 : Int; c9 : Int; c10 : Int; c11 : Int; c12 : Int; c13 : Int

def Row14.get (r : Row14) (j : Idx) : Int :=
  match j.val with

  | 0 => r.c0 | 1 => r.c1 | 2 => r.c2 | 3 => r.c3 | 4 => r.c4 | 5 => r.c5 | 6 => r.c6
  | 7 => r.c7 | 8 => r.c8 | 9 => r.c9 | 10 => r.c10 | 11 => r.c11 | 12 => r.c12 | _ => r.c13

structure Grid14 where
  r0 : Row14; r1 : Row14; r2 : Row14; r3 : Row14; r4 : Row14; r5 : Row14; r6 : Row14
  r7 : Row14; r8 : Row14; r9 : Row14; r10 : Row14; r11 : Row14; r12 : Row14; r13 : Row14

def Grid14.get (g : Grid14) (i j : Idx) : Int :=
  let row := match i.val with

    | 0 => g.r0 | 1 => g.r1 | 2 => g.r2 | 3 => g.r3 | 4 => g.r4 | 5 => g.r5 | 6 => g.r6
    | 7 => g.r7 | 8 => g.r8 | 9 => g.r9 | 10 => g.r10 | 11 => g.r11 | 12 => g.r12 | _ => g.r13
  row.get j

def packRow (M : Mat14) (i : Idx) : Row14 :=
  { c0 := M i i0, c1 := M i i1, c2 := M i i2, c3 := M i i3, c4 := M i i4, c5 := M i i5, c6 := M i i6,
    c7 := M i i7, c8 := M i i8, c9 := M i i9, c10 := M i i10, c11 := M i i11, c12 := M i i12, c13 := M i i13 }

def packGrid (M : Mat14) : Grid14 :=
  { r0 := packRow M i0, r1 := packRow M i1, r2 := packRow M i2, r3 := packRow M i3,
    r4 := packRow M i4, r5 := packRow M i5, r6 := packRow M i6, r7 := packRow M i7,
    r8 := packRow M i8, r9 := packRow M i9, r10 := packRow M i10, r11 := packRow M i11,
    r12 := packRow M i12, r13 := packRow M i13 }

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

def A0_grid : Grid14 := packGrid (genA_raw ⟨0, by decide⟩)
def A1_grid : Grid14 := packGrid (genA_raw ⟨1, by decide⟩)
def A2_grid : Grid14 := packGrid (genA_raw ⟨2, by decide⟩)
def A3_grid : Grid14 := packGrid (genA_raw ⟨3, by decide⟩)
def B0_grid : Grid14 := packGrid (genB_raw ⟨0, by decide⟩)

def A0 : Mat14 := A0_grid.get
def A1 : Mat14 := A1_grid.get
def A2 : Mat14 := A2_grid.get
def A3 : Mat14 := A3_grid.get
def B0 : Mat14 := B0_grid.get

theorem inv9_A0 : Invariant9 A0 := inv9_of_checkInv9 (by decide)
theorem inv9_A1 : Invariant9 A1 := inv9_of_checkInv9 (by decide)
theorem inv9_A2 : Invariant9 A2 := inv9_of_checkInv9 (by decide)
theorem inv9_A3 : Invariant9 A3 := inv9_of_checkInv9 (by decide)
theorem inv9_B0 : Invariant9 B0 := inv9_of_checkInv9 (by decide)

theorem not_inv9_two_F013 : ¬ Invariant9 (matSmul 2 F013) := by
  intro h
  rcases h with ⟨_, _, _, htau⟩
  have hval : tau (matSmul 2 F013) % 4 = 2 := by decide
  omega

end IntegralLatticeCl40Inv9Bridge

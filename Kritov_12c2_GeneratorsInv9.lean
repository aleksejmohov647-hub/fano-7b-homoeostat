/-
  Kritov_12c2_GeneratorsInv9.lean
  Micro-module 3b: Kernel-checked verification that A0, A1, A2, A3, B0
  satisfy checkInv9 = true using fast Int.beq (==).
-/

namespace IntegralLatticeCl40GeneratorsInv9

abbrev Idx := Fin 14
abbrev Mat14 := Idx → Idx → Int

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

def compIdx (u : Idx) : Idx := ⟨13 - u.val, by omega⟩

def tau (X : Mat14) : Int :=
  X i0 i13 + X i1 i12 + X i2 i11 + X i3 i10 + X i4 i9 + X i5 i8 + X i6 i7

def all14 (p : Idx → Bool) : Bool :=
  p i0 && p i1 && p i2 && p i3 && p i4 && p i5 && p i6 &&
  p i7 && p i8 && p i9 && p i10 && p i11 && p i12 && p i13

def checkSkew (X : Mat14) : Bool :=
  all14 (fun i => all14 (fun j => X i j == - X j i))

def checkComp (X : Mat14) : Bool :=
  all14 (fun u => all14 (fun v => (X u v - X (compIdx u) (compIdx v)) % 2 == 0))

def checkAnti (X : Mat14) : Bool :=
  all14 (fun u => X u (compIdx u) % 2 == 0)

def checkTau (X : Mat14) : Bool :=
  tau X % 4 == 0

def checkInv9 (X : Mat14) : Bool :=
  checkSkew X && checkComp X && checkAnti X && checkTau X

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

theorem check_A0 : checkInv9 A0 = true := by decide +kernel
theorem check_A1 : checkInv9 A1 = true := by decide +kernel
theorem check_A2 : checkInv9 A2 = true := by decide +kernel
theorem check_A3 : checkInv9 A3 = true := by decide +kernel
theorem check_B0 : checkInv9 B0 = true := by decide +kernel

end IntegralLatticeCl40GeneratorsInv9

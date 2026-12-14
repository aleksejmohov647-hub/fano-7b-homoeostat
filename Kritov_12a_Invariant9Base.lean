/-
  Kritov_12a_Invariant9Base.lean
  Micro-module 1: Fast computable Formula 9 check on the 5 generators and 2*F(0,13).
-/

namespace IntegralLatticeCl40Inv9Base

abbrev Idx := Fin 14
abbrev Mat14 := Idx → Idx → Int

def matSmul (c : Int) (X : Mat14) : Mat14 := fun i j => c * X i j

structure Row14 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
  c7 : Int
  c8 : Int
  c9 : Int
  c10 : Int
  c11 : Int
  c12 : Int
  c13 : Int

def Row14.get (r : Row14) (j : Idx) : Int :=
  match j.val with
  | 0 => r.c0
  | 1 => r.c1
  | 2 => r.c2
  | 3 => r.c3
  | 4 => r.c4
  | 5 => r.c5
  | 6 => r.c6
  | 7 => r.c7
  | 8 => r.c8
  | 9 => r.c9
  | 10 => r.c10
  | 11 => r.c11
  | 12 => r.c12
  | _ => r.c13

structure Grid14 where
  r0 : Row14
  r1 : Row14
  r2 : Row14
  r3 : Row14
  r4 : Row14
  r5 : Row14
  r6 : Row14
  r7 : Row14
  r8 : Row14
  r9 : Row14
  r10 : Row14
  r11 : Row14
  r12 : Row14
  r13 : Row14

def Grid14.get (g : Grid14) (i j : Idx) : Int :=
  let row := match i.val with
    | 0 => g.r0
    | 1 => g.r1
    | 2 => g.r2
    | 3 => g.r3
    | 4 => g.r4
    | 5 => g.r5
    | 6 => g.r6
    | 7 => g.r7
    | 8 => g.r8
    | 9 => g.r9
    | 10 => g.r10
    | 11 => g.r11
    | 12 => g.r12
    | _ => g.r13
  row.get j

def packRow (M : Mat14) (i : Idx) : Row14 :=
  { c0 := M i ⟨0, by decide⟩, c1 := M i ⟨1, by decide⟩, c2 := M i ⟨2, by decide⟩,
    c3 := M i ⟨3, by decide⟩, c4 := M i ⟨4, by decide⟩, c5 := M i ⟨5, by decide⟩,
    c6 := M i ⟨6, by decide⟩, c7 := M i ⟨7, by decide⟩, c8 := M i ⟨8, by decide⟩,
    c9 := M i ⟨9, by decide⟩, c10 := M i ⟨10, by decide⟩, c11 := M i ⟨11, by decide⟩,
    c12 := M i ⟨12, by decide⟩, c13 := M i ⟨13, by decide⟩ }

def packGrid (M : Mat14) : Grid14 :=
  { r0 := packRow M ⟨0, by decide⟩, r1 := packRow M ⟨1, by decide⟩,
    r2 := packRow M ⟨2, by decide⟩, r3 := packRow M ⟨3, by decide⟩,
    r4 := packRow M ⟨4, by decide⟩, r5 := packRow M ⟨5, by decide⟩,
    r6 := packRow M ⟨6, by decide⟩, r7 := packRow M ⟨7, by decide⟩,
    r8 := packRow M ⟨8, by decide⟩, r9 := packRow M ⟨9, by decide⟩,
    r10 := packRow M ⟨10, by decide⟩, r11 := packRow M ⟨11, by decide⟩,
    r12 := packRow M ⟨12, by decide⟩, r13 := packRow M ⟨13, by decide⟩ }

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

def genB0_raw : Mat14 := fun row col =>
  let bCol := col.val + 1
  let bRow := row.val + 1
  let bProd := bCol ^^^ 1
  if bProd == bRow then phaseFactor bCol * clSign bCol 1 else 0

def A0 : Mat14 := (packGrid (genA_raw ⟨0, by decide⟩)).get
def A1 : Mat14 := (packGrid (genA_raw ⟨1, by decide⟩)).get
def A2 : Mat14 := (packGrid (genA_raw ⟨2, by decide⟩)).get
def A3 : Mat14 := (packGrid (genA_raw ⟨3, by decide⟩)).get
def B0 : Mat14 := (packGrid genB0_raw).get

def F013 : Mat14 := fun r c =>
  if r.val == 0 && c.val == 13 then 1
  else if r.val == 13 && c.val == 0 then -1
  else 0

/-! ### Fast Computable Boolean Check for Formula 9 -/

def allBelow : (n : Nat) → (hn : n ≤ 14) → (Idx → Bool) → Bool
  | 0, _, _ => true
  | k + 1, hk, p => p ⟨k, by omega⟩ && allBelow k (by omega) p

def compIdx (u : Idx) : Idx := ⟨13 - u.val, by omega⟩

def tau (X : Mat14) : Int :=
  X ⟨0, by decide⟩ ⟨13, by decide⟩ + X ⟨1, by decide⟩ ⟨12, by decide⟩ +
  X ⟨2, by decide⟩ ⟨11, by decide⟩ + X ⟨3, by decide⟩ ⟨10, by decide⟩ +
  X ⟨4, by decide⟩ ⟨9, by decide⟩ + X ⟨5, by decide⟩ ⟨8, by decide⟩ +
  X ⟨6, by decide⟩ ⟨7, by decide⟩

def checkInv9 (X : Mat14) : Bool :=
  allBelow 14 (by decide) (fun i =>
    allBelow (i.val + 1) (by omega) (fun j => X i j == - X j i)) &&
  allBelow 14 (by decide) (fun u =>
    allBelow 14 (by decide) (fun v => (X u v - X (compIdx u) (compIdx v)) % 2 == 0)) &&
  allBelow 14 (by decide) (fun u => X u (compIdx u) % 2 == 0) &&
  (tau X % 4 == 0)

theorem checkInv9_gens :
    checkInv9 A0 = true ∧ checkInv9 A1 = true ∧ checkInv9 A2 = true ∧
    checkInv9 A3 = true ∧ checkInv9 B0 = true := by
  decide

theorem checkInv9_two_F013 : checkInv9 (matSmul 2 F013) = false := by
  decide

end IntegralLatticeCl40Inv9Base

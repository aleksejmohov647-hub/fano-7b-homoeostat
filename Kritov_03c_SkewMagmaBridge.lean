/-!
================================================================================
  Kritov_03c_d_SkewMagmaBridge.lean (Block 3c-d — Hardened Compression Magma)
  Pure Lean 4 (Init only, zero Mathlib, zero sorry, zero custom axioms)
================================================================================
-/

namespace Kritov03cd

abbrev FanoPt := Fin 7
abbrev FanoLine := Fin 7

def singerTriad (k : FanoLine) : FanoPt × FanoPt × FanoPt :=
  let s (d : Nat) : FanoPt := ⟨(d + k.val) % 7, Nat.mod_lt _ (by decide)⟩
  (s 1, s 2, s 4)

def incident (p : FanoPt) (l : FanoLine) : Bool :=
  let (a, b, c) := singerTriad l
  p == a || p == b || p == c

def allPts : List FanoPt := List.finRange 7
def allLines : List FanoLine := List.finRange 7

def triadSign (t : FanoPt × FanoPt × FanoPt) (p q : FanoPt) : Int :=
  let (a, b, c) := t
  if (p == a && q == b) || (p == b && q == c) || (p == c && q == a) then 1
  else if (p == b && q == a) || (p == c && q == b) || (p == a && q == c) then -1
  else 0

def octSign (p q : FanoPt) : Int :=
  allLines.foldl (fun acc l => acc + triadSign (singerTriad l) p q) 0

def maskToFanoPt (m : Nat) : FanoPt :=
  let t := if m ≤ 15 - m then m else 15 - m
  match t with
  | 1 => ⟨6, by decide⟩
  | 2 => ⟨5, by decide⟩
  | 3 => ⟨1, by decide⟩
  | 4 => ⟨3, by decide⟩
  | 5 => ⟨4, by decide⟩
  | 6 => ⟨2, by decide⟩
  | 7 => ⟨0, by decide⟩
  | _ => ⟨0, by decide⟩

def genFanoPt (j : Fin 4) : FanoPt :=
  maskToFanoPt (1 <<< j.val)

def refLineIdx : Fin 4 → FanoLine
  | ⟨0, _⟩ => ⟨3, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨3, by decide⟩
  | ⟨3, _⟩ => ⟨0, by decide⟩

def etaRule (j : Fin 4) (m : Nat) : Int :=
  let base : Int := if incident (maskToFanoPt m) (refLineIdx j) then 1 else -1
  let upperFlip : Bool := !(m < 8) && (j.val == 0 || j.val == 2)
  if upperFlip then -base else base

def popcount4 (m : Nat) : Nat :=
  [0, 1, 2, 3].foldl (fun acc b => acc + ((m >>> b) &&& 1)) 0

def cardIWithoutJ (j : Fin 4) (m : Nat) : Nat :=
  popcount4 m - ((m >>> j.val) &&& 1)

def kernelMasks (j : Fin 4) : List Nat :=
  ((List.range 14).map fun x => x + 1).filter fun m => maskToFanoPt m == genFanoPt j

theorem kernel_defect_epsilon_two :
    ((List.finRange 4).all fun j =>
      let km := kernelMasks j
      (km.length == 2) &&
      km.contains (1 <<< j.val) &&
      km.contains (15 - (1 <<< j.val))) = true ∧
    14 - 2 = 12 := by
  decide

def cl40MulSign (a b : Nat) : Int :=
  let invs := [0, 1, 2, 3].foldl (fun acc i =>
    if ((a >>> i) &&& 1) == 1 then
      acc + ([0, 1, 2, 3].filter fun j => j < i && (((b >>> j) &&& 1) == 1)).length
    else acc) 0
  if invs % 2 == 0 then 1 else -1

abbrev WTerm := Int × Nat

def wMul (x y : WTerm) : WTerm :=
  let (sx, mx) := x
  let (sy, my) := y
  if sx == 0 || sy == 0 || mx == 0 || mx == 15 || my == 0 || my == 15 then (0, 0)
  else
    let mout := mx ^^^ my
    if mout == 0 || mout == 15 then (0, 0)
    else (sx * sy * cl40MulSign mx my, mout)

def nonAssocTriplesCount : Nat :=
  let masks := (List.range 14).map fun x => x + 1
  let triples := (List.finRange 4).flatMap fun j1 =>
    masks.flatMap fun m =>
      (List.finRange 4).map fun j2 => (j1, m, j2)
  (triples.filter fun (j1, m, j2) =>
    let g1 : WTerm := (1, 1 <<< j1.val)
    let wm : WTerm := (1, m)
    let g2 : WTerm := (1, 1 <<< j2.val)
    !(wMul (wMul g1 wm) g2 == wMul g1 (wMul wm g2))).length

def fanoThirdPt (p q : FanoPt) : FanoPt :=
  let line := (allLines.filter fun l => incident p l && incident q l).headD ⟨0, by decide⟩
  (allPts.filter fun r => incident r line && !(r == p) && !(r == q)).headD ⟨0, by decide⟩

def allActiveProjectedOk : Bool :=
  let masks := (List.range 14).map fun x => x + 1
  let active := ((List.finRange 4).flatMap fun j => masks.map fun m => (j, m)).filter fun (j, m) =>
    !(maskToFanoPt m == genFanoPt j)
  active.all fun (j, m) =>
    let (sR, mR) := wMul (1, m) (1, 1 <<< j.val)
    let (sL, mL) := wMul (1, 1 <<< j.val) (1, m)
    let expectedSignR := octSign (genFanoPt j) (maskToFanoPt m) * etaRule j m
    let parity : Int := if cardIWithoutJ j m % 2 == 0 then 1 else -1
    let expectedSignL := parity * expectedSignR
    let expectedPt := fanoThirdPt (genFanoPt j) (maskToFanoPt m)
    (sR == expectedSignR) && (maskToFanoPt mR == expectedPt) &&
    (sL == expectedSignL) && (maskToFanoPt mL == expectedPt)

theorem clifford_to_fano_projection_bridge :
    wMul (wMul (1, 1) (1, 1)) (1, 2) = (0, 0) ∧
    wMul (1, 1) (wMul (1, 1) (1, 2)) = (1, 2) ∧
    nonAssocTriplesCount = 48 ∧
    allActiveProjectedOk = true := by
  decide

def pg42Points : List Nat := (List.range 31).map fun x => x + 1
def sheetPlus : List Nat := (List.range 14).map fun x => x + 1
def sheetMinus : List Nat := sheetPlus.map fun m => m ^^^ 16
def axisCore3 : List Nat := [15, 16, 15 ^^^ 16]

theorem pg42_closure_and_section12 :
    pg42Points.length = 31 ∧
    sheetPlus.length = 14 ∧
    sheetMinus.length = 14 ∧
    axisCore3.length = 3 ∧
    (axisCore3.all fun x => axisCore3.all fun y =>
      x == y || axisCore3.contains (x ^^^ y)) = true ∧
    (sheetPlus.all fun x => !(sheetMinus.contains x) && !(axisCore3.contains x)) = true ∧
    (sheetMinus.all fun x => !(axisCore3.contains x)) = true ∧
    (pg42Points.all fun x => sheetPlus.contains x || sheetMinus.contains x || axisCore3.contains x) = true ∧
    (∀ x y : Nat, ¬ (14 * x + y = 31 ∧ y = 0)) ∧
    (∀ X Y : Nat, 14 * X + Y = 434 ∧ Y = 0 → X = 31) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro x y ⟨h1, h2⟩
    omega
  · intro X Y ⟨h1, h2⟩
    omega

end Kritov03cd

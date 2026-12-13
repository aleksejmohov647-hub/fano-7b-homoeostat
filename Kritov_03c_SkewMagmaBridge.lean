/-!
================================================================================
  Kritov_03c_CliffordFanoBridge.lean (Block 3c-1 — Bilateral Cl(4,0) -> PG(2,2))
  1. Kernel Defect `ε = 2` (`14 - ε = 12 = |H_12|`): Exact proof that for each
     generator `j ∈ Fin 4`, precisely `ε = 2` masks (`2^j` and `15 - 2^j`)
     collapse onto `p_j`.
  2. True Truncated Clifford Product `⊙_W` on the 14D Subspace `W`:
     - Proves `(e_1 ⊙_W e_1) ⊙_W e_2 = 0 ≠ e_2 = e_1 ⊙_W (e_1 ⊙_W e_2)` and counts
       all `48` non-associative generator-state-generator triples out of `224`.
  3. Bilateral Functorial Projection Law (`Cl(4,0) ->> PG(2,2)`):
     - Proves that for all `48` active transitions `(j, m)`, BOTH the right
       action `e_m ⊙_W e_j` and the left action `e_j ⊙_W e_m` project under
       `maskToFanoPt` to `fanoThirdPt p_j p(m)` with exact signs
       `s_R = octSign(p_j, p(m)) * η(j, m)` and `s_L = (-1)^{|I \ {j}|} * s_R`.

  Pure Lean 4 (Init only, zero Mathlib, zero sorry, zero custom axioms)
================================================================================
-/

namespace Kritov03c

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

/-- Theorem 3c.1 (Exact Shift Defect `ε = 2` per Generator). -/
theorem kernel_defect_epsilon_two :
    ((List.finRange 4).all fun j =>
      let km := kernelMasks j
      (km.length == 2) &&
      (km == [1 <<< j.val, 15 - (1 <<< j.val)])) = true ∧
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

/-- Theorem 3c.2 (Truncated Clifford Product `⊙_W` & Bilateral Bridge to `PG(2,2)`):
    1. Non-associativity witness & exact count (`48` out of `224` triples).
    2. Both right `e_m ⊙_W e_j` and left `e_j ⊙_W e_m` actions project to
       `fanoThirdPt p_j p(m)` with exact signs `(s_R, s_L)` on all `48` transitions. -/
theorem clifford_to_fano_projection_bridge :
    wMul (wMul (1, 1) (1, 1)) (1, 2) = (0, 0) ∧
    wMul (1, 1) (wMul (1, 1) (1, 2)) = (1, 2) ∧
    nonAssocTriplesCount = 48 ∧
    allActiveProjectedOk = true := by
  decide

end Kritov03c

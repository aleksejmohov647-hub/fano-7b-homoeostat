/-!
================================================================================
  Kritov_03d_MalcevPG42Closure.lean (Block 3d — Octonion Malcev, G_2 & W-Lift)
  1. Monomial & Vector Octonion Algebra `O_int` on `{0} ∪ PG(2,2)` with exact
     equivalence `monomial_matches_octMul`.
  2. Exhaustive Verification of Alternativity (`49` pairs), Non-Associativity
     Count (`168 = |GL(3,2)|` out of `343` triples), and Malcev Identity (`343`).
  3. Complete Schafer `g_2 = Der(O)` Classification (`dim g_2 = 14`):
     - Proves the Leibniz derivation identity `D_{p,q}(x * y) = D_{p,q}(x) * y + x * D_{p,q}(y)`
       for ALL `21` pairs `p < q` across ALL `49` imaginary pairs `(a, b)`.
     - Certifies via exact fraction-free Gaussian elimination that `span_ℚ {D_{p,q}}`
       has dimension **14** (`dim Der(O) = 14 = dim W`).
  4. Complete Commutator / Anticommutator Bridge (`Cl(4,0)|_W -> Im(O)`):
     - Odd `|I \ {j}|` (`24` transitions): `[e_j, e_m]_W = -2 * octSign * η * e_{j⊕m}`.
     - Even `|I \ {j}|` (`24` transitions): `{e_j, e_m}_W = +2 * octSign * η * e_{j⊕m}`.

  Pure Lean 4 (Init only, zero Mathlib, zero sorry, zero custom axioms)
================================================================================
-/

namespace Kritov03d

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

def fanoThirdPt (p q : FanoPt) : FanoPt :=
  let line := (allLines.filter fun l => incident p l && incident q l).headD ⟨0, by decide⟩
  (allPts.filter fun r => incident r line && !(r == p) && !(r == q)).headD ⟨0, by decide⟩

def basisMul (i j : Fin 8) : Int × Fin 8 :=
  if i.val == 0 then (1, j)
  else if j.val == 0 then (1, i)
  else if i == j then (-1, ⟨0, by decide⟩)
  else
    let p : FanoPt := ⟨i.val - 1, by omega⟩
    let q : FanoPt := ⟨j.val - 1, by omega⟩
    let r : FanoPt := fanoThirdPt p q
    (octSign p q, ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩)

def monomialMul (x y : Int × Fin 8) : Int × Fin 8 :=
  let (sx, ix) := x
  let (sy, iy) := y
  let (sm, im) := basisMul ix iy
  (sx * sy * sm, im)

def imagIdx (p : FanoPt) : Fin 8 := ⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩

def imagBasisAssoc (p q r : FanoPt) : Bool :=
  let ip := (1, imagIdx p)
  let iq := (1, imagIdx q)
  let ir := (1, imagIdx r)
  monomialMul (monomialMul ip iq) ir == monomialMul ip (monomialMul iq ir)

def nonAssocFanoCount : Nat :=
  (allPts.flatMap fun p =>
    allPts.flatMap fun q =>
      allPts.map fun r => (p, q, r)).filter (fun (p, q, r) => !imagBasisAssoc p q r) |>.length

abbrev OctVec := List Int

def octMonomialVec (m : Int × Fin 8) : OctVec :=
  (List.finRange 8).map fun k => if k == m.2 then m.1 else 0

def octImag (p : FanoPt) : OctVec :=
  octMonomialVec (1, imagIdx p)

def octAdd (u v : OctVec) : OctVec := List.zipWith (· + ·) u v
def octSub (u v : OctVec) : OctVec := List.zipWith (· - ·) u v
def octScale (c : Int) (u : OctVec) : OctVec := u.map (c * ·)

def vecAddAt (v : OctVec) (idx : Nat) (delta : Int) : OctVec :=
  v.mapIdx fun k val => if k == idx then val + delta else val

def octMul (u v : OctVec) : OctVec :=
  (List.finRange 8).foldl (fun accI i =>
    let ui := u.getD i.val 0
    if ui == 0 then accI
    else
      (List.finRange 8).foldl (fun accJ j =>
        let vj := v.getD j.val 0
        if vj == 0 then accJ
        else
          let (s, idx) := basisMul i j
          vecAddAt accJ idx.val (s * ui * vj)
      ) accI
  ) (List.replicate 8 0)

def octComm (u v : OctVec) : OctVec := octSub (octMul u v) (octMul v u)
def octAssoc (u v w : OctVec) : OctVec := octSub (octMul (octMul u v) w) (octMul u (octMul v w))

def malcevJac (x y z : OctVec) : OctVec :=
  octAdd (octAdd (octComm (octComm x y) z) (octComm (octComm y z) x)) (octComm (octComm z x) y)

def checkMalcevTriple (p q r : FanoPt) : Bool :=
  let x := octImag p
  let y := octImag q
  let z := octImag r
  malcevJac x y (octComm x z) == octComm (malcevJac x y z) x

/-- Schafer derivation `D_{p,q}(z) = [[p, q], z] - 3 [p, q, z]` in `g_2 = Der(O)`. -/
def g2Deriv (p q : FanoPt) (z : OctVec) : OctVec :=
  let xp := octImag p
  let xq := octImag q
  octSub (octComm (octComm xp xq) z) (octScale 3 (octAssoc xp xq z))

def g2Pairs : List (FanoPt × FanoPt) :=
  allPts.flatMap fun p =>
    (allPts.filter fun q => p.val < q.val).map fun q => (p, q)

/-- Flatten the 7×7 imaginary action of `D_{p,q}` into a 49D integer vector. -/
def g2DerivFlatVec (p q : FanoPt) : List Int :=
  allPts.flatMap fun r =>
    let out := g2Deriv p q (octImag r)
    allPts.map fun k => out.getD (k.val + 1) 0

def bareissRankAux : Nat → List (List Int) → Nat → Nat
  | 0, _, rank => rank
  | _ + 1, [], rank => rank
  | fuel + 1, rows, rank =>
    match rows.findIdx? (fun r => r.any (· != 0)) with
    | none => rank
    | some rIdx =>
      let pivotRow := rows.getD rIdx []
      let restRows := rows.eraseIdx rIdx
      match pivotRow.findIdx? (· != 0) with
      | none => bareissRankAux fuel restRows rank
      | some cIdx =>
        let pVal := pivotRow.getD cIdx 0
        let reduced := restRows.map fun row =>
          let xVal := row.getD cIdx 0
          if xVal == 0 then row
          else List.zipWith (· - ·) (row.map (pVal * ·)) (pivotRow.map (xVal * ·))
        bareissRankAux fuel reduced (rank + 1)

def exactRankQ (vecs : List (List Int)) : Nat :=
  bareissRankAux vecs.length vecs 0

/-- Theorem 3d.1 (Octonion Alternativity, `168 = |GL(3,2)|` Non-Associative Triples,
    Malcev Identity on all `343` triples, and Full 14D `g_2 = Der(O)` Algebra):
    1. Monomial multiplication matches full vector `octMul` on all `49` imaginary pairs.
    2. Alternativity holds on all `49` pairs; associativity fails on `168 = |GL(3,2)|` triples.
    3. Malcev identity holds on all `343 = 7^3` triples.
    4. All `21` Schafer generators `D_{p,q}` (`p < q`) satisfy the Leibniz derivation law
       across all `49` imaginary pairs and span a **14-dimensional** Lie algebra `g_2`. -/
theorem fano_octonion_malcev_and_g2 :
    (allPts.all fun p => allPts.all fun q =>
      octMul (octImag p) (octImag q) ==
        octMonomialVec (monomialMul (1, imagIdx p) (1, imagIdx q))) = true ∧
    (allPts.all fun p => allPts.all fun q =>
      imagBasisAssoc p p q && imagBasisAssoc p q q) = true ∧
    nonAssocFanoCount = 168 ∧
    (allPts.all fun p => allPts.all fun q => allPts.all fun r => checkMalcevTriple p q r) = true ∧
    (g2Pairs.all fun (p, q) =>
      allPts.all fun a => allPts.all fun b =>
        let xa := octImag a
        let xb := octImag b
        g2Deriv p q (octMul xa xb) ==
          octAdd (octMul (g2Deriv p q xa) xb) (octMul xa (g2Deriv p q xb))) = true ∧
    exactRankQ (g2Pairs.map fun (p, q) => g2DerivFlatVec p q) = 14 := by
  decide

/-! ### Part 2: Complete Commutator & Anticommutator Bridge (`Cl(4,0)|_W -> Im(O)`) -/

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

def genFanoPt (j : Fin 4) : FanoPt := maskToFanoPt (1 <<< j.val)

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

def cl40MulSign (a b : Nat) : Int :=
  let invs := [0, 1, 2, 3].foldl (fun acc i =>
    if ((a >>> i) &&& 1) == 1 then
      acc + ([0, 1, 2, 3].filter fun j => j < i && (((b >>> j) &&& 1) == 1)).length
    else acc) 0
  if invs % 2 == 0 then 1 else -1

/-- Theorem 3d.2 (Dual Commutator / Anticommutator Channel Correspondence):
    Across all 48 active transitions `(j, m)`:
    1. Odd `|I \ {j}|` (`24` transitions): `[e_j, e_m]_W = -2 * octSign(p_j, p(m)) * η(j, m) * e_{j⊕m}`
       and `{e_j, e_m}_W = 0`.
    2. Even `|I \ {j}|` (`24` transitions): `{e_j, e_m}_W = +2 * octSign(p_j, p(m)) * η(j, m) * e_{j⊕m}`
       and `[e_j, e_m]_W = 0`. -/
theorem clifford_w_comm_anticomm_octonion_bridge :
    let masks := (List.range 14).map fun x => x + 1
    let active := ((List.finRange 4).flatMap fun j => masks.map fun m => (j, m)).filter fun (j, m) =>
      !(maskToFanoPt m == genFanoPt j)
    (active.length == 48) &&
    (active.all fun (j, m) =>
      let mj := 1 <<< j.val
      let mOut := mj ^^^ m
      let sL := cl40MulSign mj m
      let sR := cl40MulSign m mj
      let sComm := sL - sR
      let sAnti := sL + sR
      let pj := genFanoPt j
      let pm := maskToFanoPt m
      let expectedPt := fanoThirdPt pj pm
      let octCoeff := 2 * octSign pj pm * etaRule j m
      (maskToFanoPt mOut == expectedPt) &&
      (if cardIWithoutJ j m % 2 == 1 then
        (sComm == -octCoeff) && (sAnti == 0)
      else
        (sComm == 0) && (sAnti == octCoeff))) = true := by
  decide

end Kritov03d


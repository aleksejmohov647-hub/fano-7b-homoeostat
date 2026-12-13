/-!
  Kritov_03d1a_OctonionMalcev.lean (Block 3d.1a — Octonion Alternativity & Malcev)
  Pure Lean 4 (Init only, zero Mathlib, zero sorry, zero custom axioms)
-/

namespace Kritov03d1a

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

def octImag (p : FanoPt) : OctVec := octMonomialVec (1, imagIdx p)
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

def monoAssocVec (p q r : FanoPt) : OctVec :=
  let ip := (1, imagIdx p)
  let iq := (1, imagIdx q)
  let ir := (1, imagIdx r)
  octSub (octMonomialVec (monomialMul (monomialMul ip iq) ir))
         (octMonomialVec (monomialMul ip (monomialMul iq ir)))

def monoCommTerms (x y : Int × Fin 8) : List (Int × Fin 8) :=
  let xy := monomialMul x y
  let yx := monomialMul y x
  if xy.2 == yx.2 then
    let c := xy.1 - yx.1
    if c == 0 then [] else [(c, xy.2)]
  else [(xy.1, xy.2), (-yx.1, yx.2)]

def evalTerms (ts : List (Int × Fin 8)) : OctVec :=
  ts.foldl (fun acc (s, idx) => vecAddAt acc idx.val s) (List.replicate 8 0)

def monoJacobi (x y z : Int × Fin 8) : OctVec :=
  let t1 := (monoCommTerms x y).flatMap fun ab => monoCommTerms ab z
  let t2 := (monoCommTerms y z).flatMap fun bc => monoCommTerms bc x
  let t3 := (monoCommTerms z x).flatMap fun ca => monoCommTerms ca y
  evalTerms (t1 ++ t2 ++ t3)

def checkMalcevFast (p q r : FanoPt) : Bool :=
  let x := (1, imagIdx p)
  let y := (1, imagIdx q)
  let z := (1, imagIdx r)
  let lhs := (monoCommTerms x z).foldl (fun acc xz =>
    octAdd acc (octScale xz.1 (monoJacobi x y (1, xz.2)))) (List.replicate 8 0)
  let jxyz := monoJacobi x y z
  let rhs := octSub (octMul jxyz (octImag p)) (octMul (octImag p) jxyz)
  lhs == rhs

/-- Theorem 3d.1a (Linearized Alternativity `[x,y,z] = -[y,x,z] = -[x,z,y]`,
    `168 = |GL(3,2)|` Non-Associative Triples, and Full Malcev Identity on `343` Triples). -/
theorem fano_octonion_malcev_laws :
    (allPts.all fun p => allPts.all fun q =>
      octMul (octImag p) (octImag q) ==
        octMonomialVec (monomialMul (1, imagIdx p) (1, imagIdx q))) = true ∧
    (allPts.all fun p => allPts.all fun q => allPts.all fun r =>
      (monoAssocVec p q r == octScale (-1) (monoAssocVec q p r)) &&
      (monoAssocVec p q r == octScale (-1) (monoAssocVec p r q))) = true ∧
    nonAssocFanoCount = 168 ∧
    (allPts.all fun p => allPts.all fun q => allPts.all fun r => checkMalcevFast p q r) = true := by
  decide

end Kritov03d1a

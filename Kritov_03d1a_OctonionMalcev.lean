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

def monoCoeffAt (m : Int × Fin 8) (k : Fin 8) : Int :=
  if m.2 == k then m.1 else 0

def assocCoeffAt (p q r : FanoPt) (k : Fin 8) : Int :=
  let ip := (1, imagIdx p)
  let iq := (1, imagIdx q)
  let ir := (1, imagIdx r)
  monoCoeffAt (monomialMul (monomialMul ip iq) ir) k -
  monoCoeffAt (monomialMul ip (monomialMul iq ir)) k

/-- Theorem 3d.1a_1 (Linearized Alternativity `[x,y,z] = -[y,x,z] = -[x,z,y]`
    and `168 = |GL(3,2)|` Non-Associative Triples out of `343`). -/
theorem octonion_alternativity_and_168 :
    nonAssocFanoCount = 168 ∧
    (allPts.all fun p => allPts.all fun q => allPts.all fun r =>
      (List.finRange 8).all fun k =>
        assocCoeffAt p q r k == -(assocCoeffAt q p r k) &&
        assocCoeffAt p q r k == -(assocCoeffAt p r q k)) = true := by
  decide

def commCoeffAt (x y : Int × Fin 8) (k : Fin 8) : Int :=
  monoCoeffAt (monomialMul x y) k - monoCoeffAt (monomialMul y x) k

def jacobiCoeffAt (x y z : Int × Fin 8) (k : Fin 8) : Int :=
  let xy := monomialMul x y
  let yx := monomialMul y x
  let yz := monomialMul y z
  let zy := monomialMul z y
  let zx := monomialMul z x
  let xz := monomialMul x z
  (commCoeffAt xy z k - commCoeffAt yx z k) +
  (commCoeffAt yz x k - commCoeffAt zy x k) +
  (commCoeffAt zx y k - commCoeffAt xz y k)

def checkMalcevPointwise (p q r : FanoPt) : Bool :=
  let x := (1, imagIdx p)
  let y := (1, imagIdx q)
  let z := (1, imagIdx r)
  let xz := monomialMul x z
  let zx := monomialMul z x
  (List.finRange 8).all fun k =>
    let lhs := jacobiCoeffAt x y xz k - jacobiCoeffAt x y zx k
    let rhs := (List.finRange 8).foldl (fun acc m =>
      let jm := jacobiCoeffAt x y z m
      if jm == 0 then acc
      else acc + jm * commCoeffAt (1, m) x k) 0
    lhs == rhs

/-- Theorem 3d.1a_2 (Full Malcev Identity `J(x, y, [x, z]) = [J(x, y, z), x]`
    across all `343 = 7^3` imaginary triples). -/
theorem octonion_malcev_identity_343 :
    (allPts.all fun p => allPts.all fun q => allPts.all fun r =>
      checkMalcevPointwise p q r) = true := by
  decide

end Kritov03d1a


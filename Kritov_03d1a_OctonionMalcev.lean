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

/-- Direct O(1) Fano octonion multiplication `(sign, third_pt)` on `PG(2,2)`
    matching the cyclic Singer triads `(1+k, 2+k, 4+k) mod 7`. -/
def fanoMulO1 (p q : FanoPt) : Int × FanoPt :=
  let d := (q.val + 7 - p.val) % 7
  let shift (k : Nat) : FanoPt := ⟨(p.val + k) % 7, Nat.mod_lt _ (by decide)⟩
  match d with
  | 1 => (1, shift 3)
  | 2 => (1, shift 6)
  | 3 => (-1, shift 1)
  | 4 => (1, shift 5)
  | 5 => (-1, shift 4)
  | 6 => (-1, shift 2)
  | _ => (0, p)

def octSign (p q : FanoPt) : Int := (fanoMulO1 p q).1
def fanoThirdPt (p q : FanoPt) : FanoPt := (fanoMulO1 p q).2

def basisMul (i j : Fin 8) : Int × Fin 8 :=
  if i.val == 0 then (1, j)
  else if j.val == 0 then (1, i)
  else if i == j then (-1, ⟨0, by decide⟩)
  else
    let p : FanoPt := ⟨i.val - 1, by omega⟩
    let q : FanoPt := ⟨j.val - 1, by omega⟩
    let (s, r) := fanoMulO1 p q
    (s, ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩)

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

/-- Theorem 3d.1a_0: O(1) cyclic Fano table matches incidence geometry of `PG(2,2)`. -/
theorem fano_o1_table_matches_incidence :
    (allPts.all fun p => allPts.all fun q =>
      if p == q then true
      else
        let (s, r) := fanoMulO1 p q
        allLines.any fun l =>
          incident p l && incident q l && incident r l &&
          let (a, b, c) := singerTriad l
          let cyc := (p == a && q == b && r == c) ||
                     (p == b && q == c && r == a) ||
                     (p == c && q == a && r == b)
          if cyc then s == 1 else s == -1) = true := by
  decide

section
set_option maxRecDepth 8192

/-- Theorem 3d.1a_1 (Linearized Alternativity `[x,y,z] = -[y,x,z] = -[x,z,y]`
    and `168 = |GL(3,2)|` Non-Associative Triples out of `343`). -/
theorem octonion_alternativity_and_168 :
    nonAssocFanoCount = 168 ∧
    (allPts.all fun p => allPts.all fun q => allPts.all fun r =>
      (List.finRange 8).all fun k =>
        assocCoeffAt p q r k == -(assocCoeffAt q p r k) &&
        assocCoeffAt p q r k == -(assocCoeffAt p r q k)) = true := by
  decide
end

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

section
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

/-- Theorem 3d.1a_2 (Full Malcev Identity `J(x, y, [x, z]) = [J(x, y, z), x]`
    across all `343 = 7^3` imaginary triples). -/
theorem octonion_malcev_identity_343 :
    (allPts.all fun p => allPts.all fun q => allPts.all fun r =>
      checkMalcevPointwise p q r) = true := by
  decide
end

end Kritov03d1a

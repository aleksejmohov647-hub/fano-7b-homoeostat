set_option maxHeartbeats 8000000
set_option maxRecDepth 2000000

namespace ChronogenesisCoreV27_Block2

abbrev saturationDim : Nat := 3
abbrev stateSpaceCard : Nat := 2 ^ saturationDim
abbrev activeLogicValency : Nat := stateSpaceCard - 1
abbrev hurwitzSystemCount : Nat := saturationDim + 1

abbrev FanoPoint := Fin activeLogicValency
abbrev FanoLine := FanoPoint × FanoPoint × FanoPoint
abbrev OctBasis := Fin stateSpaceCard

def fanoLines : List FanoLine :=
  [ (0, 1, 3), (1, 2, 4), (2, 3, 5), (3, 4, 6), (4, 5, 0), (5, 6, 1), (6, 0, 2) ]

def pointOnLine (p : FanoPoint) (l : FanoLine) : Bool :=
  p == l.1 || p == l.2.1 || p == l.2.2

def pointToOct (p : FanoPoint) : OctBasis :=
  have := p.isLt; ⟨p.val + 1, by omega⟩

def octMulFromLines (a b : FanoPoint) : Int × OctBasis :=
  match fanoLines.find? (fun l => pointOnLine a l && pointOnLine b l) with
  | some (x, y, z) =>
    if a == x && b == y then (1, pointToOct z)
    else if a == y && b == z then (1, pointToOct x)
    else if a == z && b == x then (1, pointToOct y)
    else if a == y && b == x then (-1, pointToOct z)
    else if a == z && b == y then (-1, pointToOct x)
    else (-1, pointToOct y)
  | none => (0, 0)

def octMulBasis (i j : OctBasis) : Int × OctBasis :=
  have := i.isLt; have := j.isLt
  if h0 : i.val = 0 then (1, j)
  else if h1 : j.val = 0 then (1, i)
  else if i == j then (-1, 0)
  else octMulFromLines ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩

def octMulSigned (x y : Int × OctBasis) : Int × OctBasis :=
  let (s, k) := octMulBasis x.2 y.2; (x.1 * y.1 * s, k)

def octAssociator (i j k : OctBasis) : Int × OctBasis :=
  let lhs := octMulSigned (octMulBasis i j) (1, k)
  let rhs := octMulSigned (1, i) (octMulBasis j k)
  (lhs.1 - rhs.1, lhs.2)

theorem octonion_fano_consistency :
    ∀ l ∈ fanoLines, let e1 := pointToOct l.1; let e2 := pointToOct l.2.1; let e3 := pointToOct l.2.2
      octMulBasis e1 e2 = (1, e3) ∧ octMulBasis e2 e3 = (1, e1) ∧ octMulBasis e3 e1 = (1, e2) ∧
      octMulBasis e2 e1 = (-1, e3) ∧ octMulBasis e3 e2 = (-1, e1) ∧ octMulBasis e1 e3 = (-1, e2) := by
  decide

theorem octonion_alternativity_and_moufang :
    (∀ i j : OctBasis, octMulSigned (octMulBasis i i) (1, j) = octMulSigned (1, i) (octMulBasis i j)) ∧
    (∀ i j : OctBasis, octMulSigned (octMulBasis j i) (1, i) = octMulSigned (1, j) (octMulBasis i i)) ∧
    (∀ i j : OctBasis, octMulSigned (octMulBasis i j) (1, i) = octMulSigned (1, i) (octMulBasis j i)) ∧
    (∀ i j k : OctBasis, octMulSigned (octMulSigned (1, i) (octMulBasis j i)) (1, k) =
      octMulSigned (1, i) (octMulSigned (1, j) (octMulBasis i k))) := by
  native_decide

theorem octonion_anticommutative_cross_products :
    let hurwitzDims := (List.range hurwitzSystemCount).map (fun k => 2 ^ k)
    let e2 : OctBasis := 2; let e3 : OctBasis := 3; let e6 : OctBasis := 6; let e7 : OctBasis := 7
    let p1a := octMulBasis e3 e6; let p1b := octMulBasis e7 e2
    let p2a := octMulSigned (-1, e7) (1, e3); let p2b := octMulSigned (-1, e2) (1, e6)
    (hurwitzDims =) ∧ (hurwitzDims.length = 4) ∧
    (∀ i j : OctBasis, (octMulBasis i j).1 ≠ 0) ∧
    (p1a.2 = p1b.2 ∧ p1a.1 + p1b.1 = 0) ∧ (p2a.2 = p2b.2 ∧ p2a.1 + p2b.1 = 0) := by
  decide

def allNonAssocTriples : List (OctBasis × OctBasis × OctBasis) :=
  let im : List OctBasis := [1, 2, 3, 4, 5, 6, 7]
  im.flatMap fun i => im.flatMap fun j => im.filterMap fun k =>
    if (octAssociator i j k).1 != 0 then some (i, j, k) else none

theorem tamari_associator_orientation :
    (allNonAssocTriples.length = 168) ∧
    (∀ t ∈ allNonAssocTriples, let (i, j, k) := t; let asc := octAssociator i j k
      (asc.1 = 2 ∨ asc.1 = -2) ∧ (octAssociator k j i).1 = - asc.1 ∧ (octAssociator k j i).2 = asc.2 ∧
      (octAssociator j i k).1 = - asc.1 ∧ (octAssociator j i k).2 = asc.2) := by
  native_decide

end ChronogenesisCoreV27_Block2

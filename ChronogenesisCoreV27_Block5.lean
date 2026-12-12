set_option maxHeartbeats 8000000
set_option maxRecDepth 2000000

namespace ChronogenesisCoreV27_Block5

abbrev OctBasis := Fin 8
abbrev SedBasis := Fin 16

def fanoLines : List (Fin 7 × Fin 7 × Fin 7) :=
  [ (0, 1, 3), (1, 2, 4), (2, 3, 5), (3, 4, 6), (4, 5, 0), (5, 6, 1), (6, 0, 2) ]

def pointOnLine (p : Fin 7) (l : Fin 7 × Fin 7 × Fin 7) : Bool :=
  p == l.1 || p == l.2.1 || p == l.2.2

def octFromLines (a b : Fin 7) : Int × OctBasis :=
  match fanoLines.find? (fun l => pointOnLine a l && pointOnLine b l) with
  | some (x, y, z) =>
    if a == x && b == y then (1, ⟨z.val + 1, by omega⟩)
    else if a == y && b == z then (1, ⟨x.val + 1, by omega⟩)
    else if a == z && b == x then (1, ⟨y.val + 1, by omega⟩)
    else if a == y && b == x then (-1, ⟨z.val + 1, by omega⟩)
    else if a == z && b == y then (-1, ⟨x.val + 1, by omega⟩)
    else (-1, ⟨y.val + 1, by omega⟩)
  | none => (0, 0)

def octMul (i j : OctBasis) : Int × OctBasis :=
  if i.val = 0 then (1, j)
  else if j.val = 0 then (1, i)
  else if i == j then (-1, 0)
  else octFromLines ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩

def octConjSign (i : OctBasis) : Int := if i.val = 0 then 1 else -1

def sedMulBasis (p q : SedBasis) : Int × SedBasis :=
  if hp : p.val < 8 then
    if hq : q.val < 8 then
      let (s, idx) := octMul ⟨p.val, hp⟩ ⟨q.val, hq⟩
      (s, ⟨idx.val, by omega⟩)
    else
      let (s, idx) := octMul ⟨q.val - 8, by omega⟩ ⟨p.val, hp⟩
      (s, ⟨idx.val + 8, by omega⟩)
  else
    if hq : q.val < 8 then
      let q0 : OctBasis := ⟨q.val, hq⟩
      let (s, idx) := octMul ⟨p.val - 8, by omega⟩ q0
      (s * octConjSign q0, ⟨idx.val + 8, by omega⟩)
    else
      let q0 : OctBasis := ⟨q.val - 8, by omega⟩
      let (s, idx) := octMul q0 ⟨p.val - 8, by omega⟩
      (-s * octConjSign q0, ⟨idx.val, by omega⟩)

theorem sedenion_zero_divisor_proof :
    let m3_6   := sedMulBasis 3 6
    let m3_15  := sedMulBasis 3 15
    let m10_6  := sedMulBasis 10 6
    let m10_15 := sedMulBasis 10 15
    (m3_6.2 = m10_15.2 ∧ m3_6.1 - m10_15.1 = 0) ∧
    (m10_6.2 = m3_15.2 ∧ m10_6.1 - m3_15.1 = 0) := by
  decide

end ChronogenesisCoreV27_Block5

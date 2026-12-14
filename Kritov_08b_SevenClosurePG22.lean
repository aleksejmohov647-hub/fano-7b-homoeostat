/-!
================================================================================
  Kritov_08b_SevenClosurePG22.lean (Block 2 of 4 — Projective Closure 4 + 3 = 7)
  Proves that the 4 generator points `p_0, p_1, p_2, p_3` close under line
  intersections to all `7 = 6 + 1` points and all `7` lines of `PG(2,2)`:
  1. Opposite-side intersections of the complete quadrangle `{p_0, p_1, p_2, p_3}`
     produce 3 pairwise distinct diagonal points `d_1, d_2, d_3` disjoint from
     `{p_0, p_1, p_2, p_3}`.
  2. The 3 diagonal points are collinear on the unique 7th line `diagLine` of
     `PG(2,2)` (the Fano diagonal line).
  3. Exact Closure: `fourGenPts ++ diagPts` covers all `7 = 4 + 3` points, and
     `quadrangleSides ++ [diagLine]` covers all `7 = 6 + 1` lines of `PG(2,2)`.

  Pure Lean 4 (Init only, zero Mathlib, zero sorry, zero custom axioms)
================================================================================
-/

namespace Kritov08b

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

def genPt (j : Fin 4) : FanoPt :=
  maskToFanoPt (1 <<< j.val)

def fourGenPts : List FanoPt :=
  (List.finRange 4).map genPt

/-- Unique line joining two distinct points `p ≠ q` in `PG(2,2)`. -/
def joinLine (p q : FanoPt) : FanoLine :=
  (allLines.filter fun l => incident p l && incident q l).headD ⟨0, by decide⟩

/-- Unique intersection point of two distinct lines `l_1 ≠ l_2` in `PG(2,2)`. -/
def meetPt (l1 l2 : FanoLine) : FanoPt :=
  (allPts.filter fun p => incident p l1 && incident p l2).headD ⟨0, by decide⟩

def p0 : FanoPt := genPt ⟨0, by decide⟩
def p1 : FanoPt := genPt ⟨1, by decide⟩
def p2 : FanoPt := genPt ⟨2, by decide⟩
def p3 : FanoPt := genPt ⟨3, by decide⟩

/-- The 3 diagonal points formed by intersecting opposite sides of `{p0, p1, p2, p3}`:
    - `d1 = (p0 ∨ p1) ∧ (p2 ∨ p3)`
    - `d2 = (p0 ∨ p2) ∧ (p1 ∨ p3)`
    - `d3 = (p0 ∨ p3) ∧ (p1 ∨ p2)` -/
def d1 : FanoPt := meetPt (joinLine p0 p1) (joinLine p2 p3)
def d2 : FanoPt := meetPt (joinLine p0 p2) (joinLine p1 p3)
def d3 : FanoPt := meetPt (joinLine p0 p3) (joinLine p1 p2)

def diagPts : List FanoPt := [d1, d2, d3]

def quadrangleSides : List FanoLine :=
  let pairs := (List.finRange 4).flatMap fun i =>
    (List.finRange 4).filterMap fun j =>
      if i.val < j.val then some (genPt i, genPt j) else none
  pairs.map fun (p, q) => joinLine p q

/-- The unique 7th line connecting the 3 diagonal points `{d1, d2, d3}` in `PG(2,2)`. -/
def diagLine : FanoLine := joinLine d1 d2

/-- Theorem 8b.1 (Projective Closure `4 + 3 = 7 = 6 + 1` of `PG(2,2)`):
    1. The 3 diagonal intersections `d1, d2, d3` are pairwise distinct and disjoint
       from the 4 generator points `fourGenPts`.
    2. All 3 diagonal points lie on the unique 7th line `diagLine` (`d3 ∈ diagLine`),
       which is disjoint from the 6 side lines `quadrangleSides`.
    3. Together, `fourGenPts ++ diagPts` covers all `7` points of `PG(2,2)`, and
       `quadrangleSides ++ [diagLine]` covers all `7` lines of `PG(2,2)`. -/
theorem four_generators_close_to_seven_pg22 :
    diagPts.length = 3 ∧
    diagPts.Nodup ∧
    (diagPts.all fun d => !(fourGenPts.contains d)) = true ∧
    incident d1 diagLine = true ∧
    incident d2 diagLine = true ∧
    incident d3 diagLine = true ∧
    !(quadrangleSides.contains diagLine) = true ∧
    (fourGenPts ++ diagPts).length = 7 ∧
    (fourGenPts ++ diagPts).Nodup ∧
    (allPts.all fun p => (fourGenPts ++ diagPts).contains p) = true ∧
    (quadrangleSides ++ [diagLine]).length = 7 ∧
    (quadrangleSides ++ [diagLine]).Nodup ∧
    (allLines.all fun l => (quadrangleSides ++ [diagLine]).contains l) = true := by
  decide

end Kritov08b

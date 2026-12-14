/-!
================================================================================
  Kritov_08a_FourQuadranglePG22.lean (Block 1 of 4 — Complete Quadrangle of 4 Generators)
  Proves that the Fano projections `p_0, p_1, p_2, p_3` of the 4 Clifford
  generators `e_0, e_1, e_2, e_3 ∈ Cl(4,0)` form a non-degenerate complete
  quadrangle in `PG(2,2)`:
  1. Pairwise distinctness (`4` distinct points).
  2. General position: no 3 of the 4 generator points are collinear (`6` distinct
     secant lines connecting the `C(4, 2) = 6` generator pairs).

  Pure Lean 4 (Init only, zero Mathlib, zero sorry, zero custom axioms)
================================================================================
-/

namespace Kritov08a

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

/-- All `C(4, 2) = 6` side lines of the complete quadrangle `{p_0, p_1, p_2, p_3}`. -/
def quadrangleSides : List FanoLine :=
  let pairs := (List.finRange 4).flatMap fun i =>
    (List.finRange 4).filterMap fun j =>
      if i.val < j.val then some (genPt i, genPt j) else none
  pairs.map fun (p, q) => joinLine p q

/-- Theorem 8a.1 (Complete Quadrangle Theorem for the 4 Generators):
    1. `fourGenPts` consists of 4 pairwise distinct points in `PG(2,2)`.
    2. No line of `PG(2,2)` contains 3 or more of these 4 points (general position).
    3. The `C(4, 2) = 6` pairs of generators determine 6 distinct lines of `PG(2,2)`. -/
theorem four_generators_form_complete_quadrangle :
    fourGenPts.length = 4 ∧
    fourGenPts.Nodup ∧
    (allLines.all fun l =>
      (fourGenPts.filter fun p => incident p l).length ≤ 2) = true ∧
    quadrangleSides.length = 6 ∧
    quadrangleSides.Nodup := by
  decide

end Kritov08a

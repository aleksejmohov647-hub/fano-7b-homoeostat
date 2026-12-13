/-!
================================================================================
  Kritov_03a_FanoFlags.lean (Block 3a of 6 — Verified & Fast-Kernel)
  1. Complete Projective Plane PG(2,2) Axioms:
     - 7 points, 7 lines, 21 incidence flags
     - Unique line through any two distinct points (`p1 ≠ p2`)
     - Unique intersection point of any two distinct lines (`l1 ≠ l2`)
  2. Canonical Flag Partition `21 = 3 + 6 + 12` relative to axis line `L_0`:
     - 3 flags on `L_0` (stationary axis core)
     - 6 flags incident to `L_0` (boundary layer)
     - 12 flags `H_12` disjoint from `L_0`
  3. 4-Orbit Generator Decomposition of `H_12` (`12 = 4 × 3`):
     Partitions the 12 flags of `H_12` into 4 pairwise-disjoint 3-flag orbits
     indexed by the 4 compressed Clifford generators `g ∈ Fin 4` (`4 * 12 = 48`).

  Pure Lean 4 (Init only, zero Mathlib, zero sorry, zero custom axioms)
================================================================================
-/

namespace Kritov03a

abbrev FanoPt := Fin 7
abbrev FanoLine := Fin 7

/-- Oriented cyclic triads `(p1, p2, p3)` of the 7 lines of PG(2,2). -/
def fanoTriad : FanoLine → FanoPt × FanoPt × FanoPt
  | ⟨0, _⟩ => (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩)
  | ⟨1, _⟩ => (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩)
  | ⟨2, _⟩ => (⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩)
  | ⟨3, _⟩ => (⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩)
  | ⟨4, _⟩ => (⟨4, by decide⟩, ⟨5, by decide⟩, ⟨0, by decide⟩)
  | ⟨5, _⟩ => (⟨5, by decide⟩, ⟨6, by decide⟩, ⟨1, by decide⟩)
  | ⟨6, _⟩ => (⟨6, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩)

def incident (p : FanoPt) (l : FanoLine) : Bool :=
  let (a, b, c) := fanoTriad l
  p == a || p == b || p == c

def allPts : List FanoPt := List.finRange 7
def allLines : List FanoLine := List.finRange 7

def allFlags : List (FanoPt × FanoLine) :=
  (allPts.flatMap fun p => allLines.map fun l => (p, l)).filter fun (p, l) => incident p l

/-- Theorem 3a.1 (Complete Projective Plane Axioms for PG(2,2)):
    1. Total flags = 21; 3 points per line; 3 lines per point.
    2. Unique line through any two distinct points (`p1 ≠ p2`).
    3. Unique point on any two distinct lines (`l1 ≠ l2`). -/
theorem pg22_complete_axioms :
    allFlags.length = 21 ∧
    (allLines.all fun l => (allPts.filter fun p => incident p l).length == 3) = true ∧
    (allPts.all fun p => (allLines.filter fun l => incident p l).length == 3) = true ∧
    (allPts.all fun p1 => allPts.all fun p2 =>
      (p1 == p2) || ((allLines.filter fun l => incident p1 l && incident p2 l).length == 1)) = true ∧
    (allLines.all fun l1 => allLines.all fun l2 =>
      (l1 == l2) || ((allPts.filter fun p => incident p l1 && incident p l2).length == 1)) = true := by
  decide

-- ============================================================================
-- CANONICAL FLAG DECOMPOSITION 21 = 3 + 6 + 12 (ISOLATING H_12)
-- ============================================================================

def axisLine : FanoLine := ⟨0, by decide⟩

def flagsOnAxis : List (FanoPt × FanoLine) :=
  allFlags.filter fun (_, l) => l == axisLine

def flagsIncidentAxis : List (FanoPt × FanoLine) :=
  allFlags.filter fun (p, l) => !(l == axisLine) && incident p axisLine

def flagsH12 : List (FanoPt × FanoLine) :=
  allFlags.filter fun (p, l) => !(l == axisLine) && !(incident p axisLine)

/-- Theorem 3a.2 (Canonical Flag Partition `21 = 3 + 6 + 12` & Disjointness):
    The 21 flags partition cleanly into 3 axial, 6 boundary, and 12 `H_12` flags. -/
theorem fano_flag_decomposition_3_6_12 :
    flagsOnAxis.length = 3 ∧
    flagsIncidentAxis.length = 6 ∧
    flagsH12.length = 12 ∧
    flagsOnAxis.length + flagsIncidentAxis.length + flagsH12.length = allFlags.length ∧
    (flagsOnAxis.all fun f => !(flagsIncidentAxis.contains f) && !(flagsH12.contains f)) = true ∧
    (flagsIncidentAxis.all fun f => !(flagsH12.contains f)) = true := by
  decide

-- ============================================================================
-- 4-ORBIT GENERATOR DECOMPOSITION OF H_12 (12 = 4 × 3 -> 48 TRANSITIONS)
-- ============================================================================

def h12Orbit (g : Fin 4) : List (FanoPt × FanoLine) :=
  (flagsH12.drop (3 * g.val)).take 3

def idxH12 (k : Fin 12) : FanoPt × FanoLine :=
  flagsH12.getD k.val (⟨0, by decide⟩, ⟨0, by decide⟩)

/-- Theorem 3a.3 (4-Orbit Decomposition of `H_12` & 48-Transition Bijection):
    1. `idxH12` is a strict bijection between `Fin 12` and `flagsH12`.
    2. Each of the 4 generator orbits `h12Orbit g` has size 3, pairwise disjoint,
       and their concatenation equals `flagsH12` (`3 + 3 + 3 + 3 = 12`).
    3. Across 4 generators `e_0..e_3`, `4 * 12 = 48` active transitions pair with
       `4 * 2 = 8` kernel drops to cover `4 * 14 = 56` compressed actions. -/
theorem h12_four_orbits_and_bijection :
    ((List.finRange 12).all fun i => (List.finRange 12).all fun j =>
      (i == j) || !(idxH12 i == idxH12 j)) = true ∧
    ((List.finRange 12).all fun k => flagsH12.contains (idxH12 k)) = true ∧
    ((List.finRange 4).all fun g => (h12Orbit g).length == 3) = true ∧
    ((List.finRange 4).flatMap h12Orbit == flagsH12) = true ∧
    ((List.finRange 4).flatMap fun g =>
      (List.finRange 12).map fun k => (g, idxH12 k)).length = 48 ∧
    48 + 4 * 2 = 4 * 14 := by
  decide

end Kritov03a

/-!
  Kritov_03d3b5_SpanningTreeGeneralN.lean (v3)
  Rigorous Spanning Tree & Zero-Flux Exactness for Arbitrary N
  Pure Lean 4 (Init only, zero Mathlib, zero sorry, zero custom axioms)
-/

namespace Kritov03d3b5

/-- A discrete 1-form (edge connection) on N vertices. -/
abbrev EdgeForm (N : Nat) := Fin N → Fin N → Int

/-- Coboundary operator `d0`: maps a 0-form (vertex potential `φ`) to an exact 1-form `d0 φ u v = φ v - φ u`. -/
def d0 {N : Nat} (φ : Fin N → Int) : EdgeForm N :=
  fun u v => φ v - φ u

/-- Curvature / triangle flux `d1 ω` on a 3-cycle `(u, v, w)`. -/
def flux3 {N : Nat} (ω : EdgeForm N) (u v w : Fin N) : Int :=
  ω u v + ω v w + ω w u

/-- Path integral along a list of vertices starting at `u`. -/
def pathSum {N : Nat} (ω : EdgeForm N) : Fin N → List (Fin N) → Int
  | _, [] => 0
  | u, v :: vs => ω u v + pathSum ω v vs

/-- Last vertex of a walk starting at `u`. -/
def pathEnd {N : Nat} : Fin N → List (Fin N) → Fin N
  | u, [] => u
  | _, v :: vs => pathEnd v vs

/-- Theorem 1 (Exactness implies Zero Triangle Flux for arbitrary N):
    `d1 (d0 φ) = 0` on every 3-simplex `(u, v, w)`. -/
theorem exact_implies_zero_flux3 {N : Nat} (φ : Fin N → Int) (u v w : Fin N) :
    flux3 (d0 φ) u v w = 0 := by
  unfold flux3 d0
  omega

/-- Theorem 2 (Fundamental Theorem of Discrete Calculus on Walks for arbitrary N):
    The path sum of an exact 1-form `d0 φ` depends only on the endpoints `pathEnd u vs` and `u`. -/
theorem pathSum_d0 {N : Nat} (φ : Fin N → Int) (u : Fin N) (vs : List (Fin N)) :
    pathSum (d0 φ) u vs = φ (pathEnd u vs) - φ u := by
  induction vs generalizing u with
  | nil =>
    simp only [pathSum, pathEnd, Int.sub_self]
  | cons v vs ih =>
    simp only [pathSum, pathEnd, d0]
    rw [ih v]
    omega

/-- Corollary (Zero Holonomy on Any Closed Loop for arbitrary N):
    If a walk returns to its starting vertex (`pathEnd u vs = u`), its circulation vanishes. -/
theorem closed_loop_zero_holonomy {N : Nat} (φ : Fin N → Int) (u : Fin N) (vs : List (Fin N))
    (hclosed : pathEnd u vs = u) :
    pathSum (d0 φ) u vs = 0 := by
  rw [pathSum_d0, hclosed, Int.sub_self]

/-- Lemma (Path Independence under Zero Triangle Curvature):
    If `ω` is triangle-flat (`flux3 ω = 0`) and skew-symmetric (`ω a b + ω b a = 0`),
    then the path integral along ANY walk `vs` from `u` to `pathEnd u vs`
    equals the direct chord value `ω u (pathEnd u vs)`. -/
theorem flat_pathSum_eq_chord {N : Nat} (ω : EdgeForm N)
    (hflat : ∀ a b c : Fin N, flux3 ω a b c = 0)
    (hskew : ∀ a b : Fin N, ω a b + ω b a = 0)
    (u : Fin N) (vs : List (Fin N)) :
    pathSum ω u vs = ω u (pathEnd u vs) := by
  induction vs generalizing u with
  | nil =>
    simp only [pathSum, pathEnd]
    have hdiag := hskew u u
    omega
  | cons v vs ih =>
    simp only [pathSum, pathEnd]
    rw [ih v]
    have hf := hflat u v (pathEnd v vs)
    have hs := hskew (pathEnd v vs) u
    unfold flux3 at hf
    omega

/-- Spanning Tree Potential Reconstruction:
    Given a rooted spanning tree where `walkTo u` is the unique tree path from `root` to `u`,
    define the canonical vertex potential `treePotential ω root walkTo u`. -/
def treePotential {N : Nat} (ω : EdgeForm N) (root : Fin N)
    (walkTo : Fin N → List (Fin N)) (u : Fin N) : Int :=
  pathSum ω root (walkTo u)

/-- Theorem 3 (Non-tautological Spanning Tree Gauge Equivalence for arbitrary N):
    If `ω` is triangle-flat (`flux3 ω = 0`) and skew-symmetric (`ω a b + ω b a = 0`),
    and `walkTo x` is ANY spanning-tree path from `root` to `x` (`pathEnd root (walkTo x) = x`),
    then `ω` is globally exact: `ω u v = d0 (treePotential ω root walkTo) u v` for all `u, v : Fin N`. -/
theorem spanning_tree_exactness {N : Nat} (ω : EdgeForm N) (root : Fin N)
    (walkTo : Fin N → List (Fin N))
    (hflat : ∀ a b c : Fin N, flux3 ω a b c = 0)
    (hskew : ∀ a b : Fin N, ω a b + ω b a = 0)
    (hwalk_end : ∀ x : Fin N, pathEnd root (walkTo x) = x)
    (u v : Fin N) :
    ω u v = d0 (treePotential ω root walkTo) u v := by
  unfold d0 treePotential
  rw [flat_pathSum_eq_chord ω hflat hskew root (walkTo v), hwalk_end v]
  rw [flat_pathSum_eq_chord ω hflat hskew root (walkTo u), hwalk_end u]
  have hf := hflat root u v
  have hs := hskew v root
  unfold flux3 at hf
  omega

end Kritov03d3b5

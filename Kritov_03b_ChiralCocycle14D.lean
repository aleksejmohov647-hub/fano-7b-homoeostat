/-!
================================================================================
  Kritov_03b_ChiralCocycle14D.lean (Block 3b of 6 — Verified 48-Sign & Collinearity)
  Implements and verifies the non-tautological sign & collinearity laws:
  1. Intrinsic Fano octonion sign `octSign(p, q)` from oriented Singer triads
     `L_k = {1 + k, 2 + k, 4 + k} mod 7`.
  2. Non-tautological sign rule `η(j, m)` using line indices `k_j = (3, 2, 3, 0)`
     and upper-mask inversion (`m ≥ 8 ∧ j ∈ {0, 2}`), with zero lookup into
     Clifford multiplication tables.
  3. Exact 24 / 24 sign balance of `η(j, m)` across all 48 active transitions.
  4. Direct verification of all 48 pairs `(s_R, s_L)` against exact bitmask
     Clifford multiplication signs in `Cl(4,0)` (`s_R = octSign(p_j, p(m)) * η(j, m)`,
     `s_L = (-1)^{|I \ {j}|} * s_R`), eliminating all 32 discrepancies of `d8dd0e9`.
  5. Fano Collinearity Theorem: For every active transition `(j, m)`, the three
     points `p_j`, `p(m)`, and `p(m ^^^ 2^j)` are pairwise distinct and lie on a
     unique line of `PG(2,2)`.

  Pure Lean 4 (Init only, zero Mathlib, zero sorry, zero custom axioms)
================================================================================
-/

namespace Kritov03b

abbrev FanoPt := Fin 7
abbrev FanoLine := Fin 7

/-- Singer difference set `L_k = {1 + k, 2 + k, 4 + k} mod 7`. -/
def singerTriad (k : FanoLine) : FanoPt × FanoPt × FanoPt :=
  let s (d : Nat) : FanoPt := ⟨(d + k.val) % 7, Nat.mod_lt _ (by decide)⟩
  (s 1, s 2, s 4)

def incident (p : FanoPt) (l : FanoLine) : Bool :=
  let (a, b, c) := singerTriad l
  p == a || p == b || p == c

def allLines : List FanoLine := List.finRange 7

/-- Orientation sign within a single cyclic Singer triad `(a, b, c)`. -/
def triadSign (t : FanoPt × FanoPt × FanoPt) (p q : FanoPt) : Int :=
  let (a, b, c) := t
  if (p == a && q == b) || (p == b && q == c) || (p == c && q == a) then 1
  else if (p == b && q == a) || (p == c && q == b) || (p == a && q == c) then -1
  else 0

/-- Intrinsic Fano / octonion orientation sign `octSign(p, q) ∈ {-1, 0, 1}`. -/
def octSign (p q : FanoPt) : Int :=
  allLines.foldl (fun acc l => acc + triadSign (singerTriad l) p q) 0

/-- Mask-to-Fano point map `p(m)` for `t = min(m, 15 - m)`. -/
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

def genFanoPt (j : Fin 4) : FanoPt :=
  maskToFanoPt (1 <<< j.val)

-- ============================================================================
-- NON-TAUTOLOGICAL SIGN RULE η(j, m) WITHOUT CLIFFORD LOOKUP
-- ============================================================================

/-- Reference line indices `k_j = (3, 2, 3, 0)` for `j = 0, 1, 2, 3`. -/
def refLineIdx : Fin 4 → FanoLine
  | ⟨0, _⟩ => ⟨3, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨3, by decide⟩
  | ⟨3, _⟩ => ⟨0, by decide⟩

/-- Non-tautological cocycle `η(j, m)`:
    `+1` if `p(m) ∈ L(k_j)` else `-1`, flipped when `m ≥ 8` and `j ∈ {0, 2}`. -/
def etaRule (j : Fin 4) (m : Nat) : Int :=
  let base : Int := if incident (maskToFanoPt m) (refLineIdx j) then 1 else -1
  let upperFlip : Bool := !(m < 8) && (j.val == 0 || j.val == 2)
  if upperFlip then -base else base

/-- Reconstructed right multiplication sign `s_R = octSign(p_j, p(m)) * η(j, m)`. -/
def reconstructedSignR (j : Fin 4) (m : Nat) : Int :=
  octSign (genFanoPt j) (maskToFanoPt m) * etaRule j m

/-- Popcount of `m` on bits `0..3` (`|I|`). -/
def popcount4 (m : Nat) : Nat :=
  [0, 1, 2, 3].foldl (fun acc b => acc + ((m >>> b) &&& 1)) 0

/-- Cardinality `|I \ {j}|` for bitmask `m` and generator `j`. -/
def cardIWithoutJ (j : Fin 4) (m : Nat) : Nat :=
  let hasJ := (m >>> j.val) &&& 1
  popcount4 m - hasJ

/-- Reconstructed left multiplication sign `s_L = (-1)^{|I \ {j}|} * s_R`. -/
def reconstructedSignL (j : Fin 4) (m : Nat) : Int :=
  let parity : Int := if cardIWithoutJ j m % 2 == 0 then 1 else -1
  parity * reconstructedSignR j m

-- ============================================================================
-- INDEPENDENT EXACT Cl(4,0) BITMASK MULTIPLICATION (GROUND TRUTH CHECK)
-- ============================================================================

def cl40ExactLeftSign (j : Fin 4) (m : Nat) : Int :=
  let swaps := ([0, 1, 2, 3].filter fun b => b < j.val && (((m >>> b) &&& 1) == 1)).length
  if swaps % 2 == 0 then 1 else -1

def cl40ExactRightSign (j : Fin 4) (m : Nat) : Int :=
  let swaps := ([0, 1, 2, 3].filter fun b => b > j.val && (((m >>> b) &&& 1) == 1)).length
  if swaps % 2 == 0 then 1 else -1

/-- All 48 active transitions `(j, m)` with `p(m) ≠ p_j`. -/
def activeTransitions : List (Fin 4 × Nat) :=
  let masks := (List.range 14).map fun x => x + 1
  ((List.finRange 4).flatMap fun j => masks.map fun m => (j, m)).filter fun (j, m) =>
    !(maskToFanoPt m == genFanoPt j)

/-- Theorem 3b.1 (Exact 48-Transition Sign Reconstruction & 24/24 Balance):
    1. Across all 48 active transitions, `η(j, m)` takes `+1` exactly 24 times
       and `-1` exactly 24 times.
    2. Reconstructed `(s_R, s_L)` from Fano geometry matches exact `Cl(4,0)`
       right and left multiplication signs on **all 48 of 48** transitions. -/
theorem exact_48_sign_reconstruction :
    (activeTransitions.filter fun (j, m) => etaRule j m == 1).length = 24 ∧
    (activeTransitions.filter fun (j, m) => etaRule j m == -1).length = 24 ∧
    (activeTransitions.all fun (j, m) =>
      reconstructedSignR j m == cl40ExactRightSign j m &&
      reconstructedSignL j m == cl40ExactLeftSign j m) = true := by
  decide

/-- Theorem 3b.2 (Collinearity of Generator, Input, and XOR Output on PG(2,2)):
    For every active transition `(j, m)`, the three Fano points `p_j`, `p(m)`,
    and `p(m ^^^ 2^j)` are pairwise distinct and lie on a unique line of `PG(2,2)`. -/
theorem active_transition_fano_collinearity :
    (activeTransitions.all fun (j, m) =>
      let pj := genFanoPt j
      let pin := maskToFanoPt m
      let pout := maskToFanoPt (m ^^^ (1 <<< j.val))
      let distinct := !(pj == pin) && !(pj == pout) && !(pin == pout)
      let lines := allLines.filter fun l => incident pj l && incident pin l && incident pout l
      distinct && (lines.length == 1)) = true := by
  decide

end Kritov03b

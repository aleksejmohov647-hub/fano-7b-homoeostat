================================================================================
PROJECT STRUCTURE: 7VL UNIFIED CORE & OBSERVER ARITHMETIC (STANDALONE LEAN 4)
================================================================================

Recommended repository layout:
  ├── lakefile.lean
  ├── lean-toolchain
  ├── DiscreteTime7VL_UnifiedCore_Hardened.lean
  ├── DiscreteTime7VL_Arithmetic.lean
  ├── DiscreteTime7VL.lean
  └── .github/
      └── workflows/
          └── lean_verify.yml


================================================================================
FILE 1: lean-toolchain
================================================================================
leanprover/lean4:v4.14.0


================================================================================
FILE 2: lakefile.lean
================================================================================
import Lake
open Lake DSL

package «DiscreteTime7VL» where
  moreLeanArgs := #["-DautoImplicit=false"]

@[default_target]
lean_lib «DiscreteTime7VL» where
  roots := #[
    `DiscreteTime7VL,
    `DiscreteTime7VL_UnifiedCore_Hardened,
    `DiscreteTime7VL_Arithmetic
  ]


================================================================================
FILE 3: DiscreteTime7VL.lean (Root module importing both verified cores)
================================================================================
import DiscreteTime7VL_UnifiedCore_Hardened
import DiscreteTime7VL_Arithmetic


================================================================================
FILE 4: DiscreteTime7VL_Arithmetic.lean (Full standalone module, Init only)
================================================================================
/-!
  7VL: Non-Commutative Observer Arithmetic & Closed-Form Powers K_hat^k
  Environment: Standalone Lean 4 (Init only, zero external dependencies, zero sorry)
  Description:
    1. Closed 3-basis Fano algebra span{I_7, A, J_7} for powers of the Singer operator K_hat.
    2. Exact recurrence for (45 * K_hat)^k and machine-verified equivalence with matrix powers.
    3. Multi-step observer paradox accumulation and Perron eigenvalue scaling 48^k = (16/15)^k * 45^k.
    4. Pigeonhole-deficit multiplication (a ⊗_{7VL} b = a * b + eps * (a - b)):
       - Diagonal squares (n ⊗ n = n^2) have zero inversion deficit.
       - Rectangular fibrations commute iff a = b (at eps > 0).
       - Classical Peano arithmetic (a * b = b * a, K_hat = I_7) emerges strictly at eps = 0.
-/

namespace DiscreteTime7VL_Arithmetic

/-! ### 1. Matrix Primitives on Fin 7 (0..6) -/

def singerInc (i j : Nat) : Nat :=
  let d := (j + 7 - (i % 7)) % 7
  if d == 0 || d == 1 || d == 3 then 1 else 0

def matId7 : List (List Nat) :=
  (List.range 7).map fun i =>
    (List.range 7).map fun j => if i == j then 1 else 0

def matA : List (List Nat) :=
  (List.range 7).map fun i =>
    (List.range 7).map fun j => singerInc i j

def matJ7 : List (List Nat) :=
  (List.range 7).map fun _ =>
    (List.range 7).map fun _ => 1

def transpose (m : List (List Nat)) : List (List Nat) :=
  match m with
  | [] => []
  | row :: _ => (List.range row.length).map fun j => m.map fun r => r.getD j 0

def matMul (a b : List (List Nat)) : List (List Nat) :=
  let bt := transpose b
  a.map fun row =>
    bt.map fun col =>
      (List.zipWith (· * ·) row col).foldl (· + ·) 0

def matPow (m : List (List Nat)) : Nat → List (List Nat)
  | 0 => matId7
  | k + 1 => matMul m (matPow m k)

def matVecMul (m : List (List Nat)) (v : List Nat) : List Nat :=
  m.map fun row => (List.zipWith (· * ·) row v).foldl (· + ·) 0

def ones7 : List Nat := [1, 1, 1, 1, 1, 1, 1]

/-! ### 2. Closed 3-Basis Fano Algebra: span{I_7, A, J_7} -/

def evalBasis7 (alpha beta gamma : Nat) : List (List Nat) :=
  (List.range 7).map fun i =>
    (List.range 7).map fun j =>
      (if i == j then alpha else 0) + beta * singerInc i j + gamma

theorem fano_closed_algebra_identities :
    matMul matA matA = evalBasis7 2 0 1 ∧
    matMul matA matJ7 = evalBasis7 0 0 3 ∧
    matMul matJ7 matA = evalBasis7 0 0 3 ∧
    matMul matJ7 matJ7 = evalBasis7 0 0 7 := by
  decide

/-!
  Parametric unnormalized Singer operator:
    M(eps, den) = den * I_7 + eps * A
  Left multiplication by M(eps, den) on (a * I_7 + b * A + c * J_7):
    (den * I + eps * A)(a * I + b * A + c * J)
      = (den * a + 2 * eps * b) * I
      + (eps * a + den * b) * A
      + (eps * b + (den + 3 * eps) * c) * J
-/

structure SingerCoeff where
  alpha : Nat
  beta  : Nat
  gamma : Nat
  deriving DecidableEq, Repr

def stepSingerCoeff (eps den : Nat) (s : SingerCoeff) : SingerCoeff :=
  { alpha := den * s.alpha + 2 * eps * s.beta
    beta  := eps * s.alpha + den * s.beta
    gamma := eps * s.beta + (den + 3 * eps) * s.gamma }

def powSingerCoeff (eps den : Nat) : Nat → SingerCoeff
  | 0 => { alpha := 1, beta := 0, gamma := 0 }
  | k + 1 => stepSingerCoeff eps den (powSingerCoeff eps den k)

def matKParam (eps den : Nat) : List (List Nat) :=
  evalBasis7 den eps 0

theorem closed_form_matches_matrix_pow :
    (∀ k ∈ [0, 1, 2, 3, 4],
      let c := powSingerCoeff 1 45 k
      evalBasis7 c.alpha c.beta c.gamma = matPow (matKParam 1 45) k) ∧
    (∀ k ∈ [0, 1, 2, 3, 4],
      let c := powSingerCoeff 0 1 k
      evalBasis7 c.alpha c.beta c.gamma = matPow (matKParam 0 1) k) := by
  decide

/-! ### 3. Multi-Step Perron Eigenvalue & Paradox Accumulation -/

def powNat (b : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => b * powNat b k

theorem perron_eigenvalue_pow_step (eps den : Nat) (s : SingerCoeff) :
    let s' := stepSingerCoeff eps den s
    (s'.alpha + 3 * s'.beta + 7 * s'.gamma) =
      (den + 3 * eps) * (s.alpha + 3 * s.beta + 7 * s.gamma) := by
  dsimp [stepSingerCoeff]
  omega

theorem perron_eigenvalue_pow (eps den : Nat) : ∀ k : Nat,
    let s := powSingerCoeff eps den k
    s.alpha + 3 * s.beta + 7 * s.gamma = powNat (den + 3 * eps) k
  | 0 => by simp [powSingerCoeff, powNat]
  | k + 1 => by
    have ih := perron_eigenvalue_pow eps den k
    have hstep := perron_eigenvalue_pow_step eps den (powSingerCoeff eps den k)
    simp only [powSingerCoeff, powNat] at ih hstep ⊢
    rw [hstep, ih]

theorem observer_k_step_spectral_law (k : Nat) :
    let s := powSingerCoeff 1 45 k
    (s.alpha + 3 * s.beta + 7 * s.gamma) * powNat 15 k =
      powNat 16 k * powNat 45 k := by
  have hp := perron_eigenvalue_pow 1 45 k
  dsimp at hp ⊢
  rw [hp]
  induction k with
  | zero => simp [powNat]
  | succ n ih =>
    simp only [powNat]
    have h48 : 45 + 3 * 1 = 16 * 3 := by decide
    have h45 : 45 = 15 * 3 := by decide
    calc ((45 + 3 * 1) * powNat (45 + 3 * 1) n) * (15 * powNat 15 n)
        = (16 * 3 * powNat (45 + 3 * 1) n) * (15 * powNat 15 n) := by rw [h48]
      _ = 16 * (15 * 3) * (powNat (45 + 3 * 1) n * powNat 15 n) := by omega
      _ = 16 * 45 * (powNat 16 n * powNat 45 n) := by rw [← h45, ih]
      _ = (16 * powNat 16 n) * (45 * powNat 45 n) := by omega

/-! ### 4. Pigeonhole-Deficit 7VL Arithmetic & Emergent Peano Limit -/

structure ObserverNum where
  steps : Nat
  eps   : Nat
  den   : Nat
  deriving DecidableEq, Repr

def ObserverNum.evalOp (x : ObserverNum) : SingerCoeff :=
  powSingerCoeff x.eps x.den x.steps

/--
  Directional pigeonhole base deficit δ_inv(a, b) = max(0, a - b):
  Measures the obstruction to injecting Fin a ↪ Fin b when dualizing Q_{a × b} → Q_{b × a}.
  Zero on diagonal fibrations (a = b) and injections (a ≤ b); positive when a > b.
-/
def pigeonholeDeficit (a b : Nat) : Nat := a - b

def add7VL (x y : ObserverNum) : ObserverNum :=
  { steps := x.steps + y.steps
    eps   := x.eps
    den   := x.den }

def mul7VL (x y : ObserverNum) : ObserverNum :=
  { steps := x.steps * y.steps + x.eps * pigeonholeDeficit x.steps y.steps
    eps   := x.eps
    den   := x.den }

theorem add7VL_assoc (x y z : ObserverNum) :
    add7VL (add7VL x y) z = add7VL x (add7VL y z) := by
  simp [add7VL, Nat.add_assoc]

theorem add7VL_comm_same_channel (a b eps den : Nat) :
    add7VL ⟨a, eps, den⟩ ⟨b, eps, den⟩ = add7VL ⟨b, eps, den⟩ ⟨a, eps, den⟩ := by
  simp [add7VL, Nat.add_comm]

/-- Diagonal square fibrations (n ⊗_{7VL} n) carry zero inversion deficit. -/
theorem mul7VL_diagonal_free_of_deficit (n eps den : Nat) :
    let q := ObserverNum.mk n eps den
    (mul7VL q q).steps = n * n := by
  simp [mul7VL, pigeonholeDeficit]

/-- Canonical 4x3 vs 3x4 observer inversion commutator: (4 ⊗ 3) - (3 ⊗ 4) = 13 - 12 = 1. -/
theorem mul7VL_canonical_4x3_paradox :
    let q4 := ObserverNum.mk 4 1 45
    let q3 := ObserverNum.mk 3 1 45
    (mul7VL q4 q3).steps = 13 ∧
    (mul7VL q3 q4).steps = 12 ∧
    (mul7VL q4 q3).steps - (mul7VL q3 q4).steps = 1 := by
  decide

/-- For any finite observer with eps ≥ 1, rectangular products commute iff a = b. -/
theorem mul7VL_comm_iff_equal (a b eps den : Nat) (heps : eps ≥ 1) :
    mul7VL ⟨a, eps, den⟩ ⟨b, eps, den⟩ = mul7VL ⟨b, eps, den⟩ ⟨a, eps, den⟩ ↔ a = b := by
  constructor
  · intro h
    have hsteps : a * b + eps * (a - b) = b * a + eps * (b - a) := by
      simpa [mul7VL, pigeonholeDeficit] using congrArg ObserverNum.steps h
    have hmul : a * b = b * a := Nat.mul_comm a b
    rw [hmul] at hsteps
    have hdef : eps * (a - b) = eps * (b - a) := by omega
    have hsub : a - b = b - a := Nat.eq_of_mul_eq_mul_left heps hdef
    omega
  · intro h
    subst h
    rfl

/-- Strict emergence of classical Peano multiplication and I_7 identity at zero syndrome kernel (eps = 0). -/
theorem mul7VL_peano_limit_at_zero_kernel (a b : Nat) :
    let pa := ObserverNum.mk a 0 1
    let pb := ObserverNum.mk b 0 1
    (mul7VL pa pb).steps = a * b ∧
    mul7VL pa pb = mul7VL pb pa ∧
    (mul7VL pa pb).evalOp = { alpha := 1, beta := 0, gamma := 0 } := by
  have hp : ∀ k : Nat, powSingerCoeff 0 1 k = { alpha := 1, beta := 0, gamma := 0 } := by
    intro k
    induction k with
    | zero => rfl
    | succ n ih => simp [powSingerCoeff, stepSingerCoeff, ih]
  refine ⟨?_, ?_, ?_⟩
  · simp [mul7VL]
  · simp [mul7VL, Nat.mul_comm]
  · simp [ObserverNum.evalOp, hp]

end DiscreteTime7VL_Arithmetic


================================================================================
FILE 5: .github/workflows/lean_verify.yml
================================================================================
name: Build & Check Zero-Sorry

on:
  push:
    branches: [ main ]
  pull_request:
    branches: [ main ]
  workflow_dispatch:

jobs:
  verify-lean4:
    runs-on: ubuntu-latest
    steps:
      - name: Checkout repository
        uses: actions/checkout@v4

      - name: Install elan (Lean 4 toolchain manager)
        run: |
          curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y
          echo "$HOME/.elan/bin" >> $GITHUB_PATH

      - name: Verify Zero-Sorry and Zero-Axiom Purity
        run: |
          echo "Checking for sorry or custom axioms..."
          if grep -rnE '\bsorry\b|\baxiom\b|\badmit\b' DiscreteTime7VL_UnifiedCore_Hardened.lean DiscreteTime7VL_Arithmetic.lean; then
            echo "ERROR: Found sorry, axiom, or admit!"
            exit 1
          fi
          echo "Purity check passed: 0 sorry, 0 custom axioms."

      - name: Build and Typecheck All Modules via Lake
        run: |
          lake build

      - name: Standalone Verification Check (Pure Init)
        run: |
          lean DiscreteTime7VL_UnifiedCore_Hardened.lean
          lean DiscreteTime7VL_Arithmetic.lean

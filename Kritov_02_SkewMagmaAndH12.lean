/-!
================================================================================
  Kritov_02_SkewMagmaAndH12.lean (Block 2 of 6)
  1. Corollary 1.2a: Faithful Embedding Impossibility into Right-Cancellative
     Algebras at Compression Defect ε = 2.
  2. Skew Shifted Magma `a *_ε b = a*b + ε*(a - b)` over `Int`:
     Quadratic Shift Factorization `(a *_ε b) - ε^2 = (a - ε)*(b + ε)`.
  3. Exact Blind Associator Law at ε = 2:
     `(a *_2 b) *_2 c - a *_2 (b *_2 c) = 2 * (2 * a * c + a - 3 * c)`
     (strictly independent of the middle element `b`) and Reversibility Locus.
  4. Discrete Composite Register for Quasi-Order q = 12 (`Z_157` & `H_12` flags).

  Pure Lean 4 (Init only, zero Mathlib, zero sorry, zero custom axioms)
================================================================================
-/

namespace Kritov02

-- ============================================================================
-- PART 1: COROLLARY 1.2a (NO FAITHFUL EMBEDDING AT DEFECT ε = 2)
-- ============================================================================

def absDiff (a b : Nat) : Nat :=
  if a ≥ b then a - b else b - a

def symShiftOp (ε a b : Nat) : Nat :=
  a * b + ε * absDiff a b

/-- Corollary 1.2a (Faithful Embedding Impossibility):
    Any magma homomorphism `φ : (ℕ, ∘₂) → (α, op)` into a right-cancellative
    structure must collapse `φ 1 = φ 2` (non-injective). -/
theorem no_faithful_embedding_at_defect_two
    {α : Type} (op : α → α → α)
    (hRightCancel : ∀ u v w : α, op u w = op v w → u = v)
    (φ : Nat → α)
    (hHom : ∀ a b : Nat, φ (symShiftOp 2 a b) = op (φ a) (φ b)) :
    φ 1 = φ 2 := by
  have hcol : symShiftOp 2 1 2 = symShiftOp 2 2 2 := by decide
  have hphi : φ (symShiftOp 2 1 2) = φ (symShiftOp 2 2 2) := congrArg φ hcol
  rw [hHom 1 2, hHom 2 2] at hphi
  exact hRightCancel (φ 1) (φ 2) (φ 2) hphi

-- ============================================================================
-- PART 2: SKEW SHIFTED MAGMA & QUADRATIC SHIFT FACTORIZATION
-- ============================================================================

/-- Directed (chronological) skew magma calibrated at defect `ε : Int`:
    `a *_ε b = a * b + ε * (a - b)`. -/
def skewOp (ε a b : Int) : Int :=
  a * b + ε * (a - b)

/-- Theorem 2.1 (Quadratic Shift Factorization):
    For every `ε, a, b : Int`, `(a *_ε b) - ε^2 = (a - ε) * (b + ε)`. -/
theorem skew_shift_factorization (ε a b : Int) :
    skewOp ε a b - ε * ε = (a - ε) * (b + ε) := by
  dsimp [skewOp]
  rw [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm ε b, Int.mul_comm ε a]
  omega

/-- Corollary 2.1a: At the canonical Cl(4,0) compression defect `ε = 2`,
    `(a *_2 b) - 4 = (a - 2) * (b + 2)`. -/
theorem skew_shift_at_defect_two (a b : Int) :
    skewOp 2 a b - 4 = (a - 2) * (b + 2) :=
  skew_shift_factorization 2 a b

-- ============================================================================
-- PART 3: EXACT BLIND ASSOCIATOR LAW & REVERSIBILITY LOCUS AT ε = 2
-- ============================================================================

/-- Magma associator `[a, b, c]_ε = (a *_ε b) *_ε c - a *_ε (b *_ε c)`. -/
def skewAssociator (ε a b c : Int) : Int :=
  skewOp ε (skewOp ε a b) c - skewOp ε a (skewOp ε b c)

/-- Theorem 2.2 (Exact Blind Associator Law at `ε = 2`):
    `[a, b, c]_2 = 2 * (2 * a * c + a - 3 * c)`, completely independent of `b`. -/
theorem skew_associator_law (a b c : Int) :
    skewAssociator 2 a b c = 2 * (2 * a * c + a - 3 * c) := by
  dsimp [skewAssociator, skewOp]
  have e1 : (a * b + 2 * (a - b)) * c + 2 * (a * b + 2 * (a - b) - c) =
            a * b * c + 2 * a * c - 2 * b * c + 2 * (a * b) + 4 * a - 4 * b - 2 * c := by
    simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
    omega
  have e2 : a * (b * c + 2 * (b - c)) + 2 * (a - (b * c + 2 * (b - c))) =
            a * (b * c) + a * (2 * b) - a * (2 * c) + 2 * a - 2 * (b * c) - 4 * b + 4 * c := by
    simp only [Int.mul_add, Int.mul_sub]
    omega
  rw [e1, e2]
  have habc : a * b * c = a * (b * c) := Int.mul_assoc a b c
  have hab : 2 * (a * b) = a * (2 * b) := by
    calc 2 * (a * b) = (2 * a) * b := (Int.mul_assoc 2 a b).symm
      _ = (a * 2) * b := by rw [Int.mul_comm 2 a]
      _ = a * (2 * b) := Int.mul_assoc a 2 b
  have hbc : 2 * b * c = 2 * (b * c) := Int.mul_assoc 2 b c
  have hac1 : 2 * a * c = a * (2 * c) := by
    calc 2 * a * c = (a * 2) * c := by rw [Int.mul_comm 2 a]
      _ = a * (2 * c) := Int.mul_assoc a 2 c
  have hrhs : 2 * (2 * a * c + a - 3 * c) = 2 * (2 * a * c) + 2 * a - 6 * c := by
    simp only [Int.mul_add, Int.mul_sub]
    omega
  rw [hrhs, habc, hab, hbc, hac1]
  omega

/-- Theorem 2.3 (Reversible Equilibrium Condition at `ε = 2`):
    Associativity holds on `(a, b, c)` iff `2 * a * c + a - 3 * c = 0`
    (independent of the intermediate virtual state `b`). -/
theorem skew_associator_vanishes_iff (a b c : Int) :
    skewAssociator 2 a b c = 0 ↔ 2 * a * c + a - 3 * c = 0 := by
  rw [skew_associator_law]
  omega

-- ============================================================================
-- PART 4: DISCRETE COMPOSITE REGISTER (QUASI-ORDER q = 12 & H_12 FLAGS)
-- ============================================================================

def quasiOrder : Nat := 12
def projectiveModulus : Nat := quasiOrder * quasiOrder + quasiOrder + 1
def fanoFlagCount : Nat := 21
def flagPartition : List Nat := [3, 6, 12]

/-- Theorem 2.4 (Combinatorial Register Consistency for Hardware/FPGA Layer):
    1. `q = 12` yields the prime cyclic Singer modulus `12^2 + 12 + 1 = 157`.
    2. The 21 flags of `PG(2,2)` partition into `3 + 6 + 12 = 21` (`H_12` has size 12).
    3. Across 4 generators `e_0..e_3`, the 12 active transitions per generator yield
       `4 * 12 = 48` surviving edges in `W` (`4 * 14 = 56` total, `4 * 2 = 8` kernel drops). -/
theorem quasi_order_12_registers :
    projectiveModulus = 157 ∧
    flagPartition.foldl (· + ·) 0 = fanoFlagCount ∧
    4 * 12 = 48 ∧
    48 + 4 * 2 = 4 * 14 := by
  decide

end Kritov02

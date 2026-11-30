/-!
  7VL: Operator Zeta Function, Spectral Splitting & Observer Primes (Level IV)
  Author: Alex Mokhov (ORCID: 0009-0005-7759-1974)
  Environment: Standalone Lean 4 (Init only, zero external dependencies, zero sorry)
-/

namespace DiscreteTime7VL_ZetaAndPrimes

def powNat (b : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => b * powNat b k

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-! ### 1. 7-Component Circulant Algebra & Normalized Partial Zeta Sum -/
structure Circ7 where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat
  c6 : Nat
  deriving DecidableEq, Repr

def Circ7.zero : Circ7 :=
  { c0 := 0, c1 := 0, c2 := 0, c3 := 0, c4 := 0, c5 := 0, c6 := 0 }


def Circ7.id : Circ7 :=
  { c0 := 1, c1 := 0, c2 := 0, c3 := 0, c4 := 0, c5 := 0, c6 := 0 }

def Circ7.add (x y : Circ7) : Circ7 :=
  { c0 := x.c0 + y.c0, c1 := x.c1 + y.c1, c2 := x.c2 + y.c2,
    c3 := x.c3 + y.c3, c4 := x.c4 + y.c4, c5 := x.c5 + y.c5, c6 := x.c6 + y.c6 }

def Circ7.smul (k : Nat) (x : Circ7) : Circ7 :=
  { c0 := k * x.c0, c1 := k * x.c1, c2 := k * x.c2,
    c3 := k * x.c3, c4 := k * x.c4, c5 := k * x.c5, c6 := k * x.c6 }

def Circ7.rowSum (c : Circ7) : Nat :=
  c.c0 + c.c1 + c.c2 + c.c3 + c.c4 + c.c5 + c.c6

def stepCirc7 (eps den : Nat) (c : Circ7) : Circ7 :=
  { c0 := den * c.c0 + eps * (c.c0 + c.c6 + c.c4)
    c1 := den * c.c1 + eps * (c.c1 + c.c0 + c.c5)
    c2 := den * c.c2 + eps * (c.c2 + c.c1 + c.c6)
    c3 := den * c.c3 + eps * (c.c3 + c.c2 + c.c0)
    c4 := den * c.c4 + eps * (c.c4 + c.c3 + c.c1)
    c5 := den * c.c5 + eps * (c.c5 + c.c4 + c.c2)
    c6 := den * c.c6 + eps * (c.c6 + c.c5 + c.c3) }

def powCirc7 (eps den : Nat) : Nat → Circ7
  | 0 => Circ7.id
  | k + 1 => stepCirc7 eps den (powCirc7 eps den k)

def zetaTerm7VL (N s eps den n : Nat) : Circ7 :=
  let dirichletWeight := powNat (fact N / n) s
  let channelNorm := powNat den (N - n)
  Circ7.smul (dirichletWeight * channelNorm) (powCirc7 eps den (n - 1))

def partialZeta7VL (N s eps den : Nat) : Circ7 :=
  (List.range N).foldl
    (fun acc idx => Circ7.add acc (zetaTerm7VL N s eps den (idx + 1)))
    Circ7.zero

theorem rowSum_smul (k : Nat) (x : Circ7) :
    (Circ7.smul k x).rowSum = k * x.rowSum := by
  rcases x with ⟨x0, x1, x2, x3, x4, x5, x6⟩
  simp only [Circ7.smul, Circ7.rowSum, Nat.mul_add]

theorem stepCirc7_rowSum (eps den : Nat) (c : Circ7) :
    (stepCirc7 eps den c).rowSum = (den + 3 * eps) * c.rowSum := by
  rcases c with ⟨c0, c1, c2, c3, c4, c5, c6⟩
  dsimp [stepCirc7, Circ7.rowSum]
  have h1 : (den + 3 * eps) * (c0 + c1 + c2 + c3 + c4 + c5 + c6) =
      den * (c0 + c1 + c2 + c3 + c4 + c5 + c6) +
      (eps + eps + eps) * (c0 + c1 + c2 + c3 + c4 + c5 + c6) := by
    have h3 : 3 * eps = eps + eps + eps := by omega
    rw [Nat.add_mul, h3]
  rw [h1, Nat.add_mul, Nat.add_mul]
  simp only [Nat.mul_add]
  omega

theorem powCirc7_rowSum (eps den : Nat) : ∀ k : Nat,
    (powCirc7 eps den k).rowSum = powNat (den + 3 * eps) k
  | 0 => by simp [powCirc7, Circ7.id, Circ7.rowSum, powNat]
  | k + 1 => by
    have ih := powCirc7_rowSum eps den k
    have hs := stepCirc7_rowSum eps den (powCirc7 eps den k)
    simp only [powCirc7, powNat] at ih hs ⊢
    rw [hs, ih]

theorem zetaTerm7VL_perron_weight (N s n : Nat) :
    (zetaTerm7VL N s 1 45 n).rowSum =
      powNat (fact N / n) s * powNat 45 (N - n) * powNat 48 (n - 1) := by
  dsimp [zetaTerm7VL]
  rw [rowSum_smul, powCirc7_rowSum]
  have h48 : 45 + 3 * 1 = 48 := by decide
  rw [h48, Nat.mul_assoc]


theorem partialZeta_N3_s1_observer :
    partialZeta7VL 3 1 1 45 =
            { c0 := 22592, c1 := 319, c2 := 2, c3 := 319, c4 := 4, c5 := 0, c6 := 2 } := by
  decide


theorem partialZeta_N3_s1_peano_limit :
    partialZeta7VL 3 1 0 1 =
      { c0 := 11, c1 := 0, c2 := 0, c3 := 0, c4 := 0, c5 := 0, c6 := 0 } := by
  decide

/-! ### 2. Directed & Symmetric Observer Prime Spectra -/

def mul7VLDir (a b : Nat) : Nat := a * b + (a - b)
def absDiff (a b : Nat) : Nat := (a - b) + (b - a)
def mul7VLSym (a b : Nat) : Nat := a * b + absDiff a b

def isDecomposableDir (n : Nat) : Bool :=
  (List.range (n + 1)).any fun a =>
    (List.range (n + 1)).any fun b => a ≥ 2 && b ≥ 2 && mul7VLDir a b == n

def isPrimeDir (n : Nat) : Bool := n ≥ 2 && !isDecomposableDir n

def isDecomposableSym (n : Nat) : Bool :=
  (List.range (n + 1)).any fun a =>
    (List.range (n + 1)).any fun b => a ≥ 2 && b ≥ 2 && mul7VLSym a b == n

def isPrimeSym (n : Nat) : Bool := n ≥ 2 && !isDecomposableSym n

theorem directed_primes_up_to_60 :
    (List.range 61).filter isPrimeDir = [2, 3, 5, 11, 23, 47, 59] := by
  decide

theorem fourteen_is_symmetric_observer_prime :
    isPrimeSym 14 = true ∧ isPrimeSym 7 = false ∧ isPrimeSym 13 = false := by
  decide

end DiscreteTime7VL_ZetaAndPrimes

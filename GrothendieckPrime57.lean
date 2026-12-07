set_option maxRecDepth 2000000

/-!
  GrothendieckPrime57.lean
  A formal proof in Lean 4 that Grothendieck's prime (57 = 3 × 19) is genuinely
  irreducible in the commutative non-associative deformation of multiplication
    a ∘_ε b = a * b + ε * |a - b|
  at ε = 2, while unique factorization breaks down for the first time at 16.

  Author: Alex Mokhov (ORCID: 0009-0005-7759-1974)
  Environment: Standalone Lean 4 (Init only, zero custom axioms, zero sorry)
-/

namespace GrothendieckPrime57

/-- Absolute difference `|a - b|` on natural numbers. -/
def absDiff (a b : Nat) : Nat :=
  (a - b) + (b - a)

/-- Symmetric deformed multiplication with coupling parameter `ε`:
    `a ∘_ε b = a * b + ε * |a - b|`. -/
def mulObs (eps a b : Nat) : Nat :=
  a * b + eps * absDiff a b

/-- Tail-recursive search for a factorization `n = a ∘_ε b` (`2 ≤ b ≤ a ≤ n`). -/
def hasFactorAux (eps n a b : Nat) : Bool :=
  if a > n then false
  else if b > a then hasFactorAux eps n (a + 1) 2
  else if mulObs eps a b == n then true
  else hasFactorAux eps n a (b + 1)
termination_by (n + 1 - a, a + 1 - b)

/-- Computable irreducibility ("primality") in `(ℕ≥2, ∘_ε)`. -/
def isPrimeObs (eps n : Nat) : Bool :=
  n ≥ 2 && !hasFactorAux eps n 2 2

/-- Tail-recursive counter of unordered factorizations `n = a ∘_ε b` (`2 ≤ b ≤ a ≤ n`). -/
def countFactorsAux (eps n a b acc : Nat) : Nat :=
  if a > n then acc
  else if b > a then countFactorsAux eps n (a + 1) 2 acc
  else
    let acc' := if mulObs eps a b == n then acc + 1 else acc
    countFactorsAux eps n a (b + 1) acc'
termination_by (n + 1 - a, a + 1 - b)

def decompsCount (eps n : Nat) : Nat :=
  countFactorsAux eps n 2 2 0

/-! ### 1. Exact Shifted-Divisor Identity (`ε = 2`) -/

/-- For all `a ≥ b ≥ 2`, `(a ∘_2 b) - 4 = (a - 2) * (b + 2)`.
    Hence `n` is composite in `∘_2` iff `n - 4 = u * v` with `u ≥ 1` and `4 ≤ v ≤ u + 4`. -/
theorem shifted_divisor_identity (a b : Nat) (hb : b ≥ 2) (hab : a ≥ b) :
    mulObs 2 a b - 4 = (a - 2) * (b + 2) := by
  have habs : absDiff a b = a - b := by unfold absDiff; omega
  have hmul : mulObs 2 a b = a * b + 2 * (a - b) := by unfold mulObs; rw [habs]
  rw [hmul]
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  have h1 : (2 + u + d) - (2 + u) = d := by omega
  have h2 : (2 + u + d) - 2 = u + d := by omega
  rw [h1, h2]
  simp only [Nat.add_mul, Nat.mul_add]
  omega

/-! ### 2. Grothendieck's Prime (57) & Breakdown of Unique Factorization at 16 -/

/-- At `ε = 0` (classical), `57 = 19 * 3` is composite.
    At `ε = 2`, `57` is genuinely irreducible (`isPrimeObs 2 57 = true`),
    whereas `19 = 5 ∘_2 3` becomes composite! -/
theorem grothendieck_57_is_prime :
    mulObs 0 19 3 = 57 ∧
    isPrimeObs 0 57 = false ∧
    isPrimeObs 2 57 = true ∧
    mulObs 2 5 3 = 19 ∧
    isPrimeObs 2 19 = false := by
  decide

/-- `n = 16` is the smallest integer where unique factorization into atoms fails:
    `16 = 2 ∘_2 5` (2 atoms) and `16 = (2 ∘_2 2) ∘_2 (2 ∘_2 2)` (4 atoms). -/
theorem nonunique_factorization_at_16 :
    ((List.range' 2 14).all fun n => decompsCount 2 n ≤ 1) = true ∧
    decompsCount 2 16 = 2 ∧
    mulObs 2 5 2 = 16 ∧
    mulObs 2 (mulObs 2 2 2) (mulObs 2 2 2) = 16 ∧
    isPrimeObs 2 2 = true ∧
    isPrimeObs 2 5 = true := by
  decide

/-! ### 3. Spectrum of Atoms up to 60 and Count up to 100 (`ε = 2`) -/

theorem atoms_up_to_60 :
    (List.range 61).filter (isPrimeObs 2) =
      [2, 3, 5, 6, 7, 10, 11, 13, 15, 17, 18, 21, 23, 26, 27,
       30, 31, 33, 35, 37, 38, 41, 42, 43, 45, 47, 50, 51, 55, 57] := by
  decide

theorem atoms_count_up_to_100 :
    ((List.range 101).filter (isPrimeObs 2)).length = 48 := by
  decide

end GrothendieckPrime57

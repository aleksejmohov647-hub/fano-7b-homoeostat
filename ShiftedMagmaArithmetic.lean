set_option maxRecDepth 2000000

/-!
  ShiftedMagmaArithmetic.lean
  Algebraic Shift Identity, Divisor-Interval Characterization of Irreducibility,
  Irreducibility of Shifted Primes `p + ε^2`, and Non-Unique Factorization Lengths
  in the Commutative Non-Associative Magma `(ℕ≥2, a ∘_ε b = ab + ε|a - b|)`.

  Author: Alex Mokhov (ORCID: 0009-0005-7759-1974)
  Environment: Standalone Lean 4 (Init only, zero custom axioms, zero sorry)
-/

namespace ShiftedMagmaArithmetic

/-- Absolute difference `|a - b|` on natural numbers. -/
def absDiff (a b : Nat) : Nat :=
  (a - b) + (b - a)

/-- Commutative deformed multiplication `a ∘_ε b = a * b + ε * |a - b|`. -/
def mulObs (eps a b : Nat) : Nat :=
  a * b + eps * absDiff a b

/-- Computable irreducibility ("atomicity") in `(ℕ≥2, ∘_ε)`. -/
def isPrimeObs (eps n : Nat) : Bool :=
  n ≥ 2 && !((List.range' 2 (n - 1)).any fun a =>
    (List.range' 2 (a - 1)).any fun b => mulObs eps a b == n)

/-- Standard primality on `ℕ` without external libraries. -/
def IsClassicalPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-! ### 1. Exact Algebraic Shift Identity -/

/-- For all `a ≥ b` and `a ≥ ε`, `(a ∘_ε b) - ε^2 = (a - ε) * (b + ε)`. -/
theorem shifted_mul_identity (eps a b : Nat) (hab : a ≥ b) (ha : a ≥ eps) :
    mulObs eps a b - eps * eps = (a - eps) * (b + eps) := by
  have habs : absDiff a b = a - b := by unfold absDiff; omega
  have hmul : mulObs eps a b = a * b + eps * (a - b) := by unfold mulObs; rw [habs]
  rw [hmul]
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ha
  have h1 : (eps + u) - eps = u := by omega
  rw [h1]
  have h2 : (eps + u) * b + eps * ((eps + u) - b) = eps * eps + u * (b + eps) := by
    have hsub : (eps + u) - b + b = eps + u := Nat.sub_add_cancel hab
    calc
      (eps + u) * b + eps * ((eps + u) - b)
        = eps * b + u * b + eps * ((eps + u) - b) := by rw [Nat.add_mul]
      _ = u * b + eps * (((eps + u) - b) + b) := by
          simp only [Nat.mul_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      _ = u * b + eps * (eps + u) := by rw [hsub]
      _ = eps * eps + u * (b + eps) := by
          simp only [Nat.mul_add, Nat.mul_comm, Nat.add_left_comm]
  rw [h2]
  omega

/-- Upper bound when the larger factor is strictly below `ε`:
    if `b ≤ a` and `a + 1 ≤ ε`, then `a ∘_ε b ≤ ε^2`. -/
theorem small_factor_upper_bound (eps a b : Nat) (hab : b ≤ a) (ha : a + 1 ≤ eps) :
    mulObs eps a b ≤ eps * eps := by
  have habs : absDiff a b = a - b := by unfold absDiff; omega
  unfold mulObs
  rw [habs]
  have ha_le : a ≤ eps := by omega
  calc
    a * b + eps * (a - b)
      ≤ eps * b + eps * (a - b) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right b ha_le) _
    _ = eps * (b + (a - b)) := by rw [← Nat.mul_add]
    _ = eps * a := by congr 1; omega
    _ ≤ eps * eps := Nat.mul_le_mul_left eps ha_le

/-! ### 2. Divisor-Interval Condition & Irreducibility of `p + ε^2` -/

/-- If `n ≥ ε^2 + 1` decomposes as `n = a ∘_ε b` with `a ≥ b ≥ 2`, then `n - ε^2`
    admits a factorization `(n - ε^2) = u * v` with `v ≥ 2 + ε` and `v^2 ≤ n + 2 * ε * v`. -/
theorem composite_gives_shifted_divisor (eps n a b : Nat)
    (hn : n ≥ eps * eps + 1) (hb : b ≥ 2) (hab : a ≥ b) (heq : mulObs eps a b = n) :
    ∃ u v : Nat, n - eps * eps = u * v ∧ v ≥ 2 + eps ∧ v * v ≤ n + 2 * eps * v := by
  have ha : a ≥ eps := by
    by_contra hnot
    have ha1 : a + 1 ≤ eps := by omega
    have hle : mulObs eps a b ≤ eps * eps := small_factor_upper_bound eps a b hab ha1
    omega
  refine ⟨a - eps, b + eps, ?_, by omega, ?_⟩
  · rw [← heq]
    exact shifted_mul_identity eps a b hab ha
  · have h_id : n - eps * eps = (a - eps) * (b + eps) := by
      rw [← heq]
      exact shifted_mul_identity eps a b hab ha
    have hv_le : b + eps ≤ (a - eps) + 2 * eps := by omega
    calc
      (b + eps) * (b + eps)
        ≤ ((a - eps) + 2 * eps) * (b + eps) := Nat.mul_le_mul_right (b + eps) hv_le
      _ = (a - eps) * (b + eps) + 2 * eps * (b + eps) := by rw [Nat.add_mul]
      _ = (n - eps * eps) + 2 * eps * (b + eps) := by rw [← h_id]
      _ ≤ n + 2 * eps * (b + eps) := by omega

/-- For any `ε ≥ 1` and any classical prime `p ≥ 3 * ε + 2`,
    the shifted integer `n = p + ε^2` is irreducible in `(ℕ≥2, ∘_ε)`. -/
theorem shifted_prime_irreducible (eps p : Nat) (heps : eps ≥ 1)
    (hp : IsClassicalPrime p) (hp_large : p ≥ 3 * eps + 2) :
    ∀ a b : Nat, b ≥ 2 → a ≥ b → mulObs eps a b ≠ p + eps * eps := by
  intro a b hb hab heq
  have hn : p + eps * eps ≥ eps * eps + 1 := by omega
  obtain ⟨u, v, hdiv, hv_low, hv_sq⟩ :=
    composite_gives_shifted_divisor eps (p + eps * eps) a b hn hb hab heq
  have hp_eq : p = u * v := by omega
  have hdvd : v ∣ p := ⟨u, hp_eq⟩
  rcases hp.2 v hdvd with hv1 | hvp
  · omega
  · rw [hvp] at hv_sq
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp_large
    have h1 : (3 * eps + 2 + k) * (3 * eps + 2 + k) =
        9 * (eps * eps) + 12 * eps + 4 + 6 * eps * k + 4 * k + k * k := by
      simp only [Nat.add_mul, Nat.mul_add]
      omega
    have h2 : (3 * eps + 2 + k) + eps * eps + 2 * eps * (3 * eps + 2 + k) =
        7 * (eps * eps) + 7 * eps + 2 + 2 * eps * k + k := by
      simp only [Nat.add_mul, Nat.mul_add]
      omega
    omega

/-- Corollary: Grothendieck's prime `57 = 53 + 2^2` is irreducible in `(ℕ≥2, ∘_2)`
    as an immediate instance of `shifted_prime_irreducible` (`ε = 2`, `p = 53 ≥ 8`). -/
theorem grothendieck_57_from_general_theorem :
    ∀ a b : Nat, b ≥ 2 → a ≥ b → mulObs 2 a b ≠ 57 := by
  have hp53 : IsClassicalPrime 53 := by
    refine ⟨by decide, fun d hd => ?_⟩
    have hd_le : d ≤ 53 := Nat.le_of_dvd (by decide) hd
    have hmem : d ∈ List.range 54 := List.mem_range.mpr (Nat.lt_succ_of_le hd_le)
    have hfin : ∀ x ∈ List.range 54, x ∣ 53 → x = 1 ∨ x = 53 := by decide
    exact hfin d hmem hd
  have h := shifted_prime_irreducible 2 53 (by decide) hp53 (by decide)
  simpa using h

/-! ### 3. Non-Uniqueness of Factorization Lengths in `(ℕ≥2, ∘_2)` -/

/-- Binary parenthesization trees over atomic elements. -/
inductive AssocTree where
  | atom (val : Nat)
  | node (left right : AssocTree)
  deriving Repr, DecidableEq

def AssocTree.eval (eps : Nat) : AssocTree → Nat
  | .atom v => v
  | .node l r => mulObs eps (l.eval eps) (r.eval eps)

def AssocTree.leafCount : AssocTree → Nat
  | .atom _ => 1
  | .node l r => l.leafCount + r.leafCount

def AssocTree.allLeavesIrreducible (eps : Nat) : AssocTree → Bool
  | .atom v => isPrimeObs eps v
  | .node l r => l.allLeavesIrreducible eps && r.allLeavesIrreducible eps

/-- In `(ℕ≥2, ∘_2)`, `n = 16` admits complete factorizations into irreducible elements
    of distinct lengths (2 vs 4), proving that `(ℕ≥2, ∘_2)` is not half-factorial. -/
theorem not_half_factorial_at_16 :
    let t2 := AssocTree.node (.atom 5) (.atom 2)
    let t4 := AssocTree.node (.node (.atom 2) (.atom 2)) (.node (.atom 2) (.atom 2))
    t2.eval 2 = 16 ∧
    t4.eval 2 = 16 ∧
    t2.allLeavesIrreducible 2 = true ∧
    t4.allLeavesIrreducible 2 = true ∧
    t2.leafCount = 2 ∧
    t4.leafCount = 4 := by
  decide

end ShiftedMagmaArithmetic

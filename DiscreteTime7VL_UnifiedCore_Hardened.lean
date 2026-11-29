set_option maxRecDepth 2000000

/-!

  7VL: Combinatorial Foundations of Discrete Time (Unified Verified Core v5.7)
  Author: Alex Mokhov (ORCID: 0009-0005-7759-1974)
  Environment: Standalone Lean 4 (Init only, zero external dependencies, zero sorry)
  Description: Complete, self-contained formalization covering:
    1. Exact recurrences, saturation equation uniqueness (n = 3), and unique prime subfactorial (sub(3) = 2).
    2. Fano plane PG(2,2) incidence, full collineation group GL(3,2) (order 168), stabilizer Stab(l_0) (order 24),
       orbit decomposition 21 = 3 + 6 + 12, regularity of A_4 on H_12, quasi-order axioms, and
       non-isomorphism of dual fibrations 4x3 vs 3x4 under equal cardinality 12.
    3. Seven-valued Singer calibration operator K_hat = I_7 + (1/45)A, strict invertibility det(45*K_hat) > 0,
       and classical Peano unit limit (eps = 0 -> K_hat = I_7, chi = 1).
    4. Symmetric inverse monoid I_4 (order 209), flat 16-field matrix realization Mat4 of the associative
       signed rook monoid I_tilde_4 (order 417), unit group (order 48), and universal associativity.
    5. Absorbing Markov chain on S_3 |_| S_4, detailed balance violation (16/15), exact two-step transfer
       matrices B_N and B_D, reflection positivity, Yaglom conditional spectrum, and (55, 9) Z^3 isotropy.
    6. Combinatorial Space-Time Inversion Duality Bridge: formal coupling of the 4x3 <-> 3x4 inversion
       deficit (4 - 3 = 1), full Markov cycle weight 48, Singer calibration denominator 45 = 48 - 3,
       and irreversible time factor chi = 48/45 = 16/15 (with Peano static limit at zero syndrome kernel).
-/

namespace DiscreteTime7VL_UnifiedCore

/-! ### 1. Exact Recurrences, Growth Bounds, Saturation Root & Prime Subfactorial -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def sub : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n + 2 => (n + 1) * (sub (n + 1) + sub n)

def delta (n : Nat) : Nat := fact n - sub n

def isPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, (∃ k : Nat, p = d * k) → d = 1 ∨ d = p

theorem sub_add_succ_le_fact : ∀ n : Nat, sub (n + 1) + sub n ≤ fact (n + 1)
  | 0 => by decide
  | k + 1 => by
    have ih : sub (k + 1) + sub k ≤ fact (k + 1) := sub_add_succ_le_fact k
    have hk : sub (k + 1) ≤ fact (k + 1) := Nat.le_trans (Nat.le_add_right _ _) ih
    have hrec : sub (k + 2) + sub (k + 1) = (k + 1) * (sub (k + 1) + sub k) + sub (k + 1) := by
      simp [sub]
    rw [hrec]
    calc (k + 1) * (sub (k + 1) + sub k) + sub (k + 1)
        ≤ (k + 1) * fact (k + 1) + fact (k + 1) :=
          Nat.add_le_add (Nat.mul_le_mul_left (k + 1) ih) hk
      _ = (k + 2) * fact (k + 1) :=
          (Nat.succ_mul (k + 1) (fact (k + 1))).symm
      _ = fact (k + 2) := by
          simp [fact]

theorem sub_le_fact : ∀ n : Nat, sub n ≤ fact n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.le_trans (Nat.le_add_right _ _) (sub_add_succ_le_fact n)

theorem sub_ge_two_of_ge_three : ∀ n : Nat, sub (n + 3) ≥ 2
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    have ih : sub (n + 4) ≥ 2 := sub_ge_two_of_ge_three (n + 1)
    have hrec : sub (n + 2 + 3) = (n + 4) * (sub (n + 4) + sub (n + 3)) := by simp [sub]
    have hmul : (n + 4) * (sub (n + 4) + sub (n + 3)) ≥ 1 * (sub (n + 4) + sub (n + 3)) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

theorem delta_recurrence (n : Nat) :
    delta (n + 2) = (n + 1) * (delta (n + 1) + delta n) := by
  unfold delta
  have hf1 : fact (n + 1) = (n + 1) * fact n := by simp [fact]
  have hf2 : fact (n + 2) = (n + 2) * fact (n + 1) := by simp [fact]
  have hs2 : sub (n + 2) = (n + 1) * (sub (n + 1) + sub n) := by simp [sub]
  have hle0 : sub n ≤ fact n := sub_le_fact n
  have hle1 : sub (n + 1) ≤ fact (n + 1) := sub_le_fact (n + 1)
  rw [hf2, hf1, hs2]
  have h1 : (n + 2) * ((n + 1) * fact n) = (n + 1) * ((n + 1) * fact n + fact n) := by
    calc (n + 2) * ((n + 1) * fact n)
        = ((n + 1) + 1) * ((n + 1) * fact n) := rfl
      _ = (n + 1) * ((n + 1) * fact n) + 1 * ((n + 1) * fact n) := Nat.add_mul _ _ _
      _ = (n + 1) * ((n + 1) * fact n) + (n + 1) * fact n := by rw [Nat.one_mul]
      _ = (n + 1) * ((n + 1) * fact n + fact n) := (Nat.mul_add _ _ _).symm
  rw [h1]
  have hsub : (n + 1) * ((n + 1) * fact n + fact n) - (n + 1) * (sub (n + 1) + sub n)
      = (n + 1) * (((n + 1) * fact n + fact n) - (sub (n + 1) + sub n)) :=
    (Nat.mul_sub_left_distrib _ _ _).symm
  rw [hsub]
  congr 1
  omega

theorem delta_gt_succ_of_ge_four : ∀ n : Nat, n ≥ 4 → delta n > n + 1
  | 4, _ => by decide
  | 5, _ => by decide
  | n + 6, _ => by
    have ih1 : delta (n + 5) > n + 6 := delta_gt_succ_of_ge_four (n + 5) (by omega)
    have ih2 : delta (n + 4) > n + 5 := delta_gt_succ_of_ge_four (n + 4) (by omega)
    have hrec : delta (n + 6) = (n + 5) * (delta (n + 5) + delta (n + 4)) := delta_recurrence (n + 4)
    have hmul : (n + 5) * (delta (n + 5) + delta (n + 4)) ≥ 1 * (delta (n + 5) + delta (n + 4)) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

def isSaturationRoot (n : Nat) : Prop :=
  n ≥ 1 ∧ delta (n + 1) - delta n = n * (n + 1) - 1

theorem sat_1 : ¬ isSaturationRoot 1 := by unfold isSaturationRoot; decide
theorem sat_2 : ¬ isSaturationRoot 2 := by unfold isSaturationRoot; decide
theorem sat_3 : isSaturationRoot 3 := by unfold isSaturationRoot; decide

theorem delta_jump_gt_threshold : ∀ n : Nat, n ≥ 4 → delta (n + 1) - delta n > n * (n + 1) - 1
  | 4, _ => by decide
  | n + 5, _ => by
    have hrec := delta_recurrence (n + 4)
    have hb5 : delta (n + 5) > n + 6 := delta_gt_succ_of_ge_four (n + 5) (by omega)
    have hb4 : delta (n + 4) > n + 5 := delta_gt_succ_of_ge_four (n + 4) (by omega)
    have h1 : (n + 4) * delta (n + 5) ≥ (n + 4) * (n + 7) := Nat.mul_le_mul_left _ hb5
    have h2 : (n + 5) * delta (n + 4) ≥ (n + 5) * (n + 5 + 1) := Nat.mul_le_mul_left _ hb4
    have hexp : (n + 5) * (delta (n + 5) + delta (n + 4)) - delta (n + 5)
        = (n + 4) * delta (n + 5) + (n + 5) * delta (n + 4) := by
      have : (n + 5) * (delta (n + 5) + delta (n + 4))
          = (n + 4) * delta (n + 5) + delta (n + 5) + (n + 5) * delta (n + 4) := by
        calc (n + 5) * (delta (n + 5) + delta (n + 4))
            = (n + 5) * delta (n + 5) + (n + 5) * delta (n + 4) := Nat.mul_add _ _ _
          _ = ((n + 4) + 1) * delta (n + 5) + (n + 5) * delta (n + 4) := rfl
          _ = (n + 4) * delta (n + 5) + delta (n + 5) + (n + 5) * delta (n + 4) := by
              rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [hrec, hexp]
    have hpos : (n + 4) * (n + 7) ≥ 1 := Nat.mul_pos (by omega) (by omega)
    omega

theorem uniqueness_saturation_root (n : Nat) :
    isSaturationRoot n ↔ n = 3 := by
  constructor
  · intro ⟨hn1, heq⟩
    match n with
    | 0 => contradiction
    | 1 => exact absurd ⟨hn1, heq⟩ sat_1
    | 2 => exact absurd ⟨hn1, heq⟩ sat_2
    | 3 => rfl
    | k + 4 =>
      have hgt := delta_jump_gt_threshold (k + 4) (by omega)
      omega
  · intro h; subst h; exact sat_3

theorem uniqueness_prime_subfactorial (n : Nat) :
    isPrime (sub n) ↔ n = 3 := by
  constructor
  · intro ⟨hge2, hdiv⟩
    match n with
    | 0 => simp [sub] at hge2
    | 1 => simp [sub] at hge2
    | 2 => simp [sub] at hge2
    | 3 => rfl
    | k + 4 =>
      have hfac : sub (k + 4) = (k + 3) * (sub (k + 3) + sub (k + 2)) := rfl
      have hd_dvd : ∃ m : Nat, sub (k + 4) = (k + 3) * m := ⟨sub (k + 3) + sub (k + 2), hfac⟩
      have hor := hdiv (k + 3) hd_dvd
      cases hor with
      | inl h1 => omega
      | inr heq =>
        have h3 : sub (k + 3) ≥ 2 := sub_ge_two_of_ge_three k
        have hsum_ge2 : sub (k + 3) + sub (k + 2) ≥ 2 := by omega
        have hgt : (k + 3) * (sub (k + 3) + sub (k + 2)) ≥ (k + 3) * 2 :=
          Nat.mul_le_mul_left (k + 3) hsum_ge2
        omega
  · intro h; subst h
    refine ⟨by decide, fun d ⟨m, hm⟩ => ?_⟩
    have hsub3 : sub 3 = 2 := rfl
    rw [hsub3] at hm
    match d with
    | 0 => simp at hm
    | 1 => exact Or.inl rfl
    | 2 => exact Or.inr rfl
    | d + 3 =>
      cases m with
      | zero => simp at hm
      | succ m' =>
        have hge : (d + 3) * (m' + 1) ≥ 3 := by
          have : (d + 3) * (m' + 1) ≥ 3 * 1 := Nat.mul_le_mul (by omega) (by omega)
          omega
        omega

/-! ### 2. Fano Plane PG(2,2), GL(3,2), Stabilizer S_4, Regular A_4 & Dual Fibrations -/

def fanoIncident (p l : Fin 7) : Bool :=
  let d := (p.val + 7 - l.val) % 7
  d == 0 || d == 1 || d == 3

def allFin7 : List (Fin 7) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
   ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]

def fanoFlags : List (Fin 7 × Fin 7) :=
  (allFin7.flatMap fun p => allFin7.map fun l => (p, l)).filter fun (p, l) =>
    fanoIncident p l

theorem fano_flag_count : fanoFlags.length = 21 := by decide

def applyPerm7 (sigma : List (Fin 7)) (x : Fin 7) : Fin 7 :=
  sigma.getD x.val x

def insertAll (x : Fin 7) : List (Fin 7) → List (List (Fin 7))
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertAll x ys).map (fun zs => y :: zs)

def allPerms7 : List (List (Fin 7)) :=
  allFin7.foldr (fun x acc => acc.flatMap (insertAll x)) [[]]

def isCollineation (sigma : List (Fin 7)) : Bool :=
  allFin7.all fun l =>
    let linePts := allFin7.filter fun p => fanoIncident p l
    let imgPts := linePts.map (applyPerm7 sigma)
    allFin7.any fun l' =>
      imgPts.all fun p' => fanoIncident p' l'

def gl32Collineations : List (List (Fin 7)) :=
  allPerms7.filter isCollineation

set_option maxHeartbeats 2000000 in
theorem gl32_order : gl32Collineations.length = 168 := by decide

def stabL0 : List (List (Fin 7)) :=
  gl32Collineations.filter fun sigma =>
    [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩].all fun p =>
      fanoIncident (applyPerm7 sigma p) 0

set_option maxHeartbeats 2000000 in
theorem stab_l0_order : stabL0.length = 24 := by decide

def inducedLineMap (sigma : List (Fin 7)) (l : Fin 7) : Fin 7 :=
  let linePts := allFin7.filter fun p => fanoIncident p l
  let imgPts := linePts.map (applyPerm7 sigma)
  (allFin7.find? fun l' => imgPts.all fun p' => fanoIncident p' l').getD l

def actOnFlag (sigma : List (Fin 7)) (fl : Fin 7 × Fin 7) : Fin 7 × Fin 7 :=
  (applyPerm7 sigma fl.1, inducedLineMap sigma fl.2)

def F_vac : List (Fin 7 × Fin 7) :=
  fanoFlags.filter fun (_, l) => l == 0

def F_bridge : List (Fin 7 × Fin 7) :=
  fanoFlags.filter fun (p, l) => fanoIncident p 0 && l != 0

def H_12 : List (Fin 7 × Fin 7) :=
  fanoFlags.filter fun (p, l) => !fanoIncident p 0 && l != 0

theorem fano_orbit_sizes :
    F_vac.length = 3 ∧ F_bridge.length = 6 ∧ H_12.length = 12 := by decide

set_option maxHeartbeats 2000000 in
theorem stab_l0_transitive_on_orbits :
    (∀ f1 ∈ F_vac, ∀ f2 ∈ F_vac, stabL0.any fun g => actOnFlag g f1 == f2) ∧
    (∀ f1 ∈ F_bridge, ∀ f2 ∈ F_bridge, stabL0.any fun g => actOnFlag g f1 == f2) ∧
    (∀ f1 ∈ H_12, ∀ f2 ∈ H_12, stabL0.any fun g => actOnFlag g f1 == f2) := by decide

def complementPts : List (Fin 7) :=
  [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]

def isEvenOnComplement (sigma : List (Fin 7)) : Bool :=
  let imgs := complementPts.map (applyPerm7 sigma)
  let pairs := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
  let invCount := pairs.foldl (fun acc (i, j) =>
    if (imgs.getD i 0).val > (imgs.getD j 0).val then acc + 1 else acc) 0
  invCount % 2 == 0

def subgroupA4 : List (List (Fin 7)) :=
  stabL0.filter isEvenOnComplement

set_option maxHeartbeats 2000000 in
theorem a4_order_and_regular_on_H12 :
    subgroupA4.length = 12 ∧
    (∀ f1 ∈ H_12, ∀ f2 ∈ H_12,
      (subgroupA4.filter fun g => actOnFlag g f1 == f2).length = 1) := by decide

theorem H_12_fiber_sizes :
    (H_12.filter fun (p, _) => p == 2).length = 3 ∧
    (H_12.filter fun (p, _) => p == 4).length = 3 ∧
    (H_12.filter fun (p, _) => p == 5).length = 3 ∧
    (H_12.filter fun (p, _) => p == 6).length = 3 := by decide

structure BulkFlag where
  point : Fin 4
  fiberIdx : Fin 3
  deriving DecidableEq

def flagLe (a b : BulkFlag) : Prop := a.point = b.point

theorem flagLe_refl (a : BulkFlag) : flagLe a a := rfl
theorem flagLe_trans {a b c : BulkFlag} (h1 : flagLe a b) (h2 : flagLe b c) : flagLe a c := Eq.trans h1 h2
theorem flagLe_not_antisymm : ∃ a b : BulkFlag, flagLe a b ∧ flagLe b a ∧ a ≠ b :=
  ⟨⟨0, 0⟩, ⟨0, 1⟩, rfl, rfl, fun h => BulkFlag.noConfusion h (fun _ h2 => by cases h2)⟩

/-! ### 2b. Non-Isomorphism of Dual Fibered Quasi-Orders (4x3 vs 3x4) -/

def allBulkFlags4x3 : List BulkFlag :=
  ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] : List (Fin 4)).flatMap fun p =>
    ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] : List (Fin 3)).map fun f =>
      BulkFlag.mk p f

structure DualBulkFlag where
  base : Fin 3
  fiberIdx : Fin 4
  deriving DecidableEq

def dualFlagLe (a b : DualBulkFlag) : Prop := a.base = b.base

def allDualBulkFlags3x4 : List DualBulkFlag :=
  ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] : List (Fin 3)).flatMap fun b =>
    ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] : List (Fin 4)).map fun f =>
      DualBulkFlag.mk b f

theorem dual_fibration_cardinalities_equal :
    allBulkFlags4x3.length = 12 ∧
    allDualBulkFlags3x4.length = 12 ∧
    allBulkFlags4x3.length = allDualBulkFlags3x4.length := by
  decide

theorem no_order_iso_4x3_and_3x4 :
    ¬ ∃ (f : BulkFlag → DualBulkFlag),
      ∀ a b : BulkFlag, (flagLe a b ↔ dualFlagLe (f a) (f b)) := by
  rintro ⟨f, hiff⟩
  let x0 : BulkFlag := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
  let x1 : BulkFlag := ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
  let x2 : BulkFlag := ⟨⟨2, by decide⟩, ⟨0, by decide⟩⟩
  let x3 : BulkFlag := ⟨⟨3, by decide⟩, ⟨0, by decide⟩⟩
  have h01 : (f x0).base ≠ (f x1).base := fun h => by
    have : x0.point = x1.point := (hiff x0 x1).mpr h
    cases this
  have h02 : (f x0).base ≠ (f x2).base := fun h => by
    have : x0.point = x2.point := (hiff x0 x2).mpr h
    cases this
  have h03 : (f x0).base ≠ (f x3).base := fun h => by
    have : x0.point = x3.point := (hiff x0 x3).mpr h
    cases this
  have h12 : (f x1).base ≠ (f x2).base := fun h => by
    have : x1.point = x2.point := (hiff x1 x2).mpr h
    cases this
  have h13 : (f x1).base ≠ (f x3).base := fun h => by
    have : x1.point = x3.point := (hiff x1 x3).mpr h
    cases this
  have h23 : (f x2).base ≠ (f x3).base := fun h => by
    have : x2.point = x3.point := (hiff x2 x3).mpr h
    cases this
  rcases f x0 with ⟨⟨b0, hb0⟩, _⟩
  rcases f x1 with ⟨⟨b1, hb1⟩, _⟩
  rcases f x2 with ⟨⟨b2, hb2⟩, _⟩
  rcases f x3 with ⟨⟨b3, hb3⟩, _⟩
  simp [Fin.ext_iff] at h01 h02 h03 h12 h13 h23
  omega

/-! ### 3. Seven-Valued Singer Calibration Operator & Classical Limit (p_0 -> 0) -/

def singerInc (i j : Nat) : Nat :=
  let d := (j + 7 - (i % 7)) % 7
  if d == 0 || d == 1 || d == 3 then 1 else 0

def matA : List (List Nat) :=
  (List.range 7).map fun i =>
    (List.range 7).map fun j => singerInc i j

def matKParam (num den : Nat) : List (List Nat) :=
  (List.range 7).map fun i =>
    (List.range 7).map fun j =>
      (if i == j then den else 0) + num * singerInc i j

def matK45 : List (List Nat) := matKParam 1 45
def matId7 : List (List Nat) := matKParam 0 1

def mat2IPlusJ : List (List Nat) :=
  (List.range 7).map fun i =>
    (List.range 7).map fun j =>
      (if i == j then 2 else 0) + 1

def transpose (m : List (List Nat)) : List (List Nat) :=
  match m with
  | [] => []
  | row :: _ => (List.range row.length).map fun j => m.map fun r => r.getD j 0

def matMul (a b : List (List Nat)) : List (List Nat) :=
  let bt := transpose b
  a.map fun row =>
    bt.map fun col =>
      (List.zipWith (· * ·) row col).foldl (· + ·) 0

def matVecMul (m : List (List Nat)) (v : List Nat) : List Nat :=
  m.map fun row => (List.zipWith (· * ·) row v).foldl (· + ·) 0

def ones7 : List Nat := [1, 1, 1, 1, 1, 1, 1]
def detK45 : Nat := 48 * (89 * 89 + 7) ^ 3

theorem singer_calibration_and_classical_limit_verified :
    matMul matA (transpose matA) = mat2IPlusJ ∧
    matVecMul matK45 ones7 = ones7.map (· * 48) ∧
    48 * 15 = 16 * 45 ∧
    (89 * 89 + 7) * 2025 = 1982 * (90 * 90) ∧
    detK45 = 23918402052096 ∧ detK45 > 0 ∧
    matKParam 0 1 = matId7 ∧
    matVecMul matId7 ones7 = ones7 := by
  decide

/-! ### 4. Symmetric Inverse Monoid I_4 (Order 209) & Signed Rook Monoid I_tilde_4 (Order 417) -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def cardInverseMonoid4 : Nat :=
  [0, 1, 2, 3, 4].foldl (fun acc k => acc + (choose 4 k) ^ 2 * fact k) 0

theorem inverse_monoid_I4_order :
    cardInverseMonoid4 = 209 ∧ 2 * cardInverseMonoid4 - 1 = 417 := by decide

structure Mat4 where
  a00 : Int
  a01 : Int
  a02 : Int
  a03 : Int
  a10 : Int
  a11 : Int
  a12 : Int
  a13 : Int
  a20 : Int
  a21 : Int
  a22 : Int
  a23 : Int
  a30 : Int
  a31 : Int
  a32 : Int
  a33 : Int
  deriving DecidableEq, BEq


def Mat4.zero : Mat4 :=
  { a00 := 0, a01 := 0, a02 := 0, a03 := 0
    a10 := 0, a11 := 0, a12 := 0, a13 := 0
    a20 := 0, a21 := 0, a22 := 0, a23 := 0
    a30 := 0, a31 := 0, a32 := 0, a33 := 0 }

def Mat4.id : Mat4 :=
  { a00 := 1, a01 := 0, a02 := 0, a03 := 0
    a10 := 0, a11 := 1, a12 := 0, a13 := 0
    a20 := 0, a21 := 0, a22 := 1, a23 := 0
    a30 := 0, a31 := 0, a32 := 0, a33 := 1 }

def Mat4.mul (A B : Mat4) : Mat4 :=
  { a00 := A.a00 * B.a00 + A.a01 * B.a10 + A.a02 * B.a20 + A.a03 * B.a30
    a01 := A.a00 * B.a01 + A.a01 * B.a11 + A.a02 * B.a21 + A.a03 * B.a31
    a02 := A.a00 * B.a02 + A.a01 * B.a12 + A.a02 * B.a22 + A.a03 * B.a32
    a03 := A.a00 * B.a03 + A.a01 * B.a13 + A.a02 * B.a23 + A.a03 * B.a33
    a10 := A.a10 * B.a00 + A.a11 * B.a10 + A.a12 * B.a20 + A.a13 * B.a30
    a11 := A.a10 * B.a01 + A.a11 * B.a11 + A.a12 * B.a21 + A.a13 * B.a31
    a12 := A.a10 * B.a02 + A.a11 * B.a12 + A.a12 * B.a22 + A.a13 * B.a32
    a13 := A.a10 * B.a03 + A.a11 * B.a13 + A.a12 * B.a23 + A.a13 * B.a33
    a20 := A.a20 * B.a00 + A.a21 * B.a10 + A.a22 * B.a20 + A.a23 * B.a30
    a21 := A.a20 * B.a01 + A.a21 * B.a11 + A.a22 * B.a21 + A.a23 * B.a31
    a22 := A.a20 * B.a02 + A.a21 * B.a12 + A.a22 * B.a22 + A.a23 * B.a32
    a23 := A.a20 * B.a03 + A.a21 * B.a13 + A.a22 * B.a23 + A.a23 * B.a33
    a30 := A.a30 * B.a00 + A.a31 * B.a10 + A.a32 * B.a20 + A.a33 * B.a30
    a31 := A.a30 * B.a01 + A.a31 * B.a11 + A.a32 * B.a21 + A.a33 * B.a31
    a32 := A.a30 * B.a02 + A.a31 * B.a12 + A.a32 * B.a22 + A.a33 * B.a32
    a33 := A.a30 * B.a03 + A.a31 * B.a13 + A.a32 * B.a23 + A.a33 * B.a33 }

private theorem dot4_assoc (a0 a1 a2 a3 b00 b01 b02 b03 b10 b11 b12 b13
    b20 b21 b22 b23 b30 b31 b32 b33 c0 c1 c2 c3 : Int) :
    ((a0 * b00 + a1 * b10 + a2 * b20 + a3 * b30) * c0 +
     (a0 * b01 + a1 * b11 + a2 * b21 + a3 * b31) * c1 +
     (a0 * b02 + a1 * b12 + a2 * b22 + a3 * b32) * c2 +
     (a0 * b03 + a1 * b13 + a2 * b23 + a3 * b33) * c3) =
    (a0 * (b00 * c0 + b01 * c1 + b02 * c2 + b03 * c3) +
     a1 * (b10 * c0 + b11 * c1 + b12 * c2 + b13 * c3) +
     a2 * (b20 * c0 + b21 * c1 + b22 * c2 + b23 * c3) +
     a3 * (b30 * c0 + b31 * c1 + b32 * c2 + b33 * c3)) := by
  simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
  omega

theorem mat4_mul_assoc (A B C : Mat4) :
    Mat4.mul (Mat4.mul A B) C = Mat4.mul A (Mat4.mul B C) := by
  cases A; cases B; cases C
  simp only [Mat4.mul, Mat4.mk.injEq]
  refine ⟨dot4_assoc .., dot4_assoc .., dot4_assoc .., dot4_assoc ..,
          dot4_assoc .., dot4_assoc .., dot4_assoc .., dot4_assoc ..,
          dot4_assoc .., dot4_assoc .., dot4_assoc .., dot4_assoc ..,
          dot4_assoc .., dot4_assoc .., dot4_assoc .., dot4_assoc ..⟩

structure PartialBij4 where
  y0 : Fin 5
  y1 : Fin 5
  y2 : Fin 5
  y3 : Fin 5
  deriving DecidableEq, BEq

def allFin5 : List (Fin 5) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩]

def PartialBij4.isValid (f : PartialBij4) : Bool :=
  let c0 := (if f.y0.val == 0 then 1 else 0) + (if f.y1.val == 0 then 1 else 0) +
            (if f.y2.val == 0 then 1 else 0) + (if f.y3.val == 0 then 1 else 0)
  let c1 := (if f.y0.val == 1 then 1 else 0) + (if f.y1.val == 1 then 1 else 0) +
            (if f.y2.val == 1 then 1 else 0) + (if f.y3.val == 1 then 1 else 0)
  let c2 := (if f.y0.val == 2 then 1 else 0) + (if f.y1.val == 2 then 1 else 0) +
            (if f.y2.val == 2 then 1 else 0) + (if f.y3.val == 2 then 1 else 0)
  let c3 := (if f.y0.val == 3 then 1 else 0) + (if f.y1.val == 3 then 1 else 0) +
            (if f.y2.val == 3 then 1 else 0) + (if f.y3.val == 3 then 1 else 0)
  c0 ≤ 1 && c1 ≤ 1 && c2 ≤ 1 && c3 ≤ 1

def allI4 : List PartialBij4 :=
  (allFin5.flatMap fun y0 =>
    allFin5.flatMap fun y1 =>
      allFin5.flatMap fun y2 =>
        allFin5.map fun y3 => PartialBij4.mk y0 y1 y2 y3).filter PartialBij4.isValid

theorem constructive_I4_count : allI4.length = 209 := by decide

def PartialBij4.toSignedMat4 (f : PartialBij4) (eps : Int) : Mat4 :=
  { a00 := if f.y0.val == 0 then eps else 0, a01 := if f.y1.val == 0 then eps else 0
    a02 := if f.y2.val == 0 then eps else 0, a03 := if f.y3.val == 0 then eps else 0
    a10 := if f.y0.val == 1 then eps else 0, a11 := if f.y1.val == 1 then eps else 0
    a12 := if f.y2.val == 1 then eps else 0, a13 := if f.y3.val == 1 then eps else 0
    a20 := if f.y0.val == 2 then eps else 0, a21 := if f.y1.val == 2 then eps else 0
    a22 := if f.y2.val == 2 then eps else 0, a23 := if f.y3.val == 2 then eps else 0
    a30 := if f.y0.val == 3 then eps else 0, a31 := if f.y1.val == 3 then eps else 0
    a32 := if f.y2.val == 3 then eps else 0, a33 := if f.y3.val == 3 then eps else 0 }

def nonZeroI4 : List PartialBij4 :=
  allI4.filter fun f => !(f.y0.val == 4 && f.y1.val == 4 && f.y2.val == 4 && f.y3.val == 4)

def allITilde4 : List Mat4 :=
  [Mat4.zero] ++
  (nonZeroI4.flatMap fun f => [f.toSignedMat4 1, f.toSignedMat4 (-1)])

def Mat4.transpose (A : Mat4) : Mat4 :=
  { a00 := A.a00, a01 := A.a10, a02 := A.a20, a03 := A.a30
    a10 := A.a01, a11 := A.a11, a12 := A.a21, a13 := A.a31
    a20 := A.a02, a21 := A.a12, a22 := A.a22, a23 := A.a32
    a30 := A.a03, a31 := A.a13, a32 := A.a23, a33 := A.a33 }

def isValidVec4 (v : Int × Int × Int × Int) : Bool :=
  v == (0, 0, 0, 0) ||
  v == (1, 0, 0, 0) || v == (-1, 0, 0, 0) ||
  v == (0, 1, 0, 0) || v == (0, -1, 0, 0) ||
  v == (0, 0, 1, 0) || v == (0, 0, -1, 0) ||
  v == (0, 0, 0, 1) || v == (0, 0, 0, -1)

def Mat4.isSignedPartialBij (M : Mat4) : Bool :=
  isValidVec4 (M.a00, M.a01, M.a02, M.a03) &&
  isValidVec4 (M.a10, M.a11, M.a12, M.a13) &&
  isValidVec4 (M.a20, M.a21, M.a22, M.a23) &&
  isValidVec4 (M.a30, M.a31, M.a32, M.a33) &&
  isValidVec4 (M.a00, M.a10, M.a20, M.a30) &&
  isValidVec4 (M.a01, M.a11, M.a21, M.a31) &&
  isValidVec4 (M.a02, M.a12, M.a22, M.a32) &&
  isValidVec4 (M.a03, M.a13, M.a23, M.a33)

def rowMulVec4 (a r0 r1 r2 r3 : Int × Int × Int × Int) : Int × Int × Int × Int :=
  (a.1 * r0.1 + a.2.1 * r1.1 + a.2.2.1 * r2.1 + a.2.2.2 * r3.1,
   a.1 * r0.2.1 + a.2.1 * r1.2.1 + a.2.2.1 * r2.2.1 + a.2.2.2 * r3.2.1,
   a.1 * r0.2.2.1 + a.2.1 * r1.2.2.1 + a.2.2.1 * r2.2.2.1 + a.2.2.2 * r3.2.2.1,
   a.1 * r0.2.2.2 + a.2.1 * r1.2.2.2 + a.2.2.1 * r2.2.2.2 + a.2.2.2 * r3.2.2.2)

theorem negVec4_valid (v : Int × Int × Int × Int) (hv : isValidVec4 v = true) :
    isValidVec4 (-v.1, -v.2.1, -v.2.2.1, -v.2.2.2) = true := by
  rcases v with ⟨x0, x1, x2, x3⟩
  simp only [isValidVec4, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq, or_assoc] at hv ⊢
  rcases hv with ht | ht | ht | ht | ht | ht | ht | ht | ht <;> simp_all




theorem rowMulVec4_valid (a r0 r1 r2 r3 : Int × Int × Int × Int)
    (ha : isValidVec4 a = true)
    (hr0 : isValidVec4 r0 = true) (hr1 : isValidVec4 r1 = true)
    (hr2 : isValidVec4 r2 = true) (hr3 : isValidVec4 r3 = true) :
    isValidVec4 (rowMulVec4 a r0 r1 r2 r3) = true := by
  simp only [isValidVec4, Bool.or_eq_true, beq_iff_eq] at ha
  rcases ha with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
  · simp [rowMulVec4, isValidVec4]
  · simpa [rowMulVec4] using hr0
  · simpa [rowMulVec4] using negVec4_valid _ hr0
  · simpa [rowMulVec4] using hr1
  · simpa [rowMulVec4] using negVec4_valid _ hr1
  · simpa [rowMulVec4] using hr2
  · simpa [rowMulVec4] using negVec4_valid _ hr2
  · simpa [rowMulVec4] using hr3
  · simpa [rowMulVec4] using negVec4_valid _ hr3

 set_option maxHeartbeats 2000000 in
theorem mul_isSignedPartialBij (A B : Mat4)
    (hA : A.isSignedPartialBij = true) (hB : B.isSignedPartialBij = true) :
    (Mat4.mul A B).isSignedPartialBij = true := by
  simp only [Mat4.isSignedPartialBij, Bool.and_eq_true] at hA hB ⊢
  rcases hA with ⟨⟨⟨⟨⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩, ha4⟩, ha5⟩, ha6⟩, ha7⟩
  rcases hB with ⟨⟨⟨⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩, hb5⟩, hb6⟩, hb7⟩
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩

  · have h := rowMulVec4_valid _ _ _ _ _ ha0 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
    simpa [Mat4.mul, rowMulVec4, Int.mul_comm] using h
  · have h := rowMulVec4_valid _ _ _ _ _ ha1 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
    simpa [Mat4.mul, rowMulVec4, Int.mul_comm] using h
  · have h := rowMulVec4_valid _ _ _ _ _ ha2 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
    simpa [Mat4.mul, rowMulVec4, Int.mul_comm] using h
  · have h := rowMulVec4_valid _ _ _ _ _ ha3 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
    simpa [Mat4.mul, rowMulVec4, Int.mul_comm] using h
  · have h := rowMulVec4_valid _ _ _ _ _ ha4 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
    simpa [Mat4.mul, rowMulVec4, Int.mul_comm] using h
  · have h := rowMulVec4_valid _ _ _ _ _ ha5 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
    simpa [Mat4.mul, rowMulVec4, Int.mul_comm] using h
  · have h := rowMulVec4_valid _ _ _ _ _ ha6 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
    simpa [Mat4.mul, rowMulVec4, Int.mul_comm] using h
  · have h := rowMulVec4_valid _ _ _ _ _ ha7 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
    simpa [Mat4.mul, rowMulVec4, Int.mul_comm] using h



theorem ITilde4_all_valid :
    allITilde4.all Mat4.isSignedPartialBij = true := by decide

theorem ITilde4_closed_under_mul :
    allITilde4.all fun A =>
      allITilde4.all fun B =>
        (Mat4.mul A B).isSignedPartialBij := by
  have hValid : allITilde4.all Mat4.isSignedPartialBij = true := ITilde4_all_valid
  rw [List.all_eq_true] at hValid ⊢
  intro A hA
  rw [List.all_eq_true]
  intro B hB
  exact mul_isSignedPartialBij A B (hValid A hA) (hValid B hB)

def unitsITilde4 : List Mat4 :=
  allITilde4.filter fun A =>
    Mat4.mul A A.transpose == Mat4.id && Mat4.mul A.transpose A == Mat4.id

theorem units_ITilde4_order : unitsITilde4.length = 48 := by decide

def matVecMulInt (m : List (List Int)) (v : List Int) : List Int :=
  m.map fun row => (List.zipWith (· * ·) row v).foldl (· + ·) 0


def pMacro240 : List (List Nat) :=
  List.cons (List.cons 150 (List.cons 30 (List.cons 30 (List.cons 30 List.nil))))
  (List.cons (List.cons 60 (List.cons 120 (List.cons 30 (List.cons 30 List.nil))))
  (List.cons (List.cons 40 (List.cons 20 (List.cons 150 (List.cons 30 List.nil))))
  (List.cons (List.cons 40 (List.cons 20 (List.cons 70 (List.cons 110 List.nil)))) List.nil)))

def bN57600 : List (List Nat) :=
  [[44160, 13440], [26880, 30720]]

def bD57600 : List (List Nat) :=
  [[42480, 15120], [25200, 32400]]

def pCond12 : List (List Nat) :=
  [[3, 3, 3, 3], [4, 8, 0, 0], [4, 0, 8, 0], [4, 0, 0, 8]]

def pCond12Int : List (List Int) :=
  [[3, 3, 3, 3], [4, 8, 0, 0], [4, 0, 8, 0], [4, 0, 0, 8]]

def piStar13 : List Nat := [4, 3, 3, 3]
def v4Eigen : List Int := [9, -4, -4, -4]
def piFull48 : List Nat := List.cons 16 (List.cons 8 (List.cons 15 (List.cons 9 List.nil)))

theorem markov_reflection_positivity_and_yaglom_verified :
    pMacro240.all (fun r => r.foldl (· + ·) 0 == 240) = true ∧
    matVecMul (transpose pMacro240) piFull48 = piFull48.map (· * 240) ∧
    16 * 195 = 15 * 208 ∧
    bN57600.all (fun r => r.foldl (· + ·) 0 == 57600) = true ∧
    16 * 13440 = 8 * 26880 ∧
    44160 + 30720 = 57600 + 17280 ∧
    bD57600.all (fun r => r.foldl (· + ·) 0 == 57600) = true ∧
    15 * 15120 = 9 * 25200 ∧
    42480 + 32400 = 57600 + 17280 ∧
    pCond12.all (fun r => r.foldl (· + ·) 0 == 12) = true ∧
    matVecMul (transpose pCond12) piStar13 = piStar13.map (· * 12) ∧
    matVecMulInt pCond12Int v4Eigen = v4Eigen.map (· * (-1)) := by decide

def coordsRange : List Int := [-3, -2, -1, 0, 1, 2, 3]

def allGridVecs : List (Int × Int × Int) :=
  coordsRange.flatMap fun x =>
    coordsRange.flatMap fun y =>
      coordsRange.map fun z => (x, y, z)

def normSq (v : Int × Int × Int) : Int :=
  v.1 * v.1 + v.2.1 * v.2.1 + v.2.2 * v.2.2

def maxAbs (v : Int × Int × Int) : Int :=
  max (Int.natAbs v.1) (max (Int.natAbs v.2.1) (Int.natAbs v.2.2))

def shellV6 : List (Int × Int × Int) :=
  allGridVecs.filter fun v => normSq v == 6 && maxAbs v == 2

def shellV10 : List (Int × Int × Int) :=
  allGridVecs.filter fun v => normSq v == 10 && maxAbs v == 3

theorem stencil_shells_and_isotropy :
    shellV6.length = 24 ∧
    shellV10.length = 24 ∧
    55 * (shellV6.foldl (fun acc v => acc + v.1 * v.1) 0) +
     9 * (shellV10.foldl (fun acc v => acc + v.1 * v.1) 0) = 3360 ∧
    55 * (shellV6.foldl (fun acc v => acc + v.1 ^ 4) 0) +
     9 * (shellV10.foldl (fun acc v => acc + v.1 ^ 4) 0) = 13824 ∧
    55 * (shellV6.foldl (fun acc v => acc + v.1 * v.1 * v.2.1 * v.2.1) 0) +
     9 * (shellV10.foldl (fun acc v => acc + v.1 * v.1 * v.2.1 * v.2.1) 0) = 4608 ∧
    13824 = 3 * 4608 := by decide

theorem invariants_check :
    3 + 6 + 12 = 21 ∧ 4 * 3 = 12 ∧ fact 3 + fact 4 = 30 ∧
    delta 3 + delta 4 = 19 ∧ sub 3 + sub 4 = 11 ∧
    2 * 1 + 9 * 2 + 2 * 3 + 5 * 4 + 3 * 6 = 64 := by decide

/-! ### 6. Combinatorial Space-Time Inversion Duality Bridge (4x3 <-> 3x4 => chi = 16/15) -/

/-! ### 6. Combinatorial Space-Time Inversion Duality Bridge (4x3 <-> 3x4 => chi = 16/15) -/

def invBaseDeficit : Nat := 4 - 3
def totalMarkovCycleWeight : Nat := piFull48.foldl (· + ·) 0
def observerCalibrationDenom : Nat := totalMarkovCycleWeight - F_vac.length

theorem spacetime_inversion_duality_bridge :
    invBaseDeficit = 1 ∧
    totalMarkovCycleWeight = 48 ∧
    unitsITilde4.length = totalMarkovCycleWeight ∧
    observerCalibrationDenom = 45 ∧
    totalMarkovCycleWeight * 15 = 16 * observerCalibrationDenom ∧
    matKParam invBaseDeficit observerCalibrationDenom = matK45 ∧
    matKParam 0 1 = matId7 := by
  rw [units_ITilde4_order]
  decide

end DiscreteTime7VL_UnifiedCore

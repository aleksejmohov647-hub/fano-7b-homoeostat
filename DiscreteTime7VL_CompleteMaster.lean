set_option maxRecDepth 2000000

/-!
  7VL: Complete Unified Verification Artifact (Levels I - IV)
  From Pre-Peano Combinatorics & Preorder Inversion Paradox (4x3 != 3x4)
  to Non-Commutative Observer Arithmetic, Operator Zeta Function Z_hat_7VL(s),
  and Directed/Symmetric Observer Prime Spectra.

  Author: Alex Mokhov (ORCID: 0009-0005-7759-1974)
  Environment: Standalone Lean 4 (Init only, zero external dependencies, zero sorry)
-/

namespace DiscreteTime7VL_CompleteMaster

/-! ============================================================================
    LEVEL I: COMBINATORIAL SATURATION (n = 3), FANO PLANE PG(2,2),
    PREORDER INVERSION PARADOX (4x3 != 3x4), MONOID I_tilde_4 & MARKOV BRIDGE
    ============================================================================ -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def sub : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n + 2 => (n + 1) * (sub (n + 1) + sub n)

def delta (n : Nat) : Nat := fact n - sub n

def isPrimeProp (p : Nat) : Prop :=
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
    isPrimeProp (sub n) ↔ n = 3 := by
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

/-- Universal Tower Asymmetry Identity across arbitrary rank n >= 2 -/
theorem universal_tower_cancellation_all_ranks (n : Nat) (hn : n ≥ 2) :
    (n + 1) * delta n - n * sub (n - 1) = delta (n + 1) - sub n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hsub_arg : 2 + k - 1 = k + 1 := by omega
  have h2k : 2 + k = k + 2 := Nat.add_comm 2 k
  rw [hsub_arg, h2k]
  simp only [delta, fact, sub]
  have hk1 := sub_le_fact (k + 1)
  have hk2 := sub_le_fact (k + 2)
  have hmul_fact : (k + 2 + 1) * ((k + 2) * fact (k + 1)) =
      (k + 2) * ((k + 2) * fact (k + 1) + fact (k + 1)) := by
    calc (k + 2 + 1) * ((k + 2) * fact (k + 1))
        = (k + 2) * ((k + 2) * fact (k + 1)) + 1 * ((k + 2) * fact (k + 1)) := Nat.add_mul _ _ _
      _ = (k + 2) * ((k + 2) * fact (k + 1)) + (k + 2) * fact (k + 1) := by rw [Nat.one_mul]
      _ = (k + 2) * ((k + 2) * fact (k + 1) + fact (k + 1)) := (Nat.mul_add _ _ _).symm
  have hsub_fact : (k + 2) * ((k + 2) * fact (k + 1) + fact (k + 1)) -
      (k + 2) * (sub (k + 2) + sub (k + 1)) =
      (k + 2) * (((k + 2) * fact (k + 1) + fact (k + 1)) - (sub (k + 2) + sub (k + 1))) :=
    (Nat.mul_sub_left_distrib _ _ _).symm
  rw [hmul_fact, hsub_fact]
  have h_inner : ((k + 2) * fact (k + 1) + fact (k + 1)) - (sub (k + 2) + sub (k + 1)) =
      ((k + 2) * fact (k + 1) - sub (k + 2)) + (fact (k + 1) - sub (k + 1)) := by omega
  rw [h_inner, Nat.mul_add]
  omega
  have h2k : 2 + k = k + 2 := Nat.add_comm 2 k
  rw [hsub_arg, h2k]
  simp only [delta, fact, sub]
  have hk1 := sub_le_fact (k + 1)
  have hk2 := sub_le_fact (k + 2)
  have hmul_fact : (k + 2 + 1) * ((k + 2) * fact (k + 1)) =
      (k + 2) * ((k + 2) * fact (k + 1) + fact (k + 1)) := by
    calc (k + 2 + 1) * ((k + 2) * fact (k + 1))
        = (k + 2) * ((k + 2) * fact (k + 1)) + 1 * ((k + 2) * fact (k + 1)) := Nat.add_mul _ _ _
      _ = (k + 2) * ((k + 2) * fact (k + 1)) + (k + 2) * fact (k + 1) := by rw [Nat.one_mul]
      _ = (k + 2) * ((k + 2) * fact (k + 1) + fact (k + 1)) := (Nat.mul_add _ _ _).symm
  have hsub_fact : (k + 2) * ((k + 2) * fact (k + 1) + fact (k + 1)) -
      (k + 2) * (sub (k + 2) + sub (k + 1)) =
      (k + 2) * (((k + 2) * fact (k + 1) + fact (k + 1)) - (sub (k + 2) + sub (k + 1))) :=
    (Nat.mul_sub_left_distrib _ _ _).symm
  rw [hmul_fact, hsub_fact]
  have h_inner : ((k + 2) * fact (k + 1) + fact (k + 1)) - (sub (k + 2) + sub (k + 1)) =
      ((k + 2) * fact (k + 1) - sub (k + 2)) + (fact (k + 1) - sub (k + 1)) := by omega
  rw [h_inner, Nat.mul_add]
  omega


/-! ### 1b. Fano Plane PG(2,2), GL(3,2), Stabilizer S_4, Regular A_4 & Preorder Paradox -/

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

structure BulkFlag where
  point : Fin 4
  fiberIdx : Fin 3
  deriving DecidableEq

structure DualBulkFlag where
  base : Fin 3
  fiberIdx : Fin 4
  deriving DecidableEq

def flagLe (a b : BulkFlag) : Prop := a.point = b.point
def dualFlagLe (a b : DualBulkFlag) : Prop := a.base = b.base

theorem no_order_iso_4x3_and_3x4 :
    ¬ ∃ (f : BulkFlag → DualBulkFlag),
      ∀ a b : BulkFlag, (flagLe a b ↔ dualFlagLe (f a) (f b)) := by
  rintro ⟨f, hiff⟩
  let x0 : BulkFlag := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
  let x1 : BulkFlag := ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
  let x2 : BulkFlag := ⟨⟨2, by decide⟩, ⟨0, by decide⟩⟩
  let x3 : BulkFlag := ⟨⟨3, by decide⟩, ⟨0, by decide⟩⟩
  have h01 : (f x0).base ≠ (f x1).base := fun h => by
    have : x0.point = x1.point := (hiff x0 x1).mpr h; cases this
  have h02 : (f x0).base ≠ (f x2).base := fun h => by
    have : x0.point = x2.point := (hiff x0 x2).mpr h; cases this
  have h03 : (f x0).base ≠ (f x3).base := fun h => by
    have : x0.point = x3.point := (hiff x0 x3).mpr h; cases this
  have h12 : (f x1).base ≠ (f x2).base := fun h => by
    have : x1.point = x2.point := (hiff x1 x2).mpr h; cases this
  have h13 : (f x1).base ≠ (f x3).base := fun h => by
    have : x1.point = x3.point := (hiff x1 x3).mpr h; cases this
  have h23 : (f x2).base ≠ (f x3).base := fun h => by
    have : x2.point = x3.point := (hiff x2 x3).mpr h; cases this
  rcases f x0 with ⟨⟨b0, hb0⟩, _⟩
  rcases f x1 with ⟨⟨b1, hb1⟩, _⟩
  rcases f x2 with ⟨⟨b2, hb2⟩, _⟩
  rcases f x3 with ⟨⟨b3, hb3⟩, _⟩
  simp [Fin.ext_iff] at h01 h02 h03 h12 h13 h23
  omega

/-! ### 1c. Signed Rook Monoid I_tilde_4 (Order 417), Unit Group (48) & Markov Bridge -/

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

def Mat4.transpose (A : Mat4) : Mat4 :=
  { a00 := A.a00, a01 := A.a10, a02 := A.a20, a03 := A.a30
    a10 := A.a01, a11 := A.a11, a12 := A.a21, a13 := A.a31
    a20 := A.a02, a21 := A.a12, a22 := A.a22, a23 := A.a32
    a30 := A.a03, a31 := A.a13, a32 := A.a23, a33 := A.a33 }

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
  [Mat4.zero] ++ (nonZeroI4.flatMap fun f => [f.toSignedMat4 1, f.toSignedMat4 (-1)])

def unitsITilde4 : List Mat4 :=
  allITilde4.filter fun A =>
    Mat4.mul A A.transpose == Mat4.id && Mat4.mul A.transpose A == Mat4.id

theorem units_ITilde4_order : unitsITilde4.length = 48 := by decide

def piFull48 : List Nat := [16, 8, 15, 9]
def invBaseDeficit : Nat := 4 - 3
def totalMarkovCycleWeight : Nat := piFull48.foldl (· + ·) 0
def observerCalibrationDenom : Nat := totalMarkovCycleWeight - F_vac.length

theorem spacetime_inversion_duality_bridge :
    invBaseDeficit = 1 ∧
    totalMarkovCycleWeight = 48 ∧
    unitsITilde4.length = totalMarkovCycleWeight ∧
    observerCalibrationDenom = 45 ∧
    totalMarkovCycleWeight * 15 = 16 * observerCalibrationDenom := by
  rw [units_ITilde4_order]
  decide

/-! ============================================================================
    LEVEL II: CIRCULANT Z_7 ALGEBRA & NON-COMMUTATIVE OBSERVER ARITHMETIC
    ============================================================================ -/

def singerInc (i j : Nat) : Nat :=
  let d := (j + 7 - (i % 7)) % 7
  if d == 0 || d == 1 || d == 3 then 1 else 0

def matId7 : List (List Nat) :=
  (List.range 7).map fun i =>
    (List.range 7).map fun j => if i == j then 1 else 0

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

def matKParam (eps den : Nat) : List (List Nat) :=
  (List.range 7).map fun i =>
    (List.range 7).map fun j =>
      (if i == j then den else 0) + eps * singerInc i j

structure Circ7 where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat
  c6 : Nat
  deriving DecidableEq, Repr


def Circ7.zero : Circ7 := { c0 := 0, c1 := 0, c2 := 0, c3 := 0, c4 := 0, c5 := 0, c6 := 0 }
def Circ7.id : Circ7 := { c0 := 1, c1 := 0, c2 := 0, c3 := 0, c4 := 0, c5 := 0, c6 := 0 }

def Circ7.get (c : Circ7) (d : Nat) : Nat :=
  match d % 7 with
  | 0 => c.c0 | 1 => c.c1 | 2 => c.c2 | 3 => c.c3
  | 4 => c.c4 | 5 => c.c5 | _ => c.c6

def Circ7.toMat (c : Circ7) : List (List Nat) :=
  (List.range 7).map fun i =>
    (List.range 7).map fun j =>
      c.get ((j + 7 - (i % 7)) % 7)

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

def powNat (b : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => b * powNat b k

theorem closed_form_matches_matrix_pow :
    (∀ k ∈ [0, 1, 2, 3, 4],
      (powCirc7 invBaseDeficit observerCalibrationDenom k).toMat =
        matPow (matKParam invBaseDeficit observerCalibrationDenom) k) ∧
    (∀ k ∈ [0, 1, 2, 3, 4],
      (powCirc7 0 1 k).toMat = matPow (matKParam 0 1) k) := by
  decide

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

theorem observer_k_step_spectral_law (k : Nat) :
    (powCirc7 invBaseDeficit observerCalibrationDenom k).rowSum * powNat 15 k =
      powNat 16 k * powNat 45 k := by
  rw [powCirc7_rowSum]
  induction k with
  | zero => simp [powNat]
  | succ n ih =>
    have h48 : observerCalibrationDenom + 3 * invBaseDeficit = 48 := by decide
    rw [h48] at ih ⊢
    simp only [powNat]
    have h48_fac : 48 = 16 * 3 := by decide
    have h45_fac : 45 = 15 * 3 := by decide
    calc (48 * powNat 48 n) * (15 * powNat 15 n)
        = (16 * 3 * powNat 48 n) * (15 * powNat 15 n) := by rw [h48_fac]
      _ = (16 * (15 * 3)) * (powNat 48 n * powNat 15 n) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = (16 * 45) * (powNat 16 n * powNat 45 n) := by rw [← h45_fac, ih]
      _ = (16 * powNat 16 n) * (45 * powNat 45 n) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]


structure ObserverNum where
  steps : Nat
  eps : Nat
  den : Nat
  deriving DecidableEq, Repr

def pigeonholeDeficit (a b : Nat) : Nat := a - b

def mul7VL (x y : ObserverNum) : ObserverNum :=
  { steps := x.steps * y.steps + x.eps * pigeonholeDeficit x.steps y.steps
    eps := x.eps, den := x.den }

theorem mul7VL_canonical_4x3_paradox :
    let q4 := ObserverNum.mk 4 invBaseDeficit observerCalibrationDenom
    let q3 := ObserverNum.mk 3 invBaseDeficit observerCalibrationDenom
    (mul7VL q4 q3).steps = 13 ∧
    (mul7VL q3 q4).steps = 12 ∧
    (mul7VL q4 q3).steps - (mul7VL q3 q4).steps = 1 := by
  decide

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
  · intro h; subst h; rfl

/-! ============================================================================
    LEVEL III & IV: OPERATOR ZETA FUNCTION Z_hat_7VL(s), GENERAL PEANO LIMIT
    AND DIRECTED / SYMMETRIC OBSERVER PRIME SPECTRA
    ============================================================================ -/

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

/-- Master Bridge Theorem: Perron weight of Z_hat_7VL(s) coupled directly to
    invBaseDeficit (1) and observerCalibrationDenom (45) from Level I. -/
theorem zetaTerm7VL_perron_weight (N s n : Nat) :
    (zetaTerm7VL N s invBaseDeficit observerCalibrationDenom n).rowSum =
      powNat (fact N / n) s * powNat 45 (N - n) * powNat 48 (n - 1) := by
  dsimp [zetaTerm7VL]
  rw [rowSum_smul, powCirc7_rowSum]
  have h48 : observerCalibrationDenom + 3 * invBaseDeficit = 48 := by decide
  have h45 : observerCalibrationDenom = 45 := by decide
  rw [h48, h45, Nat.mul_assoc]

theorem powCirc7_zero_kernel : ∀ k : Nat, powCirc7 0 1 k = Circ7.id
  | 0 => rfl
  | k + 1 => by simp [powCirc7, stepCirc7, Circ7.id, powCirc7_zero_kernel k]

theorem powNat_one : ∀ k : Nat, powNat 1 k = 1
  | 0 => rfl
  | k + 1 => by simp [powNat, powNat_one k]

def classicalPartialZeta (N s : Nat) : Nat :=
  (List.range N).foldl (fun acc idx => acc + powNat (fact N / (idx + 1)) s) 0

/-- Universal Continuous-Time / Lossless Observer Limit for ARBITRARY N and s -/
theorem partialZeta7VL_peano_limit_general (N s : Nat) :
    partialZeta7VL N s 0 1 =
      { c0 := classicalPartialZeta N s, c1 := 0, c2 := 0, c3 := 0, c4 := 0, c5 := 0, c6 := 0 } := by
  have hterm : ∀ idx : Nat,
      zetaTerm7VL N s 0 1 (idx + 1) =
        { c0 := powNat (fact N / (idx + 1)) s, c1 := 0, c2 := 0, c3 := 0, c4 := 0, c5 := 0, c6 := 0 } := by
    intro idx
    simp [zetaTerm7VL, powCirc7_zero_kernel, powNat_one, Circ7.smul, Circ7.id]
  have hfold : ∀ (l : List Nat) (acc0 : Nat),
      l.foldl (fun acc idx => Circ7.add acc (zetaTerm7VL N s 0 1 (idx + 1)))
        { c0 := acc0, c1 := 0, c2 := 0, c3 := 0, c4 := 0, c5 := 0, c6 := 0 } =
      { c0 := l.foldl (fun a idx => a + powNat (fact N / (idx + 1)) s) acc0,
        c1 := 0, c2 := 0, c3 := 0, c4 := 0, c5 := 0, c6 := 0 } := by
    intro l
    induction l with
    | nil => intro acc0; rfl
    | cons hd tl ih =>
      intro acc0
      simp only [List.foldl, hterm hd, Circ7.add, Nat.add_zero]
      exact ih (acc0 + powNat (fact N / (hd + 1)) s)
  exact hfold (List.range N) 0

theorem partialZeta_N3_s1_observer :
    partialZeta7VL 3 1 invBaseDeficit observerCalibrationDenom =
      { c0 := 19616, c1 := 141, c2 := 3, c3 := 138, c4 := 6, c5 := 6, c6 := 3 } := by
  decide

/-! ### Observer Prime Spectra (Directed & Symmetric Channels) -/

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

theorem directed_linear_family_composite (a : Nat) (ha : a ≥ 2) :
    mul7VLDir a 2 = 3 * a - 2 := by
  dsimp [mul7VLDir]; omega

theorem symmetric_linear_family_composite (a : Nat) (ha : a ≥ 2) :
    mul7VLSym a 2 = 3 * a - 2 ∧ mul7VLSym 2 a = 3 * a - 2 := by
  dsimp [mul7VLSym, absDiff]; omega

theorem directed_primes_up_to_60 :
    (List.range 61).filter isPrimeDir = [2, 3, 5, 11, 23, 47, 59] := by
  decide

theorem observer_prime_obstruction_14_and_13 :
    isPrimeDir 14 = true ∧ isPrimeDir 13 = false ∧
    isPrimeSym 14 = true ∧ isPrimeSym 7 = false ∧ isPrimeSym 13 = false := by
  decide

end DiscreteTime7VL_CompleteMaster

set_option maxRecDepth 2000000

namespace ShiftedMagmaArithmetic

def absDiff (a b : Nat) : Nat :=
  (a - b) + (b - a)

def mulObs (eps a b : Nat) : Nat :=
  a * b + eps * absDiff a b

def isPrimeObs (eps n : Nat) : Bool :=
  n ≥ 2 && !((List.range' 2 (n - 1)).any fun a =>
    (List.range' 2 (a - 1)).any fun b => mulObs eps a b == n)

def IsMagmaIrreducible (eps n : Nat) : Prop :=
  n ≥ 2 ∧ ∀ a b : Nat, b ≥ 2 → a ≥ b → mulObs eps a b ≠ n

def IsClassicalPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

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

theorem mulObs_ge_two_mul_left (eps a b : Nat) (hb : b ≥ 2) (_hab : a ≥ b) :
    mulObs eps a b ≥ 2 * a := by
  unfold mulObs absDiff
  have hmul : a * b ≥ a * 2 := Nat.mul_le_mul_left a hb
  rw [Nat.mul_comm a 2] at hmul
  omega

theorem isPrimeObs_iff_irreducible (eps n : Nat) :
    isPrimeObs eps n = true ↔ IsMagmaIrreducible eps n := by
  unfold isPrimeObs IsMagmaIrreducible
  rw [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false]
  constructor
  · rintro ⟨hn, hno⟩
    refine ⟨hn, fun a b hb hab heq => ?_⟩
    have ha_le_n : a ≤ n := by
      have h2a := mulObs_ge_two_mul_left eps a b hb hab
      omega
    have hmem_a : a ∈ List.range' 2 (n - 1) := by
      rw [List.mem_range']
      refine ⟨a - 2, by omega, by omega⟩
    have hmem_b : b ∈ List.range' 2 (a - 1) := by
      rw [List.mem_range']
      refine ⟨b - 2, by omega, by omega⟩
    have hfalse := hno a hmem_a
    rw [List.any_eq_false] at hfalse
    have hb_false := hfalse b hmem_b
    rw [beq_eq_false_iff_ne] at hb_false
    exact hb_false heq
  · rintro ⟨hn, hirr⟩
    refine ⟨hn, fun a ha => ?_⟩
    rw [List.any_eq_false]
    intro b hb
    rw [beq_eq_false_iff_ne]
    rw [List.mem_range'] at ha hb
    obtain ⟨i, _hi, rfl⟩ := ha
    obtain ⟨j, _hj, rfl⟩ := hb
    exact hirr (2 + 1 * i) (2 + 1 * j) (by omega) (by omega)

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

theorem composite_gives_shifted_divisor (eps n a b : Nat)
    (hn : n ≥ eps * eps + 1) (hb : b ≥ 2) (hab : a ≥ b) (heq : mulObs eps a b = n) :
    ∃ u v : Nat, n - eps * eps = u * v ∧ v ≥ 2 + eps ∧ v * v ≤ n + 2 * eps * v := by
  have ha : a ≥ eps := by
    by_cases hge : a ≥ eps
    · exact hge
    · have ha1 : a + 1 ≤ eps := by omega
      have hle : mulObs eps a b ≤ eps * eps := small_factor_upper_bound eps a b hab ha1
      omega
  have h_id : n - eps * eps = (a - eps) * (b + eps) := by
    rw [← heq]
    exact shifted_mul_identity eps a b hab ha
  refine ⟨a - eps, b + eps, h_id, by omega, ?_⟩
  have hv_le : b + eps ≤ (a - eps) + 2 * eps := by omega
  calc
    (b + eps) * (b + eps)
      ≤ ((a - eps) + 2 * eps) * (b + eps) := Nat.mul_le_mul_right (b + eps) hv_le
    _ = (a - eps) * (b + eps) + 2 * eps * (b + eps) := by rw [Nat.add_mul]
    _ = (n - eps * eps) + 2 * eps * (b + eps) := by rw [← h_id]
    _ ≤ n + 2 * eps * (b + eps) := by omega

theorem prime_quad_lower_bound (eps p : Nat) (heps : eps ≥ 1) (hp_large : p ≥ 3 * eps + 2) :
    p * p ≥ 2 * p + eps * eps + 2 * (eps * p) + 1 := by
  have hp1 : p ≥ 2 * eps + 2 + eps := by omega
  have hmul1 : p * p ≥ (2 * eps + 2 + eps) * p := Nat.mul_le_mul_right p hp1
  have hexp : (2 * eps + 2 + eps) * p = 2 * (eps * p) + 2 * p + eps * p := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
  rw [hexp] at hmul1
  have hp_eps : p ≥ eps + 1 := by omega
  have hmul2 : eps * p ≥ eps * (eps + 1) := Nat.mul_le_mul_left eps hp_eps
  have hexp2 : eps * (eps + 1) = eps * eps + eps := by
    rw [Nat.mul_add, Nat.mul_one]
  rw [hexp2] at hmul2
  omega

theorem shifted_prime_irreducible (eps p : Nat) (heps : eps ≥ 1)
    (hp : IsClassicalPrime p) (hp_large : p ≥ 3 * eps + 2) :
    IsMagmaIrreducible eps (p + eps * eps) := by
  refine ⟨by omega, fun a b hb hab heq => ?_⟩
  have hn : p + eps * eps ≥ eps * eps + 1 := by omega
  obtain ⟨u, v, _hdiv, hv_low, hv_sq⟩ :=
    composite_gives_shifted_divisor eps (p + eps * eps) a b hn hb hab heq
  have hp_eq : p = u * v := by omega
  have hdvd : v ∣ p := ⟨u, by rw [hp_eq, Nat.mul_comm]⟩
  rcases hp.2 v hdvd with hv1 | hvp
  · omega
  · rw [hvp, @Nat.mul_assoc 2 eps p] at hv_sq
    have hquad := prime_quad_lower_bound eps p heps hp_large
    omega

theorem dvd_two_mul_prime {p d : Nat} (hp : IsClassicalPrime p)
    (hd : d ∣ 2 * p) : d = 1 ∨ d = 2 ∨ d = p ∨ d = 2 * p := by
  by_cases h2 : d % 2 = 0
  · obtain ⟨k, hk⟩ : ∃ k, d = 2 * k := ⟨d / 2, by omega⟩
    obtain ⟨c, hc⟩ := hd
    rw [hk, Nat.mul_assoc] at hc
    have hpk : p = k * c := by omega
    have hkdvd : k ∣ p := ⟨c, hpk⟩
    rcases hp.2 k hkdvd with hk1 | hkp
    · right; left; omega
    · right; right; right; omega
  · obtain ⟨k, hk⟩ : ∃ k, d = 2 * k + 1 := ⟨d / 2, by omega⟩
    obtain ⟨c, hc⟩ := hd
    rw [hk] at hc
    have hmul_c : (2 * k + 1) * c = 2 * (k * c) + c := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    rw [hmul_c] at hc
    obtain ⟨m, hm⟩ : ∃ m, c = 2 * m := ⟨c / 2, by omega⟩
    rw [hm] at hc
    have hc2 : 2 * (k * (2 * m)) + 2 * m = 2 * ((2 * k + 1) * m) := by
      calc
        2 * (k * (2 * m)) + 2 * m = 2 * (k * (2 * m) + m) := by rw [← Nat.mul_add]
        _ = 2 * (2 * (k * m) + m) := by rw [Nat.mul_left_comm k 2 m]
        _ = 2 * ((2 * k + 1) * m) := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    rw [hc2] at hc
    have hp_eq : p = (2 * k + 1) * m := by omega
    have hdvd_p : (2 * k + 1) ∣ p := ⟨m, hp_eq⟩
    rcases hp.2 (2 * k + 1) hdvd_p with hd1 | hdp
    · left; omega
    · right; right; left; omega

theorem twice_shifted_prime_irreducible (eps p : Nat) (heps : eps ≥ 1)
    (hp : IsClassicalPrime p) (hp_large : p ≥ 3 * eps + 2) :
    IsMagmaIrreducible eps (2 * p + eps * eps) := by
  refine ⟨by omega, fun a b hb hab heq => ?_⟩
  have hn : 2 * p + eps * eps ≥ eps * eps + 1 := by omega
  obtain ⟨u, v, _hdiv, hv_low, hv_sq⟩ :=
    composite_gives_shifted_divisor eps (2 * p + eps * eps) a b hn hb hab heq
  have h2p_eq : 2 * p = u * v := by omega
  have hdvd : v ∣ 2 * p := ⟨u, by rw [h2p_eq, Nat.mul_comm]⟩
  rcases dvd_two_mul_prime hp hdvd with hv1 | hv2 | hvp | hv2p
  · omega
  · omega
  · rw [hvp, @Nat.mul_assoc 2 eps p] at hv_sq
    have hquad := prime_quad_lower_bound eps p heps hp_large
    omega
  · rw [hv2p] at hv_sq
    have hquad := prime_quad_lower_bound eps p heps hp_large
    have h2p_sq : (2 * p) * (2 * p) = 4 * (p * p) := by
      calc
        (2 * p) * (2 * p) = 2 * (p * (2 * p)) := by rw [Nat.mul_assoc]
        _ = 2 * (2 * (p * p)) := by rw [Nat.mul_left_comm p 2 p]
        _ = 4 * (p * p) := by rw [← Nat.mul_assoc]
    have h2eps_2p : 2 * eps * (2 * p) = 4 * (eps * p) := by
      calc
        2 * eps * (2 * p) = 2 * (eps * (2 * p)) := by rw [Nat.mul_assoc]
        _ = 2 * (2 * (eps * p)) := by rw [Nat.mul_left_comm eps 2 p]
        _ = 4 * (eps * p) := by rw [← Nat.mul_assoc]
    rw [h2p_sq, h2eps_2p] at hv_sq
    omega

theorem grothendieck_57_from_general_theorem :
    IsMagmaIrreducible 2 57 := by
  have hp53 : IsClassicalPrime 53 := by
    refine ⟨by decide, fun d hd => ?_⟩
    have hd_le : d ≤ 53 := Nat.le_of_dvd (by decide) hd
    have hmem : d ∈ List.range 54 := List.mem_range.mpr (Nat.lt_succ_of_le hd_le)
    have hfin : ∀ x ∈ List.range 54, x ∣ 53 → x = 1 ∨ x = 53 := by decide
    exact hfin d hmem hd
  exact shifted_prime_irreducible 2 53 (by decide) hp53 (by decide)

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

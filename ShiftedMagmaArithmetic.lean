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
    apply hfalse
    rw [List.any_eq_true]
    refine ⟨b, hmem_b, ?_⟩
    rw [beq_iff_eq]
    exact heq
  · rintro ⟨hn, hirr⟩
    refine ⟨hn, fun a ha hany => ?_⟩
    rw [List.any_eq_true] at hany
    obtain ⟨b, hb, hbeq⟩ := hany
    rw [beq_iff_eq] at hbeq
    rw [List.mem_range'] at ha hb
    obtain ⟨i, _hi, rfl⟩ := ha
    obtain ⟨j, _hj, rfl⟩ := hb
    exact hirr (2 + 1 * i) (2 + 1 * j) (by omega) (by omega) hbeq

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

theorem shifted_divisor_gives_composite (eps n u v : Nat)
    (hv : v ≥ eps + 2) (huv : v ≤ u + 2 * eps)
    (hdiv : n - eps * eps = u * v) (hn : n ≥ eps * eps) :
    ¬ IsMagmaIrreducible eps n := by
  intro ⟨_, hirr⟩
  apply hirr (u + eps) (v - eps) (by omega) (by omega)
  have habs : absDiff (u + eps) (v - eps) = (u + eps) - (v - eps) := by
    unfold absDiff; omega
  unfold mulObs
  rw [habs]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show eps ≤ v by omega)
  rw [hd] at hdiv ⊢
  have hsub1 : (eps + d) - eps = d := by omega
  rw [hsub1]
  have hsum : d + ((u + eps) - d) = u + eps := by omega
  have h_calc : (u + eps) * d + eps * ((u + eps) - d) = u * (eps + d) + eps * eps := by
    calc
      (u + eps) * d + eps * ((u + eps) - d)
        = u * d + eps * d + eps * ((u + eps) - d) := by rw [Nat.add_mul]
      _ = u * d + eps * (d + ((u + eps) - d)) := by simp only [Nat.mul_add, Nat.add_assoc]
      _ = u * d + eps * (u + eps) := by rw [hsum]
      _ = u * (eps + d) + eps * eps := by
          simp only [Nat.mul_add, Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm]
  rw [h_calc, ← hdiv]
  omega

theorem irreducible_iff_no_shifted_divisor (eps n : Nat) (heps : eps ≥ 1)
    (hn : n ≥ eps * eps + 1) :
    IsMagmaIrreducible eps n ↔
      ¬ ∃ u v : Nat, n - eps * eps = u * v ∧ v ≥ eps + 2 ∧ v ≤ u + 2 * eps := by
  have he2 : eps * eps ≥ 1 := Nat.mul_le_mul heps heps
  constructor
  · intro hirr ⟨u, v, hdiv, hv, huv⟩
    exact shifted_divisor_gives_composite eps n u v hv huv hdiv (by omega) hirr
  · intro hno
    refine ⟨by omega, fun a b hb hab heq => ?_⟩
    have ha : a ≥ eps := by
      by_cases hge : a ≥ eps
      · exact hge
      · have ha1 : a + 1 ≤ eps := by omega
        have hle : mulObs eps a b ≤ eps * eps := small_factor_upper_bound eps a b hab ha1
        omega
    have h_id : n - eps * eps = (a - eps) * (b + eps) := by
      rw [← heq]
      exact shifted_mul_identity eps a b hab ha
    exact hno ⟨a - eps, b + eps, h_id, by omega, by omega⟩

theorem prime_dvd_mul_lt_aux (n : Nat) :
    ∀ {p x y : Nat}, x ≤ n → x < p → IsClassicalPrime p → p ∣ x * y → p ∣ x ∨ p ∣ y := by
  induction n with
  | zero =>
    intro p x y hx _hxp _hp _h
    have hx0 : x = 0 := by omega
    subst hx0
    exact Or.inl ⟨0, by simp⟩
  | succ n ih =>
    intro p x y hx hxp hp h
    by_cases hpx : p ∣ x
    · exact Or.inl hpx
    · right
      have hx_pos : x > 0 := by
        rcases Nat.eq_zero_or_pos x with rfl | hpos
        · exfalso; exact hpx ⟨0, by simp⟩
        · exact hpos
      have hrem_lt : p % x < x := Nat.mod_lt p hx_pos
      have h_eq : p = x * (p / x) + p % x := (Nat.div_add_mod p x).symm
      have h_dvd_rem_y : p ∣ (p % x) * y := by
        obtain ⟨c, hc⟩ := h
        have h1 : (p % x) * y + p * (c * (p / x)) = p * y := by
          calc
            (p % x) * y + p * (c * (p / x))
              = (p % x) * y + (p * c) * (p / x) := by rw [Nat.mul_assoc]
            _ = (p % x) * y + (x * y) * (p / x) := by rw [← hc]
            _ = (p % x) * y + (x * (p / x)) * y := by
                simp only [Nat.mul_left_comm, Nat.mul_comm]
            _ = (p % x + x * (p / x)) * y := (Nat.add_mul _ _ _).symm
            _ = (x * (p / x) + p % x) * y := by rw [Nat.add_comm]
            _ = p * y := by rw [← h_eq]
        have hp_pos : p > 0 := by have := hp.1; omega
        have hle : c * (p / x) ≤ y := by
          have hmul_le : p * (c * (p / x)) ≤ p * y := by omega
          exact Nat.le_of_mul_le_mul_left hmul_le hp_pos
        refine ⟨y - c * (p / x), ?_⟩
        rw [Nat.mul_sub_left_distrib]
        exact Nat.eq_sub_of_add_eq h1
      have hrem_le_n : p % x ≤ n := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hrem_lt hx)
      have hrem_lt_p : p % x < p := Nat.lt_trans hrem_lt hxp
      rcases ih hrem_le_n hrem_lt_p hp h_dvd_rem_y with hp_rem | hp_y
            · exfalso
        obtain ⟨k, hk⟩ := hp_rem
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · simp at hk
          exact hpx (Nat.dvd_of_mod_eq_zero hk)
        · have hpk : p ≤ p % x := by
            calc
              p = p * 1 := (Nat.mul_one p).symm
              _ ≤ p * k := Nat.mul_le_mul_left p hk_pos
              _ = p % x := hk.symm
          exact Nat.lt_irrefl p (Nat.lt_of_le_of_lt hpk hrem_lt_p)

      · exact hp_y


theorem prime_dvd_mul_lt {p x y : Nat} (hp : IsClassicalPrime p) (hxp : x < p)
    (h : p ∣ x * y) : p ∣ x ∨ p ∣ y :=
  prime_dvd_mul_lt_aux x (Nat.le_refl x) hxp hp h
theorem prime_dvd_mul {p x y : Nat} (hp : IsClassicalPrime p) (h : p ∣ x * y) :
    p ∣ x ∨ p ∣ y := by
  have hp_pos : p > 0 := by have := hp.1; omega
  have h_eq : x = p * (x / p) + x % p := (Nat.div_add_mod x p).symm
  have h_rem_lt : x % p < p := Nat.mod_lt x hp_pos
  have h_dvd_rem : p ∣ (x % p) * y := by
    obtain ⟨c, hc⟩ := h
    have h1 : (x % p) * y + p * ((x / p) * y) = p * c := by
      calc
        (x % p) * y + p * ((x / p) * y)
          = (x % p) * y + (p * (x / p)) * y := by rw [Nat.mul_assoc]
        _ = (x % p + p * (x / p)) * y := (Nat.add_mul _ _ _).symm
        _ = (p * (x / p) + x % p) * y := by rw [Nat.add_comm]
        _ = x * y := by rw [← h_eq]
        _ = p * c := hc
    have hle : (x / p) * y ≤ c := by
      have hmul_le : p * ((x / p) * y) ≤ p * c := by omega
      exact Nat.le_of_mul_le_mul_left hmul_le hp_pos
    refine ⟨c - (x / p) * y, ?_⟩
    calc
      (x % p) * y = p * c - p * ((x / p) * y) := by omega
      _ = p * (c - (x / p) * y) := (Nat.mul_sub_left_distrib p c _).symm
  rcases prime_dvd_mul_lt hp h_rem_lt h_dvd_rem with hp_xrem | hp_y
  · left
    obtain ⟨k, hk⟩ := hp_xrem
    refine ⟨x / p + k, ?_⟩
    calc
      x = p * (x / p) + x % p := h_eq
      _ = p * (x / p) + p * k := by rw [hk]
      _ = p * (x / p + k) := (Nat.mul_add p (x / p) k).symm
  · exact Or.inr hp_y

theorem dvd_mul_prime_dichotomy {k p d : Nat} (hp : IsClassicalPrime p)
    (hd : d ∣ k * p) : d ∣ k ∨ ∃ m : Nat, d = m * p ∧ m ∣ k := by
  have hp_pos : 0 < p := by have := hp.1; omega
  by_cases hpd : p ∣ d
  · obtain ⟨m, rfl⟩ := hpd
    obtain ⟨c, hc⟩ := hd
    have hmul : k * p = (m * c) * p := by
      calc
        k * p = (p * m) * c := hc
        _ = (m * c) * p := by simp only [Nat.mul_left_comm, Nat.mul_comm]
    have hk : k = m * c := Nat.eq_of_mul_eq_mul_right hp_pos hmul
    right
    refine ⟨m, Nat.mul_comm p m, ⟨c, hk⟩⟩
  · left
    obtain ⟨c, hc⟩ := hd
    have hp_dc : p ∣ d * c := ⟨k, by rw [← hc, Nat.mul_comm k p]⟩
 
    rcases prime_dvd_mul hp hp_dc with hpd' | ⟨q, rfl⟩
    · exfalso; exact hpd hpd'
    · have hmul : k * p = (d * q) * p := by
        calc
          k * p = d * (p * q) := hc
          _ = (d * q) * p := by simp only [Nat.mul_left_comm, Nat.mul_comm]
      have hk : k = d * q := Nat.eq_of_mul_eq_mul_right hp_pos hmul
      exact ⟨q, hk⟩

theorem k_shifted_prime_irreducible (eps k p : Nat) (heps : eps ≥ 1)
    (hk_low : k ≥ 1) (hk_high : k ≤ eps + 1)
    (hp : IsClassicalPrime p) (hp_large : p ≥ 3 * eps + 2) :
    IsMagmaIrreducible eps (k * p + eps * eps) := by
  have hp_pos : p ≥ 1 := by omega
  have hkp_ge_p : p ≤ k * p := by
    calc
      p = 1 * p := (Nat.one_mul p).symm
      _ ≤ k * p := Nat.mul_le_mul_right p hk_low
  have hkp_ge_1 : k * p ≥ 1 := Nat.le_trans hp_pos hkp_ge_p
  refine ⟨by omega, fun a b hb hab heq => ?_⟩
  have hn : k * p + eps * eps ≥ eps * eps + 1 := by omega
  obtain ⟨u, v, _hdiv, hv_low, hv_sq⟩ :=
    composite_gives_shifted_divisor eps (k * p + eps * eps) a b hn hb hab heq
  have hkp_eq : k * p = u * v := by omega
  have hdvd : v ∣ k * p := ⟨u, by rw [hkp_eq, Nat.mul_comm]⟩
  rcases dvd_mul_prime_dichotomy hp hdvd with hvk | ⟨m, rfl, _hmk⟩
  · have hv_le_k : v ≤ k := Nat.le_of_dvd (by omega) hvk
    omega
  · have hm_pos : m ≥ 1 := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · simp at hv_low
      · exact hpos
    have hm_sq_ge_1 : m * m ≥ 1 := Nat.mul_le_mul hm_pos hm_pos
    have hpp_ge : (3 * eps + 2) * p ≤ p * p := Nat.mul_le_mul_right p hp_large
    have h3 : 3 * eps + 2 = (eps + 1) + 2 * eps + eps + 1 := by
      simp only [Nat.succ_mul, Nat.zero_mul, Nat.zero_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      rfl

    have h3e2_expand : (3 * eps + 2) * p = (eps + 1) * p + 2 * (eps * p) + eps * p + p := by
      calc
        (3 * eps + 2) * p = ((eps + 1) + 2 * eps + eps + 1) * p := by rw [h3]
        _ = (eps + 1) * p + 2 * eps * p + eps * p + 1 * p := by simp only [Nat.add_mul]
        _ = (eps + 1) * p + 2 * (eps * p) + eps * p + p := by
            rw [Nat.mul_assoc 2 eps p, Nat.one_mul]
    have hep_ge_e2 : eps * eps ≤ eps * p := Nat.mul_le_mul_left eps (by omega)
    have h_lhs : (m * p) * (m * p) = (m * m) * (p * p) := by
      calc
        (m * p) * (m * p) = m * (p * (m * p)) := Nat.mul_assoc m p (m * p)
        _ = m * (m * (p * p)) := by rw [Nat.mul_left_comm p m p]
        _ = (m * m) * (p * p) := (Nat.mul_assoc m m (p * p)).symm
    have h_step1 : (m * m) * ((eps + 1) * p + 2 * (eps * p) + eps * p + p) ≤ (m * m) * (p * p) := by
      rw [← h3e2_expand]
      exact Nat.mul_le_mul_left (m * m) hpp_ge
    have h_dist : (m * m) * ((eps + 1) * p + 2 * (eps * p) + eps * p + p) =
        (m * m) * ((eps + 1) * p) + (m * m) * (2 * (eps * p)) +
        (m * m) * (eps * p) + (m * m) * p := by
      simp only [Nat.mul_add]
    have h_term1 : (eps + 1) * p ≤ (m * m) * ((eps + 1) * p) := by
      calc
        (eps + 1) * p = 1 * ((eps + 1) * p) := (Nat.one_mul _).symm
        _ ≤ (m * m) * ((eps + 1) * p) := Nat.mul_le_mul_right ((eps + 1) * p) hm_sq_ge_1
    have h_kp_le : u * (m * p) ≤ (eps + 1) * p := by
      rw [← hkp_eq]
      exact Nat.mul_le_mul_right p hk_high
    have h_term2 : 2 * eps * (m * p) ≤ (m * m) * (2 * (eps * p)) := by
      have h_eq : (m * m) * (2 * (eps * p)) = m * (2 * eps * (m * p)) := by
        calc
          (m * m) * (2 * (eps * p)) = m * (m * (2 * (eps * p))) := Nat.mul_assoc m m _
          _ = m * (2 * (m * (eps * p))) := by rw [Nat.mul_left_comm m 2 (eps * p)]
          _ = m * (2 * (eps * (m * p))) := by rw [Nat.mul_left_comm m eps p]
          _ = m * (2 * eps * (m * p)) := by rw [Nat.mul_assoc 2 eps (m * p)]
      rw [h_eq]
      calc
        2 * eps * (m * p) = 1 * (2 * eps * (m * p)) := (Nat.one_mul _).symm
        _ ≤ m * (2 * eps * (m * p)) := Nat.mul_le_mul_right _ hm_pos
    have h_term3 : eps * eps ≤ (m * m) * (eps * p) := by
      calc
        eps * eps ≤ eps * p := hep_ge_e2
        _ = 1 * (eps * p) := (Nat.one_mul _).symm
        _ ≤ (m * m) * (eps * p) := Nat.mul_le_mul_right (eps * p) hm_sq_ge_1
    have h_term4 : 1 ≤ (m * m) * p := Nat.mul_le_mul hm_sq_ge_1 hp_pos
    rw [h_lhs] at hv_sq
    rw [h_dist] at h_step1
    omega


theorem k_shifted_prime_composite_of_gt (eps k p : Nat)
    (hk_low : k ≥ eps + 2) (hp_ge : p + 2 * eps ≥ k) :
    ¬ IsMagmaIrreducible eps (k * p + eps * eps) := by
  have hn : k * p + eps * eps ≥ eps * eps := by omega
  have hdiv : (k * p + eps * eps) - eps * eps = p * k := by
    rw [Nat.mul_comm k p]
    omega
  exact shifted_divisor_gives_composite eps (k * p + eps * eps) p k hk_low hp_ge hdiv hn

end ShiftedMagmaArithmetic

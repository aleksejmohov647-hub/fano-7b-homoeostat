/-
  Модуль 1. Конструктивная арифметика и предикат простоты на чистом Nat.
  (Без Mathlib, без сторонних зависимостей и без `sorry`).
-/

namespace ShiftedMagma

/-- Предикат простоты натурального числа. -/
def IsPrime (n : Nat) : Prop :=
  n ≥ 2 ∧ ∀ d : Nat, d ≥ 2 → d < n → n % d ≠ 0

theorem mod_zero_of_mul_eq {n d k : Nat} (h : n = d * k) : n % d = 0 := by
  subst h
  exact Nat.mul_mod_right d k

theorem dvd_of_gcd_one_dvd_mul {u d p : Nat}
    (hg : Nat.gcd u p = 1) (hdvd : u ∣ d * p) : u ∣ d := by
  rcases hdvd with ⟨k, hk⟩
  have hbez := Nat.gcd_eq_gcd_ab u p
  rw [hg] at hbez
  have hd_int : (d : Int) = (u : Int) * ((d : Int) * Nat.gcdA u p + (k : Int) * Nat.gcdB u p) := by
    have hk_int : (d : Int) * (p : Int) = (u : Int) * (k : Int) := by
      exact_mod_cast hk
    calc (d : Int) = (d : Int) * 1 := (Int.mul_one _).symm
      _ = (d : Int) * ((u : Int) * Nat.gcdA u p + (p : Int) * Nat.gcdB u p) := by
          rw [← hbez]; norm_cast
      _ = (u : Int) * ((d : Int) * Nat.gcdA u p) + ((d : Int) * (p : Int)) * Nat.gcdB u p := by
          rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm (d : Int) (u : Int),
              ← Int.mul_assoc, Int.mul_assoc (d : Int) (p : Int)]
      _ = (u : Int) * ((d : Int) * Nat.gcdA u p) + ((u : Int) * (k : Int)) * Nat.gcdB u p := by
          rw [hk_int]
      _ = (u : Int) * ((d : Int) * Nat.gcdA u p + (k : Int) * Nat.gcdB u p) := by
          rw [Int.mul_assoc (u : Int) (k : Int), ← Int.mul_add]
  have hu_dvd_int : (u : Int) ∣ (d : Int) := ⟨_, hd_int⟩
  exact Int.ofNat_dvd.mp hu_dvd_int

/-- Вынесенный верхнеуровневый цикл проверки делителей на отрезке `[d, d + fuel)`. -/
def primeLoop (n d fuel : Nat) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else primeLoop n (d + 1) fuel'

/-- Вычислимый предикат простоты для подсчёта `π(X)`. -/
def isPrimeBool (n : Nat) : Bool :=
  if n < 2 then false
  else primeLoop n 2 n

/-- Функция распределения простых чисел `π(X)` на отрезке `[0, X]`. -/
def primeCounting (X : Nat) : Nat :=
  match X with
  | 0 => 0
  | x + 1 => primeCounting x + if isPrimeBool (x + 1) then 1 else 0

private theorem primeLoop_sound (n : Nat) :
    ∀ (fuel d : Nat), d ≥ 2 → primeLoop n d fuel = true →
    ∀ k : Nat, d ≤ k → k < d + fuel → k * k ≤ n → n % k ≠ 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro d _ _ k hdk hlt _
    omega
  | succ fuel' ih =>
    intro d hd hloop k hdk hlt hsq
    simp only [primeLoop] at hloop
    by_cases hgt : d * d > n
    · have : k * k ≥ d * d := Nat.mul_le_mul hdk hdk
      omega
    · simp only [hgt, ↓reduceIte] at hloop
      by_cases hdvd : n % d = 0
      · have hbeq : (n % d == 0) = true := beq_iff_eq.mpr hdvd
        simp only [hbeq, ↓reduceIte] at hloop
        contradiction
      · have hbeq : (n % d == 0) = false := beq_eq_false_iff_ne.mpr hdvd
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hloop
        by_cases heq : k = d
        · subst heq
          exact hdvd
        · exact ih (d + 1) (by omega) hloop k (by omega) (by omega) hsq

theorem isPrimeBool_sound (n : Nat) (h : isPrimeBool n = true) : IsPrime n := by
  unfold isPrimeBool at h
  by_cases hlt2 : n < 2
  · simp only [hlt2, ↓reduceIte] at h
    contradiction
  · simp only [hlt2, ↓reduceIte] at h
    refine ⟨by omega, ?_⟩
    intro d hd2 hdp hmod
    have hd_lt : d < 2 + n := by omega
    by_cases hsq : d * d ≤ n
    · exact primeLoop_sound n n 2 (by omega) h d hd2 hd_lt hsq hmod
    · have hqd : (n / d) * d = n := by
        have h1 := Nat.div_add_mod n d
        rw [hmod, Nat.add_zero, Nat.mul_comm] at h1
        exact h1
      have hq_ge2 : n / d ≥ 2 := by
        by_cases hq0 : n / d = 0
        · rw [hq0, Nat.zero_mul] at hqd; omega
        by_cases hq1 : n / d = 1
        · rw [hq1, Nat.one_mul] at hqd; omega
        omega
      have hq_lt_d : n / d < d := by
        by_cases hle : d ≤ n / d
        · have hmul : d * d ≤ (n / d) * d := Nat.mul_le_mul_right d hle
          rw [hqd] at hmul
          exact absurd hmul hsq
        · exact Nat.lt_of_not_le hle
      have hq_sq : (n / d) * (n / d) ≤ n := by
        have hmul : (n / d) * (n / d) ≤ (n / d) * d := Nat.mul_le_mul_left (n / d) (by omega)
        rw [hqd] at hmul
        exact hmul
      have hq_mod : n % (n / d) = 0 := mod_zero_of_mul_eq hqd.symm
      have hq_lt_bound : n / d < 2 + n := by omega
      exact primeLoop_sound n n 2 (by omega) h (n / d) hq_ge2 hq_lt_bound hq_sq hq_mod

theorem even_double_not_prime (q : Nat) (hq : q ≥ 2) : isPrimeBool (2 * q) = false := by
  by_cases h : isPrimeBool (2 * q) = true
  · have hp := isPrimeBool_sound (2 * q) h
    have hdvd : (2 * q) % 2 = 0 := mod_zero_of_mul_eq rfl
    exact absurd hdvd (hp.2 2 (by omega) (by omega))
  · cases hb : isPrimeBool (2 * q) <;> simp_all

theorem prime_gt_two_odd (q : Nat) (hq : q > 2) (hp : isPrimeBool q = true) : q % 2 = 1 := by
  have hprime := isPrimeBool_sound q hp
  by_cases heven : q % 2 = 0
  · exact absurd heven (hprime.2 2 (by omega) (by omega))
  · omega

/-- Конструктивный поиск наименьшего делителя числа `n ≥ 2` начиная с `d`. -/
def findMinDiv (n d fuel : Nat) : Nat :=
  match fuel with
  | 0 => n
  | fuel' + 1 =>
    if d ≥ n then n
    else if n % d == 0 then d
    else findMinDiv n (d + 1) fuel'

def minDiv (n : Nat) : Nat :=
  findMinDiv n 2 n

theorem findMinDiv_props (n : Nat) :
    ∀ (fuel d : Nat), d ≥ 2 → d ≤ n → n ≤ d + fuel →
    (∀ k, 2 ≤ k → k < d → n % k ≠ 0) →
    2 ≤ findMinDiv n d fuel ∧ findMinDiv n d fuel ≤ n ∧
    n % findMinDiv n d fuel = 0 ∧ (∀ k, 2 ≤ k → k < findMinDiv n d fuel → n % k ≠ 0) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d hd hdn hfuel hprev
    have hdeq : d = n := by omega
    subst hdeq
    simp only [findMinDiv]
    exact ⟨hd, Nat.le_refl d, Nat.mod_self d, hprev⟩
  | succ fuel' ih =>
    intro d hd hdn hfuel hprev
    simp only [findMinDiv]
    by_cases hge : d ≥ n
    · simp only [hge, ↓reduceIte]
      have hdeq : d = n := by omega
      subst hdeq
      exact ⟨hd, Nat.le_refl d, Nat.mod_self d, hprev⟩
    · simp only [hge, ↓reduceIte]
      by_cases hdvd : n % d = 0
      · have hbeq : (n % d == 0) = true := beq_iff_eq.mpr hdvd
        simp only [hbeq, ↓reduceIte]
        exact ⟨hd, hdn, hdvd, hprev⟩
      · have hbeq : (n % d == 0) = false := beq_eq_false_iff_ne.mpr hdvd
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        have hprev' : ∀ k, 2 ≤ k → k < d + 1 → n % k ≠ 0 := by
          intro k hk2 hlt
          by_cases heq : k = d
          · subst heq; exact hdvd
          · exact hprev k hk2 (by omega)
        exact ih (d + 1) (by omega) (by omega) (by omega) hprev'

theorem minDiv_spec (n : Nat) (hn : n ≥ 2) :
    2 ≤ minDiv n ∧ minDiv n ≤ n ∧ n % minDiv n = 0 ∧ IsPrime (minDiv n) := by
  have h := findMinDiv_props n n 2 (by omega) hn (by omega) (fun _ _ h => by omega)
  rcases h with ⟨hp2, hpn, hmod, hmin⟩
  dsimp only [minDiv]
  refine ⟨hp2, hpn, hmod, ⟨hp2, ?_⟩⟩
  intro d hd2 hdp hdmod
  have h_pn : n = findMinDiv n 2 n * (n / findMinDiv n 2 n) := by
    have h1 := Nat.div_add_mod n (findMinDiv n 2 n)
    rw [hmod, Nat.add_zero] at h1
    exact h1.symm
  have h_dp : findMinDiv n 2 n = d * (findMinDiv n 2 n / d) := by
    have h1 := Nat.div_add_mod (findMinDiv n 2 n) d
    rw [hdmod, Nat.add_zero] at h1
    exact h1.symm
  have hd_n : n = d * ((findMinDiv n 2 n / d) * (n / findMinDiv n 2 n)) := by
    calc n = findMinDiv n 2 n * (n / findMinDiv n 2 n) := h_pn
    _ = (d * (findMinDiv n 2 n / d)) * (n / findMinDiv n 2 n) := by
      conv_lhs => rw [h_dp]
    _ = d * ((findMinDiv n 2 n / d) * (n / findMinDiv n 2 n)) :=
      Nat.mul_assoc d (findMinDiv n 2 n / d) (n / findMinDiv n 2 n)
  exact hmin d hd2 hdp (mod_zero_of_mul_eq hd_n)

end ShiftedMagma

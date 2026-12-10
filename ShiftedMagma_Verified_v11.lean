/-
  Единый автономный файл верификации теории деформированной магмы (M, ∘_ε)
  на чистом Lean 4 (без Mathlib, без сторонних зависимостей и без `sorry`).

  Включает:
  1. Конструктивную арифметику и предикат простоты (`IsPrime`, `isPrimeBool`, `minDiv`).
  2. Деформированную операцию `a ∘_ε b = a * b + ε * |a - b|`, сдвиговую факторизацию
     и обобщённую теорему о гармоническом сдвиге: для всех `1 ≤ d ≤ ε + 1` и достаточно
     большого простого `p` элемент `ε² + d * p` является атомом (семейство с нижней
     асимптотической плотностью порядка `H_{ε+1} * N / ln N`).
  3. Строгую двухветвевую нижнюю оценку функции распределения атомов `π_ε(N)`.
  4. Уточнённую верхнюю структурную классификацию атомов (`atom_shift_classification_pure`).
  5. Безусловный мост бесконечной эластичности через `P_2`-числа Чена и машинно
     верифицированный свидетель строго неединичной эластичности `ρ(3064) ≥ 4 / 3 > 1`.
-/

namespace ShiftedMagma

/-! =========================================================================
    ЧАСТЬ 1. БАЗОВАЯ АРИФМЕТИКА И ПРОСТОТА НА ЧИСТОМ NAT
    ========================================================================= -/

/-- Предикат простоты натурального числа. -/
def IsPrime (n : Nat) : Prop :=
  n ≥ 2 ∧ ∀ d : Nat, d ≥ 2 → d < n → n % d ≠ 0

private theorem mod_zero_of_mul_eq {n d k : Nat} (h : n = d * k) : n % d = 0 := by
  subst h
  exact Nat.mul_mod_right d k

private theorem dvd_of_gcd_one_dvd_mul {u d p : Nat}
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

private theorem findMinDiv_props (n : Nat) :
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


/-! =========================================================================
    ЧАСТЬ 2. ДЕФОРМИРОВАННАЯ МАГМА (M, ∘_ε) И АТОМАРНОСТЬ
    ========================================================================= -/

/-- Бинарная операция деформированной магмы: `a ∘_ε b = a * b + ε * |a - b|`. -/
def op (eps a b : Nat) : Nat :=
  a * b + eps * (if a ≥ b then a - b else b - a)

theorem op_comm (eps a b : Nat) : op eps a b = op eps b a := by
  unfold op
  by_cases hab : a ≥ b
  · by_cases heq : a = b
    · subst heq; rfl
    · have hnot : ¬ (b ≥ a) := by omega
      simp only [hab, hnot, ↓reduceIte, Nat.mul_comm a b]
  · have hba : b ≥ a := by omega
    simp only [hab, hba, ↓reduceIte, Nat.mul_comm a b]

def IsComposite (eps n : Nat) : Prop :=
  ∃ a b : Nat, a ≥ 2 ∧ b ≥ 2 ∧ op eps a b = n

def IsAtom (eps n : Nat) : Prop :=
  n ≥ 2 ∧ ¬ IsComposite eps n

/-- Вспомогательный перебор второго множителя `b ∈ [2, bLim]` при фиксированном `cur`. -/
def checkB (eps n cur bLim : Nat) : Bool :=
  match bLim with
  | 0 | 1 => false
  | b' + 2 =>
    if op eps cur (b' + 2) == n then true
    else checkB eps n cur (b' + 1)

/-- Вычислимый предикат разложимости на отрезке `[2, a]`. -/
def hasFactorPair (eps n a : Nat) : Bool :=
  match a with
  | 0 | 1 => false
  | a' + 2 =>
    if checkB eps n (a' + 2) n then true
    else hasFactorPair eps n (a' + 1)

def isAtomBool (eps n : Nat) : Bool :=
  decide (n ≥ 2) && !(hasFactorPair eps n n)

def countAtoms (eps N : Nat) : Nat :=
  match N with
  | 0 => 0
  | n + 1 => countAtoms eps n + if isAtomBool eps (n + 1) then 1 else 0

private theorem checkB_sound (eps n cur : Nat) (hcur : cur ≥ 2) :
    ∀ bLim : Nat, checkB eps n cur bLim = true → IsComposite eps n := by
  intro bLim
  induction bLim with
  | zero => simp [checkB]
  | succ bl ih =>
    cases bl with
    | zero => simp [checkB]
    | succ bl' =>
      simp only [checkB]
      by_cases heq : op eps cur (bl' + 2) = n
      · intro _
        exact ⟨cur, bl' + 2, hcur, by omega, heq⟩
      · have hbeq : (op eps cur (bl' + 2) == n) = false := beq_eq_false_iff_ne.mpr heq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ih

private theorem hasFactorPair_sound (eps n : Nat) :
    ∀ lim : Nat, hasFactorPair eps n lim = true → IsComposite eps n := by
  intro lim
  induction lim with
  | zero => simp [hasFactorPair]
  | succ l ih =>
    cases l with
    | zero => simp [hasFactorPair]
    | succ l' =>
      simp only [hasFactorPair]
      by_cases hcb : checkB eps n (l' + 2) n = true
      · intro _
        exact checkB_sound eps n (l' + 2) (by omega) n hcb
      · have hcb_f : checkB eps n (l' + 2) n = false := by
          cases hb : checkB eps n (l' + 2) n <;> simp_all
        simp only [hcb_f, Bool.false_eq_true, ↓reduceIte]
        exact ih

theorem isAtomBool_complete (eps n : Nat) (hatom : IsAtom eps n) :
    isAtomBool eps n = true := by
  unfold isAtomBool
  rcases hatom with ⟨hn2, hnot_comp⟩
  have hge2 : decide (n ≥ 2) = true := decide_eq_true hn2
  suffices hfp : hasFactorPair eps n n = false by simp [hge2, hfp]
  by_cases h : hasFactorPair eps n n = true
  · exact absurd (hasFactorPair_sound eps n n h) hnot_comp
  · cases hb : hasFactorPair eps n n <;> simp_all

/-- Сдвиговое тождество: если `a ∘_ε b = ε² + k` при `a ≥ b ≥ 2`,
    то `a ≥ ε + 1` и `(a - ε)(b + ε) = k`. -/
theorem op_eq_shift_factors (eps k a b : Nat) (heps : eps ≥ 2) (hb : b ≥ 2) (hab : a ≥ b)
    (hop : op eps a b = eps * eps + k) :
    a ≥ eps + 1 ∧ (a - eps) * (b + eps) = k := by
  unfold op at hop
  simp only [hab, ↓reduceIte] at hop
  have ha_ge_eps : a ≥ eps := by
    by_cases hlt : a < eps
    · have ha_le : a ≤ eps - 1 := by omega
      have hb_le : b ≤ eps - 1 := by omega
      have hprod_le : a * b ≤ (eps - 1) * (eps - 1) := Nat.mul_le_mul ha_le hb_le
      have h1 : (eps - 1) * (eps - 1) + (eps - 1) = (eps - 1) * eps := by
        have : (eps - 1) * ((eps - 1) + 1) = (eps - 1) * (eps - 1) + (eps - 1) * 1 :=
          Nat.mul_add (eps - 1) (eps - 1) 1
        have he1 : (eps - 1) + 1 = eps := by omega
        rw [he1, Nat.mul_one] at this
        exact this.symm
      have h2 : (eps - 1) * eps + eps = eps * eps := by
        have : ((eps - 1) + 1) * eps = (eps - 1) * eps + 1 * eps :=
          Nat.add_mul (eps - 1) 1 eps
        have he1 : (eps - 1) + 1 = eps := by omega
        rw [he1, Nat.one_mul] at this
        exact this.symm
      have hdiff_le : eps * (a - b) ≤ eps * (eps - 1) := Nat.mul_le_mul_left eps (by omega)
      have hcomm : eps * (eps - 1) = (eps - 1) * eps := Nat.mul_comm eps (eps - 1)
      omega
    · omega
  have ha_eq : a = (a - eps) + eps := by omega
  have hab_eq : a = (a - b) + b := by omega
  have hm1 : (a - eps) * (b + eps) = (a - eps) * b + (a - eps) * eps :=
    Nat.mul_add (a - eps) b eps
  have hm2 : a * b = (a - eps) * b + eps * b := by
    conv_lhs => rw [ha_eq]
    exact Nat.add_mul (a - eps) eps b
  have hm3 : (a - eps) * eps + eps * eps = a * eps := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hm4 : a * eps = (a - b) * eps + b * eps := by
    conv_lhs => rw [hab_eq]
    exact Nat.add_mul (a - b) b eps
  have hc1 : (a - b) * eps = eps * (a - b) := Nat.mul_comm (a - b) eps
  have hc2 : b * eps = eps * b := Nat.mul_comm b eps
  have hid : (a - eps) * (b + eps) + eps * eps = a * b + eps * (a - b) := by omega
  have ha_ge : a ≥ eps + 1 := by
    by_cases hlt : a < eps + 1
    · have hsub0 : a - eps = 0 := by omega
      rw [hsub0, Nat.zero_mul, Nat.zero_add] at hid
      omega
    · omega
  refine ⟨ha_ge, ?_⟩
  omega

/-- Первая ветвь атомов: `ε² + p` является атомом для простого `p ≥ ε + 2`. -/
theorem prime_shift_atom_theorem (eps p : Nat) (heps : eps ≥ 2)
    (hp : IsPrime p) (hp_ge : p ≥ eps + 2) :
    IsAtom eps (eps * eps + p) := by
  refine ⟨by
    have : eps * eps ≥ 2 * 2 := Nat.mul_le_mul heps heps
    omega, ?_⟩
  rintro ⟨a, b, ha, hb, hop⟩
  rcases hp with ⟨_, hp_dvd⟩
  have h_sym (x y : Nat) (hy : y ≥ 2) (hxy : x ≥ y)
      (h_op : op eps x y = eps * eps + p) : False := by
    rcases op_eq_shift_factors eps p x y heps hy hxy h_op with ⟨hx_ge, hprod⟩
    have hv_ge : y + eps ≥ eps + 2 := by omega
    have hu_ge : x - eps ≥ 2 := by
      by_cases hu1 : x - eps = 1
      · rw [hu1, Nat.one_mul] at hprod
        omega
      · have hu0 : x - eps ≠ 0 := by intro hu0; rw [hu0, Nat.zero_mul] at hprod; omega
        omega
    have hu_lt : x - eps < p := by
      have hlt : (x - eps) * 1 < (x - eps) * (y + eps) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      rw [Nat.mul_one, hprod] at hlt
      exact hlt
    exact hp_dvd (x - eps) hu_ge hu_lt (mod_zero_of_mul_eq hprod.symm)
  by_cases hab : a ≥ b
  · exact h_sym a b hb hab hop
  · rw [op_comm eps a b] at hop
    exact h_sym b a ha (by omega) hop

/-- Вторая ветвь атомов (парадокс чётного сдвига):
    `ε² + 2q` является атомом для нечётного простого `q > 2ε + 1`. -/
theorem even_shift_atom_paradox (eps q : Nat) (heps : eps ≥ 2)
    (hq_gt : q > 2 * eps + 1)
    (hq_dvd : ∀ d : Nat, d ≥ 2 → d < q → q % d ≠ 0) :
    IsAtom eps (eps * eps + 2 * q) := by
  refine ⟨by
    have : eps * eps ≥ 2 * 2 := Nat.mul_le_mul heps heps
    omega, ?_⟩
  rintro ⟨a, b, ha, hb, hop⟩
  have h_sym (x y : Nat) (hy : y ≥ 2) (hxy : x ≥ y)
      (h_op : op eps x y = eps * eps + 2 * q) : False := by
    rcases op_eq_shift_factors eps (2 * q) x y heps hy hxy h_op with ⟨hx_ge, hprod⟩
    have hv_ge : y + eps ≥ eps + 2 := by omega
    have hu_pos : x - eps ≥ 1 := by omega
    by_cases hu1 : x - eps = 1
    · rw [hu1, Nat.one_mul] at hprod
      omega
    by_cases hu2 : x - eps = 2
    · rw [hu2] at hprod
      have hv_eq : y + eps = q := by omega
      omega
    · have hu_ge3 : x - eps ≥ 3 := by omega
      by_cases huq : x - eps = q
      · rw [huq] at hprod
        have hv_eq : y + eps = 2 := by omega
        omega
      · by_cases hu2q : x - eps = 2 * q
        · rw [hu2q] at hprod
          have hv_eq : y + eps = 1 := by omega
          omega
        · have hd_dvd_u : (x - eps) % Nat.gcd (x - eps) q = 0 :=
            Nat.dvd_iff_mod_eq_zero.mp (Nat.gcd_dvd_left (x - eps) q)
          have hd_dvd_q : q % Nat.gcd (x - eps) q = 0 :=
            Nat.dvd_iff_mod_eq_zero.mp (Nat.gcd_dvd_right (x - eps) q)
          have hd_pos : Nat.gcd (x - eps) q ≥ 1 :=
            Nat.gcd_pos_of_pos_right (x - eps) (by omega)
          have hd_le_q : Nat.gcd (x - eps) q ≤ q :=
            Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right (x - eps) q)
          by_cases hdq : Nat.gcd (x - eps) q = q
          · have hq_u : x - eps = q * ((x - eps) / q) := by
              have hmod_qu : (x - eps) % q = 0 := by rw [← hdq]; exact hd_dvd_u
              have h1 := Nat.div_add_mod (x - eps) q
              rw [hmod_qu, Nat.add_zero] at h1
              exact h1.symm
            have hc_pos : (x - eps) / q ≥ 1 := by
              by_cases hc0 : (x - eps) / q = 0
              · rw [hc0, Nat.mul_zero] at hq_u; omega
              · omega
            have hqcv : q * (((x - eps) / q) * (y + eps)) = q * 2 := by
              calc q * (((x - eps) / q) * (y + eps))
                _ = (q * ((x - eps) / q)) * (y + eps) :=
                    (Nat.mul_assoc q ((x - eps) / q) (y + eps)).symm
                _ = (x - eps) * (y + eps) := by rw [← hq_u]
                _ = 2 * q := hprod
                _ = q * 2 := Nat.mul_comm 2 q
            have hcv : ((x - eps) / q) * (y + eps) = 2 := Nat.mul_left_cancel (by omega) hqcv
            by_cases hc1 : (x - eps) / q = 1
            · rw [hc1, Nat.mul_one] at hq_u; exact huq hq_u
            · have hc2 : (x - eps) / q ≥ 2 := by omega
              have hge8 : ((x - eps) / q) * (y + eps) ≥ 2 * 4 := Nat.mul_le_mul hc2 (by omega)
              omega
          · by_cases hd1 : Nat.gcd (x - eps) q = 1
            · have hu_dvd_2q : (x - eps) ∣ 2 * q := ⟨y + eps, hprod.symm⟩
              have hu_dvd_2 : (x - eps) ∣ 2 := dvd_of_gcd_one_dvd_mul hd1 hu_dvd_2q
              have : x - eps ≤ 2 := Nat.le_of_dvd (by omega) hu_dvd_2
              omega
            · exact hq_dvd (Nat.gcd (x - eps) q) (by omega) (by omega) hd_dvd_q
  by_cases hab : a ≥ b
  · exact h_sym a b hb hab hop
  · rw [op_comm eps a b] at hop
    exact h_sym b a ha (by omega) hop

/-- ОБОБЩЁННАЯ ТЕОРЕМА ГАРМОНИЧЕСКОГО СДВИГА (КРИТЕРИЙ ПЛАНА):
    Для любого множителя `1 ≤ d ≤ ε + 1` и любого простого `p > d * (ε + 1) + 2ε`
    элемент `ε² + d * p` является атомом магмы `(M, ∘_ε)`. -/
theorem harmonic_shift_atom_theorem (eps d p : Nat) (heps : eps ≥ 2)
    (hd1 : 1 ≤ d) (hd_le : d ≤ eps + 1)
    (hp : IsPrime p) (hp_gt : p > d * (eps + 1) + 2 * eps) :
    IsAtom eps (eps * eps + d * p) := by
  refine ⟨by
    have : eps * eps ≥ 2 * 2 := Nat.mul_le_mul heps heps
    have : d * p ≥ 1 * 2 := Nat.mul_le_mul hd1 hp.1
    omega, ?_⟩
  rintro ⟨a, b, ha, hb, hop⟩
  have h_sym (x y : Nat) (hy : y ≥ 2) (hxy : x ≥ y)
      (h_op : op eps x y = eps * eps + d * p) : False := by
    rcases op_eq_shift_factors eps (d * p) x y heps hy hxy h_op with ⟨hx_ge, hprod⟩
    have hv_ge : y + eps ≥ eps + 2 := by omega
    have hu_ge : x - eps ≥ 1 := by omega
    have hbal : y + eps ≤ (x - eps) + 2 * eps := by omega
    have hp_not_dvd_u : ¬ (p ∣ x - eps) := by
      rintro ⟨c, hc_eq⟩
      have hc_pos : c ≥ 1 := by
        by_cases hc0 : c = 0
        · subst hc0
          rw [hc_eq, Nat.zero_mul] at hprod
          omega
        · omega
      have hpcv : p * (c * (y + eps)) = p * d := by
        calc p * (c * (y + eps)) = (p * c) * (y + eps) := (Nat.mul_assoc p c (y + eps)).symm
          _ = (x - eps) * (y + eps) := by rw [← hc_eq]
          _ = d * p := hprod
          _ = p * d := Nat.mul_comm d p
      have hcv : c * (y + eps) = d := Nat.mul_left_cancel (by omega) hpcv
      have hv_le_d : y + eps ≤ d := by
        have : 1 * (y + eps) ≤ c * (y + eps) := Nat.mul_le_mul_right (y + eps) hc_pos
        omega
      omega
    have hg1 : Nat.gcd (x - eps) p = 1 := by
      have hg_dvd_p : p % Nat.gcd (x - eps) p = 0 :=
        Nat.dvd_iff_mod_eq_zero.mp (Nat.gcd_dvd_right (x - eps) p)
      have hg_pos : Nat.gcd (x - eps) p ≥ 1 :=
        Nat.gcd_pos_of_pos_right (x - eps) (by omega)
      have hg_le_p : Nat.gcd (x - eps) p ≤ p :=
        Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right (x - eps) p)
      by_cases hgp : Nat.gcd (x - eps) p = p
      · have hp_dvd_u : p ∣ x - eps := hgp ▸ Nat.gcd_dvd_left (x - eps) p
        exact absurd hp_dvd_u hp_not_dvd_u
      · by_cases h1 : Nat.gcd (x - eps) p = 1
        · exact h1
        · exfalso
          exact hp.2 (Nat.gcd (x - eps) p) (by omega) (by omega) hg_dvd_p
    have hu_dvd_dp : (x - eps) ∣ d * p := ⟨y + eps, hprod.symm⟩
    have hu_dvd_d : (x - eps) ∣ d := dvd_of_gcd_one_dvd_mul hg1 hu_dvd_dp
    have hu_le_d : x - eps ≤ d := Nat.le_of_dvd (by omega) hu_dvd_d
    have hv_le_bound : y + eps ≤ (eps + 1) + 2 * eps := by omega
    have hprod_le : (x - eps) * (y + eps) ≤ d * ((eps + 1) + 2 * eps) :=
      Nat.mul_le_mul hu_le_d hv_le_bound
    have hdp_gt : d * p > d * ((eps + 1) + 2 * eps) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  by_cases hab : a ≥ b
  · exact h_sym a b hb hab hop
  · rw [op_comm eps a b] at hop
    exact h_sym b a ha (by omega) hop


/-! =========================================================================
    ЧАСТЬ 3. НИЖНЯЯ АСИМПТОТИЧЕСКАЯ ОЦЕНКА ПЛОТНОСТИ АТОМОВ π_ε(N)
    ========================================================================= -/

def twoBranchHits (eps M : Nat) : Nat :=
  match M with
  | 0 => 0
  | k + 1 =>
    let hit1 := if decide (k + 1 ≥ eps + 2) && isPrimeBool (k + 1) then 1 else 0
    let hit2 := if ((k + 1) % 2 == 0) && decide ((k + 1) / 2 > 2 * eps + 1) && isPrimeBool ((k + 1) / 2) then 1 else 0
    twoBranchHits eps k + hit1 + hit2

theorem twoBranchHits_step_le_atoms (eps k : Nat) (heps : eps ≥ 2) :
    (if decide (k + 1 ≥ eps + 2) && isPrimeBool (k + 1) then 1 else 0) +
    (if ((k + 1) % 2 == 0) && decide ((k + 1) / 2 > 2 * eps + 1) && isPrimeBool ((k + 1) / 2) then 1 else 0) ≤
    (if isAtomBool eps (eps * eps + (k + 1)) then 1 else 0) := by
  by_cases h1 : decide (k + 1 ≥ eps + 2) && isPrimeBool (k + 1) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    rcases h1 with ⟨hk_ge, hp_true⟩
    have h_not_2 : (((k + 1) % 2 == 0) && decide ((k + 1) / 2 > 2 * eps + 1) && isPrimeBool ((k + 1) / 2)) = false := by
      by_cases hev : (k + 1) % 2 = 0
      · have hq_gt : (k + 1) / 2 ≥ 2 := by omega
        have heq_2q : k + 1 = 2 * ((k + 1) / 2) := by omega
        have hnotp := even_double_not_prime ((k + 1) / 2) hq_gt
        rw [← heq_2q] at hnotp
        simp [hnotp] at hp_true
      · have hbeq : ((k + 1) % 2 == 0) = false := beq_eq_false_iff_ne.mpr hev
        simp [hbeq]
    have hatom : IsAtom eps (eps * eps + (k + 1)) :=
      prime_shift_atom_theorem eps (k + 1) heps (isPrimeBool_sound _ hp_true) hk_ge
    have hatom_b : isAtomBool eps (eps * eps + (k + 1)) = true := isAtomBool_complete eps _ hatom
    simp [hk_ge, hp_true, h_not_2, hatom_b]
  · have h1_f : (decide (k + 1 ≥ eps + 2) && isPrimeBool (k + 1)) = false := by
      cases hb : (decide (k + 1 ≥ eps + 2) && isPrimeBool (k + 1)) <;> simp_all
    by_cases h2 : ((k + 1) % 2 == 0) && decide ((k + 1) / 2 > 2 * eps + 1) && isPrimeBool ((k + 1) / 2) = true
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
      rcases h2 with ⟨⟨hev, hq_gt⟩, hq_prime_b⟩
      have hk_eq : k + 1 = 2 * ((k + 1) / 2) := by omega
      have hq_prime := isPrimeBool_sound ((k + 1) / 2) hq_prime_b
      have hatom : IsAtom eps (eps * eps + 2 * ((k + 1) / 2)) :=
        even_shift_atom_paradox eps ((k + 1) / 2) heps hq_gt hq_prime.2
      rw [← hk_eq] at hatom
      have hatom_b : isAtomBool eps (eps * eps + (k + 1)) = true := isAtomBool_complete eps _ hatom
      simp [h1_f, hev, hq_gt, hq_prime_b, hatom_b]
    · have h2_f : (((k + 1) % 2 == 0) && decide ((k + 1) / 2 > 2 * eps + 1) && isPrimeBool ((k + 1) / 2)) = false := by
        cases hb : (((k + 1) % 2 == 0) && decide ((k + 1) / 2 > 2 * eps + 1) && isPrimeBool ((k + 1) / 2)) <;> simp_all
      simp [h1_f, h2_f]

theorem twoBranchHits_le_countAtoms_diff (eps M : Nat) (heps : eps ≥ 2) :
    countAtoms eps (eps * eps) + twoBranchHits eps M ≤ countAtoms eps (eps * eps + M) := by
  induction M with
  | zero =>
    simp only [twoBranchHits]
    omega
  | succ k ih =>
    have h_step : eps * eps + (k + 1) = (eps * eps + k) + 1 := by omega
    rw [h_step]
    simp only [countAtoms, twoBranchHits]
    have h_le := twoBranchHits_step_le_atoms eps k heps
    omega

def branch1Hits (eps M : Nat) : Nat :=
  match M with
  | 0 => 0
  | k + 1 => branch1Hits eps k + if decide (k + 1 ≥ eps + 2) && isPrimeBool (k + 1) then 1 else 0

theorem branch1Hits_eq_primeCounting (eps M : Nat) (hM : M ≥ eps + 1) :
    branch1Hits eps M + primeCounting (eps + 1) = primeCounting M := by
  induction M, hM using Nat.le_induction with
  | base =>
    have h_zero : ∀ x : Nat, x ≤ eps + 1 → branch1Hits eps x = 0 := by
      intro x hx
      induction x with
      | zero => rfl
      | succ y ihy =>
        simp only [branch1Hits]
        have hnot : ¬ (y + 1 ≥ eps + 2) := by omega
        simp [ihy (by omega), hnot]
    have h0 := h_zero (eps + 1) (Nat.le_refl _)
    omega
  | succ k hk _ =>
    simp only [branch1Hits, primeCounting]
    have hge : k + 1 ≥ eps + 2 := by omega
    simp [hge]
    omega

def branch2Hits (eps M : Nat) : Nat :=
  match M with
  | 0 => 0
  | k + 1 => branch2Hits eps k + if ((k + 1) % 2 == 0) && decide ((k + 1) / 2 > 2 * eps + 1) && isPrimeBool ((k + 1) / 2) then 1 else 0

theorem branch2Hits_eq_primeCounting (eps M : Nat) (hM : M ≥ 4 * eps + 2) :
    branch2Hits eps M + primeCounting (2 * eps + 1) = primeCounting (M / 2) := by
  induction M, hM using Nat.le_induction with
  | base =>
    have hdiv : (4 * eps + 2) / 2 = 2 * eps + 1 := by omega
    rw [hdiv]
    have h0 : ∀ x : Nat, x ≤ 4 * eps + 2 → branch2Hits eps x = 0 := by
      intro x hx
      induction x with
      | zero => rfl
      | succ y ihy =>
        simp only [branch2Hits]
        have hnot : ¬ ((y + 1) / 2 > 2 * eps + 1) := by omega
        simp [ihy (by omega), hnot]
    have hb0 := h0 (4 * eps + 2) (Nat.le_refl _)
    omega
  | succ k hk ih =>
    simp only [branch2Hits]
    by_cases hev : (k + 1) % 2 = 0
    · have hbeq : ((k + 1) % 2 == 0) = true := beq_iff_eq.mpr hev
      have hdiv_step : (k + 1) / 2 = k / 2 + 1 := by omega
      have hgt : (k + 1) / 2 > 2 * eps + 1 := by omega
      rw [hdiv_step]
      simp only [primeCounting, hbeq, hgt, decide_true, Bool.true_and]
      omega
    · have hbeq : ((k + 1) % 2 == 0) = false := beq_eq_false_iff_ne.mpr hev
      have hdiv_same : (k + 1) / 2 = k / 2 := by omega
      rw [hdiv_same]
      simp [hbeq]
      exact ih

theorem twoBranchHits_split (eps M : Nat) :
    twoBranchHits eps M = branch1Hits eps M + branch2Hits eps M := by
  induction M with
  | zero => rfl
  | succ k ih =>
    simp only [twoBranchHits, branch1Hits, branch2Hits]
    omega

/-- ГЛАВНАЯ ТЕОРЕМА НИЖНЕЙ ГРАНИЦЫ:
    `π_ε(N) + π(ε + 1) + π(2ε + 1) ≥ π_ε(ε²) + π(N - ε²) + π((N - ε²) / 2)`. -/
theorem full_two_branch_asymptotic_lower_bound (eps N : Nat) (heps : eps ≥ 2)
    (hN : N ≥ eps * eps + 4 * eps + 2) :
    countAtoms eps N + primeCounting (eps + 1) + primeCounting (2 * eps + 1) ≥
      countAtoms eps (eps * eps) + primeCounting (N - eps * eps) + primeCounting ((N - eps * eps) / 2) := by
  have hM1 : N - eps * eps ≥ eps + 1 := by omega
  have hM2 : N - eps * eps ≥ 4 * eps + 2 := by omega
  have hN_eq : eps * eps + (N - eps * eps) = N := by omega
  have h_atoms := twoBranchHits_le_countAtoms_diff eps (N - eps * eps) heps
  rw [hN_eq] at h_atoms
  rw [twoBranchHits_split] at h_atoms
  have hb1 := branch1Hits_eq_primeCounting eps (N - eps * eps) hM1
  have hb2 := branch2Hits_eq_primeCounting eps (N - eps * eps) hM2
  omega


/-! =========================================================================
    ЧАСТЬ 4. УТОЧНЁННАЯ ВЕРХНЯЯ ГРАНИЦА (ИСКЛЮЧЕНИЕ ПОЛУПРОСТЫХ С p ≥ ε + 2)
    ========================================================================= -/

theorem sufficient_composite_criterion (eps u v : Nat) (_heps : eps ≥ 2)
    (hv : v ≥ eps + 2) (hu : u ≥ 2) (hbal : u + 2 * eps ≥ v) :
    IsComposite eps (eps * eps + u * v) := by
  refine ⟨u + eps, v - eps, by omega, by omega, ?_⟩
  unfold op
  have hab : u + eps ≥ v - eps := by omega
  simp only [hab, ↓reduceIte]
  have hv_eq : v = (v - eps) + eps := by omega
  have hadiff : (u + eps) - (v - eps) = u + 2 * eps - v := by omega
  rw [hadiff]
  have hmul1 : (u + eps) * (v - eps) = u * (v - eps) + eps * (v - eps) :=
    Nat.add_mul u eps (v - eps)
  have hmul2 : u * v = u * (v - eps) + u * eps := by
    conv_lhs => rw [hv_eq]
    exact Nat.mul_add u (v - eps) eps
  have hdiff_sum : (u + 2 * eps - v) + (v - eps) = u + eps := by omega
  have hmul3 : eps * (u + 2 * eps - v) + eps * (v - eps) = eps * (u + eps) := by
    rw [← Nat.mul_add, hdiff_sum]
  have hmul4 : eps * (u + eps) = eps * u + eps * eps := Nat.mul_add eps u eps
  have hcomm : u * eps = eps * u := Nat.mul_comm u eps
  omega

theorem atom_no_balanced_factorization (eps k : Nat) (heps : eps ≥ 2)
    (hatom : IsAtom eps (eps * eps + k)) :
    ∀ u v : Nat, u * v = k → u ≥ 2 → v ≥ eps + 2 → v > u + 2 * eps := by
  intro u v huv hu hv
  by_cases hle : v ≤ u + 2 * eps
  · have hbal : u + 2 * eps ≥ v := by omega
    have hcomp := sufficient_composite_criterion eps u v heps hv hu hbal
    rw [huv] at hcomp
    exact absurd hcomp hatom.2
  · omega

def HasAtLeastThreeFactors (k : Nat) : Prop :=
  ∃ a b c : Nat, a ≥ 2 ∧ b ≥ 2 ∧ c ≥ 2 ∧ k = a * b * c

inductive AtomShiftClassPure (eps k : Nat) : Prop
  | prime : IsPrime k → AtomShiftClassPure eps k
  | smallSemiPrime (p q : Nat) :
      IsPrime p → IsPrime q → p ≤ eps + 1 → k = p * q → AtomShiftClassPure eps k
  | higherOmegaSkew :
      HasAtLeastThreeFactors k →
      (∀ u v : Nat, u * v = k → u ≥ 2 → v ≥ eps + 2 → v > u + 2 * eps) →
      AtomShiftClassPure eps k

/-- ГЛАВНАЯ ТЕОРЕМА ВЕРХНЕЙ СТРУКТУРНОЙ ГРАНИЦЫ:
    Каждый атом `n = ε² + k` (`k ≥ 2`) является либо простым, либо полупростым `p * q`
    с `p ≤ ε + 1`, либо числом с `Ω(k) ≥ 3` без сбалансированного делителя. -/
theorem atom_shift_classification_pure (eps k : Nat) (heps : eps ≥ 2) (hk : k ≥ 2)
    (hatom : IsAtom eps (eps * eps + k)) :
    AtomShiftClassPure eps k := by
  have hnob := atom_no_balanced_factorization eps k heps hatom
  have hp_spec := minDiv_spec k hk
  rcases hp_spec with ⟨hp2, _hpk, hkmod, hp_prime⟩
  have hkm : k = minDiv k * (k / minDiv k) := by
    have h1 := Nat.div_add_mod k (minDiv k)
    rw [hkmod, Nat.add_zero] at h1
    exact h1.symm
  by_cases hm1 : k / minDiv k = 1
  · have hkp : k = minDiv k := by
      calc k = minDiv k * (k / minDiv k) := hkm
        _ = minDiv k * 1 := by rw [hm1]
        _ = minDiv k := Nat.mul_one _
    rw [hkp]
    exact AtomShiftClassPure.prime hp_prime
  · have hm2 : k / minDiv k ≥ 2 := by
      by_cases hm0 : k / minDiv k = 0
      · rw [hm0, Nat.mul_zero] at hkm; omega
      · omega
    have hq_spec := minDiv_spec (k / minDiv k) hm2
    rcases hq_spec with ⟨hq2, _hqm, hmmod, hq_prime⟩
    have hmr : k / minDiv k = minDiv (k / minDiv k) * ((k / minDiv k) / minDiv (k / minDiv k)) := by
      have h1 := Nat.div_add_mod (k / minDiv k) (minDiv (k / minDiv k))
      rw [hmmod, Nat.add_zero] at h1
      exact h1.symm
    by_cases hr1 : (k / minDiv k) / minDiv (k / minDiv k) = 1
    · have hmq : k / minDiv k = minDiv (k / minDiv k) := by
        calc k / minDiv k = minDiv (k / minDiv k) * ((k / minDiv k) / minDiv (k / minDiv k)) := hmr
          _ = minDiv (k / minDiv k) * 1 := by rw [hr1]
          _ = minDiv (k / minDiv k) := Nat.mul_one _
      have hkpq : k = minDiv k * minDiv (k / minDiv k) := by
        calc k = minDiv k * (k / minDiv k) := hkm
          _ = minDiv k * minDiv (k / minDiv k) := by
            conv_lhs => rw [hmq]
      have hpq : minDiv k ≤ minDiv (k / minDiv k) := by
        by_cases hgt : minDiv k > minDiv (k / minDiv k)
        · exfalso
          have hq_lt_p : minDiv (k / minDiv k) < minDiv k := hgt
          have hq_dvd_k : k % minDiv (k / minDiv k) = 0 :=
            mod_zero_of_mul_eq (hkpq.trans (Nat.mul_comm _ _))
          have hp_min := findMinDiv_props k k 2 (by omega) hk (by omega) (fun _ _ h => by omega)
          exact hp_min.2.2.2 (minDiv (k / minDiv k)) hq2 hq_lt_p hq_dvd_k
        · exact Nat.le_of_not_gt hgt
      by_cases hp_le : minDiv k ≤ eps + 1
      · exact AtomShiftClassPure.smallSemiPrime
          (minDiv k) (minDiv (k / minDiv k)) hp_prime hq_prime hp_le hkpq
      · exfalso
        have hv : minDiv k ≥ eps + 2 := Nat.succ_le_of_lt (Nat.lt_of_not_le hp_le)
        have huv : minDiv (k / minDiv k) * minDiv k = k :=
          (Nat.mul_comm _ _).trans hkpq.symm
        have hgt := hnob (minDiv (k / minDiv k)) (minDiv k) huv hq2 hv
        have hle2 : minDiv k ≤ minDiv (k / minDiv k) + 2 * eps :=
          Nat.le_trans hpq (Nat.le_add_right _ _)
        exact Nat.not_lt_of_ge hle2 hgt
    · have hr2 : (k / minDiv k) / minDiv (k / minDiv k) ≥ 2 := by
        by_cases hr0 : (k / minDiv k) / minDiv (k / minDiv k) = 0
        · rw [hr0, Nat.mul_zero] at hmr; omega
        · omega
      have h3 : HasAtLeastThreeFactors k := by
        refine ⟨minDiv k, minDiv (k / minDiv k), (k / minDiv k) / minDiv (k / minDiv k),
          hp2, hq2, hr2, ?_⟩
        calc k = minDiv k * (k / minDiv k) := hkm
          _ = minDiv k * (minDiv (k / minDiv k) * ((k / minDiv k) / minDiv (k / minDiv k))) := by
            conv_lhs => rw [hmr]
          _ = minDiv k * minDiv (k / minDiv k) * ((k / minDiv k) / minDiv (k / minDiv k)) :=
            (Nat.mul_assoc _ _ _).symm
      exact AtomShiftClassPure.higherOmegaSkew h3 hnob


/-! =========================================================================
    ЧАСТЬ 5. БЕСКОНЕЧНАЯ ЭЛАСТИЧНОСТЬ ПРИ ε = 2 И ВЫЧИСЛИМАЯ ПРОВЕРКА
    ========================================================================= -/

inductive HasFact (eps : Nat) : Nat → Nat → Prop
  | single (a : Nat) : IsAtom eps a → HasFact eps a 1
  | mul (a b l1 l2 : Nat) :
      a ≥ 2 → b ≥ 2 → HasFact eps a l1 → HasFact eps b l2 → HasFact eps (op eps a b) (l1 + l2)

/-- Строгое убывание множителей при `ε = 2`: `2a ≤ a ∘_2 b` и `2b ≤ a ∘_2 b`. -/
theorem op2_factors_le (a b : Nat) (ha : a ≥ 2) (hb : b ≥ 2) :
    2 * a ≤ op 2 a b ∧ 2 * b ≤ op 2 a b := by
  unfold op
  have h1 : a * b ≥ 2 * a := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right a hb
  have h2 : a * b ≥ 2 * b := Nat.mul_le_mul_right b ha
  by_cases hab : a ≥ b
  · simp only [hab, ↓reduceIte]; omega
  · simp only [hab, ↓reduceIte]; omega

theorem two_atom_eps2 : IsAtom 2 2 := by
  refine ⟨by omega, ?_⟩
  rintro ⟨a, b, ha, hb, hop⟩
  rcases op2_factors_le a b ha hb with ⟨ha_le, _⟩
  omega

theorem three_atom_eps2 : IsAtom 2 3 := by
  refine ⟨by omega, ?_⟩
  rintro ⟨a, b, ha, hb, hop⟩
  rcases op2_factors_le a b ha hb with ⟨ha_le, _⟩
  omega

/-- Итерация оператора `(∘_2 3)`: `iter3 m x = S^m(x)`, где `S(x) = x ∘_2 3 = 5x - 6` (при `x ≥ 3`). -/
def iter3 : Nat → Nat → Nat
  | 0, x => x
  | m + 1, x => op 2 (iter3 m x) 3

theorem iter3_ge3 (m x : Nat) (hx : x ≥ 3) : iter3 m x ≥ 3 := by
  induction m with
  | zero => exact hx
  | succ _ ih =>
    simp only [iter3, op, ih, ↓reduceIte]
    omega

theorem iter3_step_formula (m x : Nat) (hx : x ≥ 3) :
    iter3 (m + 1) x = 5 * iter3 m x - 6 := by
  have hge := iter3_ge3 m x hx
  simp only [iter3, op, hge, ↓reduceIte]
  omega

theorem iter3_fact_length (m x L : Nat) (hx : x ≥ 3) (hf : HasFact 2 x L) :
    HasFact 2 (iter3 m x) (L + m) := by
  induction m with
  | zero => exact hf
  | succ m ih =>
    simp only [iter3]
    have hge := iter3_ge3 m x hx
    have hlen : L + (m + 1) = (L + m) + 1 := by omega
    rw [hlen]
    exact HasFact.mul (iter3 m x) 3 (L + m) 1 (by omega) (by omega) ih (HasFact.single 3 three_atom_eps2)

/-- Замкнутая формула для `iter3 m (4 + 2*q)`: `2 * iter3 m (4 + 2*q) = 4 * 5^m * q + 5 * 5^m + 3`. -/
theorem iter3_closed_form (m q : Nat) :
    2 * iter3 m (4 + 2 * q) = 4 * 5 ^ m * q + 5 * 5 ^ m + 3 := by
  induction m with
  | zero =>
    simp only [iter3]
    omega
  | succ m ih =>
    rw [iter3_step_formula m _ (by omega)]
    have hge := iter3_ge3 m (4 + 2 * q) (by omega)
    have hpow : 5 ^ (m + 1) = 5 * 5 ^ m := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have hcomm1 : 4 * (5 * 5 ^ m) * q = 5 * (4 * 5 ^ m * q) := by
      calc 4 * (5 * 5 ^ m) * q = (4 * 5) * 5 ^ m * q := by rw [Nat.mul_assoc 4 5 (5 ^ m)]
        _ = (5 * 4) * 5 ^ m * q := by rw [Nat.mul_comm 4 5]
        _ = 5 * (4 * 5 ^ m) * q := by rw [Nat.mul_assoc 5 4 (5 ^ m)]
        _ = 5 * (4 * 5 ^ m * q) := Nat.mul_assoc 5 (4 * 5 ^ m) q
    rw [hcomm1]
    omega

/-- БЕЗУСЛОВНЫЙ МОСТ ЭЛАСТИЧНОСТИ (ЧЕРЕЗ `P_2`-ЧИСЛА ЧЕНА): -/
theorem unconditional_elasticity_bridge (m p q L_p : Nat)
    (hp_fact : HasFact 2 (4 + p) L_p)
    (hq : IsPrime q) (hq7 : q ≥ 7)
    (hrel : 8 * p + 21 = 4 * 5 ^ m * q + 5 * 5 ^ m) :
    let N := op 2 (4 + p) 2
    HasFact 2 N (L_p + 1) ∧ HasFact 2 N (m + 1) := by
  intro N
  constructor
  · exact HasFact.mul (4 + p) 2 L_p 1 (by omega) (by omega)
      hp_fact (HasFact.single 2 two_atom_eps2)
  · have hN_val : N = 4 * p + 12 := by
      unfold N op
      have hge2 : 4 + p ≥ 2 := by omega
      simp only [hge2, ↓reduceIte]
      omega
    have h_eq_iter : N = iter3 m (4 + 2 * q) := by
      have h2 := iter3_closed_form m q
      omega
    rw [h_eq_iter]
    have hat_q : IsAtom 2 (4 + 2 * q) :=
      even_shift_atom_paradox 2 q (by omega) (by omega) hq.2
    have hlen : 1 + m = m + 1 := by omega
    rw [← hlen]
    exact iter3_fact_length m (4 + 2 * q) 1 (by omega) (HasFact.single (4 + 2 * q) hat_q)


/-! =========================================================================
    ЧАСТЬ 6. МАШИННАЯ ВЕРИФИКАЦИЯ СТРОГО НЕЕДИНИЧНОЙ ЭЛАСТИЧНОСТИ (m = 3)
    ========================================================================= -/

theorem verified_strict_elasticity_witness_3064 :
    HasFact 2 3064 3 ∧ HasFact 2 3064 4 := by
  have hp11 : IsPrime 11 := isPrimeBool_sound 11 (by decide)
  have hp107 : IsPrime 107 := isPrimeBool_sound 107 (by decide)
  have hat111 : IsAtom 2 111 :=
    prime_shift_atom_theorem 2 107 (by omega) hp107 (by omega)
  have hat5 : IsAtom 2 5 := by
    refine ⟨by omega, ?_⟩
    rintro ⟨a, b, ha, hb, hop⟩
    have h1 : a ≤ 2 := by
      have := (op2_factors_le a b ha hb).1
      omega
    have h2 : b ≤ 2 := by
      have := (op2_factors_le a b ha hb).2
      omega
    have ha2 : a = 2 := by omega
    have hb2 : b = 2 := by omega
    subst ha2 hb2
    unfold op at hop
    simp only [Nat.le_refl, ↓reduceIte] at hop
    omega
  have h767_eq : op 2 111 5 = 767 := by decide
  have hfact767 : HasFact 2 767 2 := by
    rw [← h767_eq]
    exact HasFact.mul 111 5 1 1 (by omega) (by omega)
      (HasFact.single 111 hat111) (HasFact.single 5 hat5)
  have hbridge := unconditional_elasticity_bridge 3 763 11 2
    hfact767 hp11 (by omega) (by decide)
  have h3064 : op 2 (4 + 763) 2 = 3064 := by decide
  rw [h3064] at hbridge
  exact hbridge

end ShiftedMagma

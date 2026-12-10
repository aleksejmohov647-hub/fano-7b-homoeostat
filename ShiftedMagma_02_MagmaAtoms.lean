/-
  Модуль 2. Деформированная магма `(M, ∘_ε)`, сдвиговая факторизация,
  обе ветви атомов и обобщённая теорема о гармоническом сдвиге (критерий Плана).
-/

import ShiftedMagma_1_BasicPrimes

namespace ShiftedMagma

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

/-- Сдвиговое тождество: если `a ∘_ε b = ε² + k` при `a ≥ b ≥ 2` и `k ≥ 1`,
    то `a ≥ ε + 1` и `(a - ε)(b + ε) = k`. -/
theorem op_eq_shift_factors (eps k a b : Nat) (heps : eps ≥ 2) (hb : b ≥ 2) (hab : a ≥ b)
    (hk : k ≥ 1) (hop : op eps a b = eps * eps + k) :
    a ≥ eps + 1 ∧ (a - eps) * (b + eps) = k := by
  unfold op at hop
  simp only [hab, ↓reduceIte] at hop
  have ha_ge_eps : a ≥ eps := by
    by_cases hlt : a < eps
    · have ha_le : a ≤ eps - 1 := by omega
      have hprod_le : a * b ≤ (eps - 1) * b := Nat.mul_le_mul_right b ha_le
      have hdiff_le : eps * (a - b) ≤ eps * ((eps - 1) - b) :=
        Nat.mul_le_mul_left eps (by omega)
      have h1 : (eps - 1) * b + b = eps * b := by
        have hmul := Nat.add_mul (eps - 1) 1 b
        have he1 : (eps - 1) + 1 = eps := by omega
        rw [he1, Nat.one_mul] at hmul
        exact hmul.symm
      have h2 : eps * ((eps - 1) - b) + eps * b = eps * (eps - 1) := by
        rw [← Nat.mul_add]
        congr 1
        omega
      have h3 : eps * (eps - 1) + eps = eps * eps := by
        have hmul := Nat.mul_add eps (eps - 1) 1
        have he1 : (eps - 1) + 1 = eps := by omega
        rw [he1, Nat.mul_one] at hmul
        exact hmul.symm
      have hsum_le : a * b + eps * (a - b) ≤ eps * eps := by
        calc a * b + eps * (a - b)
          _ ≤ (eps - 1) * b + eps * ((eps - 1) - b) := Nat.add_le_add hprod_le hdiff_le
          _ ≤ (eps - 1) * b + b + eps * ((eps - 1) - b) := by omega
          _ = eps * b + eps * ((eps - 1) - b) := by rw [h1]
          _ = eps * ((eps - 1) - b) + eps * b := Nat.add_comm _ _
          _ = eps * (eps - 1) := h2
          _ ≤ eps * (eps - 1) + eps := by omega
          _ = eps * eps := h3
      omega
    · omega
  have ha_eq : a = (a - eps) + eps := by omega
  have hab_eq : a = (a - b) + b := by omega
  have hm1 : (a - eps) * (b + eps) = (a - eps) * b + (a - eps) * eps :=
    Nat.mul_add (a - eps) b eps
  have hm2 : a * b = (a - eps) * b + eps * b := by
    have htmp : ((a - eps) + eps) * b = (a - eps) * b + eps * b :=
      Nat.add_mul (a - eps) eps b
    rw [← ha_eq] at htmp
    exact htmp
  have hm3 : (a - eps) * eps + eps * eps = a * eps := by
    rw [← Nat.add_mul]
    congr 1
    exact Nat.sub_add_cancel ha_ge_eps
  have hm4 : a * eps = (a - b) * eps + b * eps := by
    have htmp : ((a - b) + b) * eps = (a - b) * eps + b * eps :=
      Nat.add_mul (a - b) b eps
    rw [← hab_eq] at htmp
    exact htmp
  have hc1 : (a - b) * eps = eps * (a - b) := Nat.mul_comm (a - b) eps
  have hc2 : b * eps = eps * b := Nat.mul_comm b eps
  have hid : (a - eps) * (b + eps) + eps * eps = a * b + eps * (a - b) := by
    calc (a - eps) * (b + eps) + eps * eps
      _ = ((a - eps) * b + (a - eps) * eps) + eps * eps := by rw [hm1]
      _ = (a - eps) * b + ((a - eps) * eps + eps * eps) := Nat.add_assoc _ _ _
      _ = (a - eps) * b + a * eps := by rw [hm3]
      _ = (a - eps) * b + ((a - b) * eps + b * eps) := by rw [hm4]
      _ = (a - eps) * b + (eps * (a - b) + eps * b) := by rw [hc1, hc2]
      _ = ((a - eps) * b + eps * b) + eps * (a - b) := by
          rw [Nat.add_comm (eps * (a - b)) (eps * b), ← Nat.add_assoc]
      _ = a * b + eps * (a - b) := by rw [← hm2]
  have hsum_eq : (a - eps) * (b + eps) + eps * eps = k + eps * eps := by
    rw [hid, hop, Nat.add_comm (eps * eps) k]
  have hprod : (a - eps) * (b + eps) = k := Nat.add_right_cancel hsum_eq
  have ha_ge : a ≥ eps + 1 := by
    by_cases hlt : a < eps + 1
    · have hsub0 : a - eps = 0 := by omega
      rw [hsub0, Nat.zero_mul] at hprod
      omega
    · omega
  exact ⟨ha_ge, hprod⟩

/-- Первая ветвь атомов: `ε² + p` является атомом для простого `p > 2ε + 1`. -/
theorem prime_shift_atom_theorem (eps p : Nat) (heps : eps ≥ 2)
    (hp : IsPrime p) (hp_gt : p > 2 * eps + 1) :
    IsAtom eps (eps * eps + p) := by
  refine ⟨by
    have : eps * eps ≥ 2 * 2 := Nat.mul_le_mul heps heps
    omega, ?_⟩
  rintro ⟨a, b, ha, hb, hop⟩
  rcases hp with ⟨hp2, hp_dvd⟩
  have h_sym (x y : Nat) (hy : y ≥ 2) (hxy : x ≥ y)
      (h_op : op eps x y = eps * eps + p) : False := by
    rcases op_eq_shift_factors eps p x y heps hy hxy (by omega) h_op with ⟨hx_ge, hprod⟩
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
  · have hba : b ≥ a := by omega
    rw [op_comm eps a b] at hop
    exact h_sym b a ha hba hop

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
  have hq_odd : q % 2 ≠ 0 := hq_dvd 2 (by omega) (by omega)
  have h_sym (x y : Nat) (hy : y ≥ 2) (hxy : x ≥ y)
      (h_op : op eps x y = eps * eps + 2 * q) : False := by
    rcases op_eq_shift_factors eps (2 * q) x y heps hy hxy (by omega) h_op with ⟨hx_ge, hprod⟩
    have hv_ge : y + eps ≥ eps + 2 := by omega
    have hu_pos : x - eps ≥ 1 := by omega
    by_cases hu1 : x - eps = 1
    · rw [hu1, Nat.one_mul] at hprod
      omega
    by_cases hu2 : x - eps = 2
    · rw [hu2] at hprod
      have hv_eq : y + eps = q := Nat.mul_left_cancel (by omega) hprod
      omega
    · have hu_ge3 : x - eps ≥ 3 := by omega
      by_cases huq : x - eps = q
      · rw [huq] at hprod
        have hq2 : q * (y + eps) = q * 2 := by
          rw [hprod, Nat.mul_comm 2 q]
        have hv_eq : y + eps = 2 := Nat.mul_left_cancel (by omega) hq2
        omega
      · by_cases hu2q : x - eps = 2 * q
        · rw [hu2q] at hprod
          have h2q1 : (2 * q) * (y + eps) = (2 * q) * 1 := by
            rw [hprod, Nat.mul_one]
          have hv_eq : y + eps = 1 := Nat.mul_left_cancel (by omega) h2q1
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
            have hqcv : q * (((x - eps) / q) * (y + eps)) = q * 2 := by
              calc q * (((x - eps) / q) * (y + eps))
                _ = (q * ((x - eps) / q)) * (y + eps) :=
                    (Nat.mul_assoc q ((x - eps) / q) (y + eps)).symm
                _ = (x - eps) * (y + eps) := by rw [← hq_u]
                _ = 2 * q := hprod
                _ = q * 2 := Nat.mul_comm 2 q
            have hcv : ((x - eps) / q) * (y + eps) = 2 := Nat.mul_left_cancel (by omega) hqcv
            rcases hdiv_cases : (x - eps) / q with _ | _ | c'
            · rw [hdiv_cases, Nat.mul_zero] at hq_u
              omega
            · rw [hdiv_cases, Nat.mul_one] at hq_u
              exact huq hq_u
            · have hc2 : (x - eps) / q ≥ 2 := by rw [hdiv_cases]; omega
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
  · have hba : b ≥ a := by omega
    rw [op_comm eps a b] at hop
    exact h_sym b a ha hba hop

/-- ОБОБЩЁННАЯ ТЕОРЕМА ГАРМОНИЧЕСКОГО СДВИГА (КРИТЕРИЙ ПЛАНА):
    Для любого множителя `1 ≤ d ≤ ε + 1` и любого простого `p > d * (ε + 1) + 2ε`
    элемент `ε² + d * p` является атомом магмы `(M, ∘_ε)`. -/
theorem harmonic_shift_atom_theorem (eps d p : Nat) (heps : eps ≥ 2)
    (hd1 : 1 ≤ d) (hd_le : d ≤ eps + 1)
    (hp : IsPrime p) (hp_gt : p > d * (eps + 1) + 2 * eps) :
    IsAtom eps (eps * eps + d * p) := by
  have hdp_pos : d * p ≥ 1 * 2 := Nat.mul_le_mul hd1 hp.1
  refine ⟨by
    have : eps * eps ≥ 2 * 2 := Nat.mul_le_mul heps heps
    omega, ?_⟩
  rintro ⟨a, b, ha, hb, hop⟩
  have h_sym (x y : Nat) (hy : y ≥ 2) (hxy : x ≥ y)
      (h_op : op eps x y = eps * eps + d * p) : False := by
    rcases op_eq_shift_factors eps (d * p) x y heps hy hxy (by omega) h_op with ⟨hx_ge, hprod⟩
    have hv_ge : y + eps ≥ eps + 2 := by omega
    have hu_ge : x - eps ≥ 1 := by omega
    have hbal : y + eps ≤ (x - eps) + 2 * eps := by omega
    have hp_not_dvd_u : ¬ (p ∣ x - eps) := by
      rintro ⟨c, hc_eq⟩
      have hc_pos : c ≥ 1 := by
        by_cases hc0 : c = 0
        · subst hc0
          rw [hc_eq, Nat.mul_zero, Nat.zero_mul] at hprod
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
    have hdist : d * ((eps + 1) + 2 * eps) = d * (eps + 1) + d * (2 * eps) :=
      Nat.mul_add d (eps + 1) (2 * eps)
    have hstep : eps + 1 ≤ d * (eps + 1) := by
      simpa using Nat.mul_le_mul_right (eps + 1) (show 1 ≤ d by omega)
    have hdp_gt : d * p > d * (eps + 1 + 2 * eps) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    rw [← hprod, hdist] at hdp_gt
    rw [hdist] at hprod_le
    omega


  by_cases hab : a ≥ b
  · exact h_sym a b hb hab hop
  · have hba : b ≥ a := by omega
    rw [op_comm eps a b] at hop
    exact h_sym b a ha hba hop

end ShiftedMagma

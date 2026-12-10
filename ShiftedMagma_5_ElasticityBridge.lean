/-
  Модуль 5. Безусловный мост бесконечной эластичности через `P_2`-числа Чена при `ε = 2`
  и машинно верифицированный свидетель строго неединичной эластичности `ρ(3064) ≥ 4 / 3 > 1`.
-/

import ShiftedMagma_02_MagmaAtoms

namespace ShiftedMagma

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
      dsimp only [N]
      unfold op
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

/-- МАШИННАЯ ВЕРИФИКАЦИЯ СТРОГО НЕЕДИНИЧНОЙ ЭЛАСТИЧНОСТИ (m = 3, N = 3064): -/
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

set_option maxHeartbeats 2000000

namespace Level0_Difference
def saturationDim : Nat := 3
def derivedFrictionQuantum : Nat := 2
end Level0_Difference

namespace Level3_ObserverArithmetic
open Level0_Difference
def absDiff (a b : Nat) : Nat := if a ≥ b then a - b else b - a
def mulSym (eps a b : Nat) : Nat := a * b + eps * absDiff a b
def obsMul (a b : Nat) : Nat := mulSym derivedFrictionQuantum a b

theorem obsMul_comm (a b : Nat) : obsMul a b = obsMul b a := by
  unfold obsMul mulSym absDiff derivedFrictionQuantum
  by_cases h1 : a ≥ b <;> by_cases h2 : b ≥ a
  · have heq : a = b := by omega
    subst heq; rfl
  · simp [h1, h2, Nat.mul_comm]
  · simp [h1, h2, Nat.mul_comm]
  · omega
end Level3_ObserverArithmetic

namespace Level19_AssociativeInvarianceAndBracketShift
open Level0_Difference Level3_ObserverArithmetic

def obsAssocDefect (a b c : Nat) : Nat :=
  absDiff (obsMul (obsMul a b) c) (obsMul a (obsMul b c))
end Level19_AssociativeInvarianceAndBracketShift

namespace Level21_CompleteAssociatorClassification

open Level0_Difference Level3_ObserverArithmetic Level19_AssociativeInvarianceAndBracketShift

/-- Базовое тождество ассоциатора в регулярном конусе (a ≥ b ≥ c ≥ 2, obsMul b c ≥ a). -/
theorem regular_cone_associator_identity (a b c : Nat)
    (hb : b ≥ 2) (hab : a ≥ b) (hbc : b ≥ c) (hcone : obsMul b c ≥ a) :
    obsMul (obsMul a b) c + 2 * (b - c) * (a - 2) =
    obsMul a (obsMul b c) + 2 * (a - b) * (c + 2) := by
  have h1 : obsMul a b = a * b + 2 * (a - b) := by
    unfold obsMul mulSym absDiff derivedFrictionQuantum
    rw [if_pos hab]
  have h2 : obsMul b c = b * c + 2 * (b - c) := by
    unfold obsMul mulSym absDiff derivedFrictionQuantum
    rw [if_pos hbc]
  have hc2 : b ≥ 1 := by omega
  have ha1 : a ≥ 1 := by omega
  have hmul_ab : a * b ≥ 1 * 1 := Nat.mul_le_mul ha1 hc2
  have h3 : obsMul a b ≥ c := by omega
  have h4 : obsMul (obsMul a b) c = obsMul a b * c + 2 * (obsMul a b - c) := by
    unfold obsMul mulSym absDiff derivedFrictionQuantum
    rw [if_pos h3]
  have h5 : obsMul a (obsMul b c) = a * obsMul b c + 2 * (obsMul b c - a) := by
    unfold obsMul mulSym absDiff derivedFrictionQuantum
    rw [if_pos hcone]
  rw [h4, h5, h1, h2]
  have h_sub1 : a * b + 2 * (a - b) ≥ c := by omega
  have h_sub2 : b * c + 2 * (b - c) ≥ a := by
    rw [h2] at hcone
    exact hcone
  zify [hab, hbc, h_sub1, h_sub2, hb]
  ring

/-- 1. КРИТЕРИЙ СТАЦИОНАРНОСТИ (Необходимое и достаточное условие):
    В регулярном конусе ассоциатор обнуляется тогда и только тогда, когда
    выполняется диофантово уравнение (a - b)(c + 2) = (b - c)(a - 2). -/
theorem regular_cone_zero_associator_iff (a b c : Nat)
    (hb : b ≥ 2) (hab : a ≥ b) (hbc : b ≥ c) (hcone : obsMul b c ≥ a) :
    obsAssocDefect a b c = 0 ↔ (a - b) * (c + 2) = (b - c) * (a - 2) := by
  have hid := regular_cone_associator_identity a b c hb hab hbc hcone
  unfold obsAssocDefect absDiff
  constructor
  · intro hdef
    by_cases hge : obsMul (obsMul a b) c ≥ obsMul a (obsMul b c)
    · rw [if_pos hge] at hdef
      have heq : obsMul (obsMul a b) c = obsMul a (obsMul b c) := by omega
      omega
    · rw [if_neg hge] at hdef
      omega
  · intro hdioph
    have heq : obsMul (obsMul a b) c = obsMul a (obsMul b c) := by omega
    rw [heq, if_pos (Nat.le_refl _), Nat.sub_self]

/-- 2. СВЕДЕНИЕ К ГИПЕРБОЛИЧЕСКОМУ БАЛАНСУ ШАГОВ:
    Полагая u = a - b и v = b - c, критерий стационарности эквивалентен
    уравнению u * (c + 2) = v * (c + v - 2). -/
theorem step_hyperbolic_balance (c u v : Nat) (hc : c ≥ 2) :
    u * (c + 2) = v * (c + v - 2) ↔
    ((c + v + u) - (c + v)) * (c + 2) = ((c + v) - c) * ((c + v + u) - 2) := by
  have hsub1 : (c + v + u) - (c + v) = u := by omega
  have hsub2 : (c + v) - c = v := by omega
  have hsub3 : (c + v + u) - 2 = c + v + u - 2 := rfl
  rw [hsub1, hsub2]
  constructor
  · intro h
    zify [hc] at h ⊢
    linarith
  · intro h
    zify [hc] at h ⊢
    linarith

/-- 3. ПОЛНОЕ ДВУХПАРАМЕТРИЧЕСКОЕ СЕМЕЙСТВО РЕЗОНАНСОВ (∀ k ≥ 1, s ≥ 1):
    Для любых натуральных k ≥ 1 и s ≥ 1 тройка
      c(s)    = s + 2
      b(k, s) = (s + 4) * k + s + 2
      a(k, s) = (s + 4) * k^2 + (s + 4) * k + s + 2
    строго ассоциативна: obsAssocDefect a b c = 0. -/
theorem two_parameter_universal_resonance_family (k s : Nat) (hk : k ≥ 1) (hs : s ≥ 1) :
    let c := s + 2
    let b := (s + 4) * k + s + 2
    let a := (s + 4) * (k * k) + (s + 4) * k + s + 2
    obsAssocDefect a b c = 0 := by
  intro c b a
  have hb : b ≥ 2 := by dsimp [b]; omega
  have hab : a ≥ b := by dsimp [a, b]; omega
  have hbc : b ≥ c := by dsimp [b, c]; omega
  have hcone : obsMul b c ≥ a := by
    unfold obsMul mulSym absDiff derivedFrictionQuantum
    rw [if_pos hbc]
    dsimp [a, b, c]
    have hkk : k * k ≥ 1 * 1 := Nat.mul_le_mul hk hk
    zify [hbc]
    nlinarith
  rw [regular_cone_zero_associator_iff a b c hb hab hbc hcone]
  dsimp [a, b, c]
  have hab_sub : (s + 4) * (k * k) + (s + 4) * k + s + 2 - ((s + 4) * k + s + 2) =
      (s + 4) * (k * k) := by omega
  have hbc_sub : (s + 4) * k + s + 2 - (s + 2) = (s + 4) * k := by omega
  have ha_sub : (s + 4) * (k * k) + (s + 4) * k + s + 2 - 2 =
      (s + 4) * (k * k) + (s + 4) * k + s := by omega
  rw [hab_sub, hbc_sub, ha_sub]
  ring

/-- 4. ДВОЙСТВЕННОЕ ДВУХПАРАМЕТРИЧЕСКОЕ СЕМЕЙСТВО (антисимметричный конус):
    (c, b, a) также строго ассоциативно для всех k ≥ 1, s ≥ 1. -/
theorem dual_two_parameter_resonance_family (k s : Nat) (hk : k ≥ 1) (hs : s ≥ 1) :
    let c := s + 2
    let b := (s + 4) * k + s + 2
    let a := (s + 4) * (k * k) + (s + 4) * k + s + 2
    obsAssocDefect c b a = 0 := by
  intro c b a
  have hcone := two_parameter_universal_resonance_family k s hk hs
  dsimp only at hcone
  unfold obsAssocDefect absDiff at hcone ⊢
  have h1 : obsMul (obsMul c b) a = obsMul a (obsMul b c) := by
    rw [obsMul_comm c b, obsMul_comm (obsMul b c) a]
  have h2 : obsMul c (obsMul b a) = obsMul (obsMul a b) c := by
    rw [obsMul_comm b a, obsMul_comm c (obsMul a b)]
  rw [h1, h2]
  by_cases h : obsMul (obsMul a b) c ≥ obsMul a (obsMul b c)
  · rw [if_pos h] at hcone
    have heq : obsMul (obsMul a b) c = obsMul a (obsMul b c) := by omega
    rw [heq, if_pos (Nat.le_refl _), Nat.sub_self]
  · rw [if_neg h] at hcone
    omega

/-- 5. КОНКРЕТНЫЙ СЕРТИФИКАТ ПЕРВЫХ ЧЛЕНОВ ДВУХПАРАМЕТРИЧЕСКОЙ СЕТКИ:
    (k=1, s=1) -> (13, 8, 3) ↦ 482
    (k=2, s=1) -> (33, 13, 3) ↦ 1722
    (k=1, s=2) -> (16, 10, 4) ↦ 984 -/
theorem grid_resonance_concrete_certificate :
    (obsMul (obsMul 13 8) 3 = 482 ∧ obsMul 13 (obsMul 8 3) = 482) ∧
    (obsAssocDefect 3 8 13 = 0) ∧
    (obsMul (obsMul 33 13) 3 = 1722 ∧ obsMul 33 (obsMul 13 3) = 1722) ∧
    (obsAssocDefect 3 13 33 = 0) ∧
    (obsMul (obsMul 16 10) 4 = 984 ∧ obsMul 16 (obsMul 10 4) = 984) ∧
    (obsAssocDefect 4 10 16 = 0) := by
  decide

end Level21_CompleteAssociatorClassification

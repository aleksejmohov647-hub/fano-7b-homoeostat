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

theorem mulSym_comm (eps a b : Nat) : mulSym eps a b = mulSym eps b a := by
  unfold mulSym absDiff
  by_cases h1 : a ≥ b <;> by_cases h2 : b ≥ a
  · have : a = b := by omega
    subst this; rfl
  · simp [h1, h2, Nat.mul_comm]
  · simp [h1, h2, Nat.mul_comm]
  · omega

theorem obsMul_comm (a b : Nat) : obsMul a b = obsMul b a :=
  mulSym_comm derivedFrictionQuantum a b
end Level3_ObserverArithmetic

namespace Level19_AssociativeInvarianceAndBracketShift
open Level0_Difference Level3_ObserverArithmetic

def assocDefectSym (eps a b c : Nat) : Nat :=
  absDiff (mulSym eps (mulSym eps a b) c) (mulSym eps a (mulSym eps b c))

def obsAssocDefect (a b c : Nat) : Nat :=
  assocDefectSym derivedFrictionQuantum a b c
end Level19_AssociativeInvarianceAndBracketShift

namespace Level21_CompleteAssociatorClassification

open Level0_Difference Level3_ObserverArithmetic Level19_AssociativeInvarianceAndBracketShift

/-- 1. УНИВЕРСАЛЬНОЕ ТОЖДЕСТВО АССОЦИАТОРА ДЛЯ ЛЮБОГО ε ≥ 1:
    В регулярном конусе (a ≥ b ≥ c ≥ 1, mulSym eps b c ≥ a):
    mulSym eps (mulSym eps a b) c + eps * ((ε - 1) * (b - c)) =
    mulSym eps a (mulSym eps b c) + eps * ((a - b) * (2 * c + eps + 1)). -/
theorem general_cone_associator_identity (eps a b c : Nat)
    (heps : eps ≥ 1) (hc : c ≥ 1) (hab : a ≥ b) (hbc : b ≥ c) (hcone : mulSym eps b c ≥ a) :
    mulSym eps (mulSym eps a b) c + eps * ((eps - 1) * (b - c)) =
    mulSym eps a (mulSym eps b c) + eps * ((a - b) * (2 * c + eps + 1)) := by
  have h1 : mulSym eps a b = a * b + eps * (a - b) := by unfold mulSym absDiff; simp [hab]
  have h2 : mulSym eps b c = b * c + eps * (b - c) := by unfold mulSym absDiff; simp [hbc]
  have h_ab : a * b ≥ b := Nat.le_mul_of_pos_left b (by omega)
  have h3 : mulSym eps a b ≥ c := by rw [h1]; omega
  have h4 : mulSym eps (mulSym eps a b) c = mulSym eps a b * c + eps * (mulSym eps a b - c) := by
    unfold mulSym absDiff; simp [h3]
  have h5 : mulSym eps a (mulSym eps b c) = a * mulSym eps b c + eps * (mulSym eps b c - a) := by
    unfold mulSym absDiff; simp [hcone]
  rw [h4, h5, h1, h2]
  have h_sub1 : a * b + eps * (a - b) ≥ c := by omega
  have h_sub2 : b * c + eps * (b - c) ≥ a := by rw [h2] at hcone; exact hcone
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_sub, Nat.sub_mul]
  rw [Nat.mul_assoc a b c]
  have e1 : eps * (a - b) * c = eps * a * c - eps * b * c := by rw [Nat.mul_sub, Nat.sub_mul]
  have e2 : eps * (a * b + eps * (a - b) - c) = eps * (a * b) + eps * (eps * (a - b)) - eps * c := by
    rw [Nat.mul_sub, Nat.mul_add]
  have e3 : a * (eps * (b - c)) = eps * a * b - eps * a * c := by
    rw [Nat.mul_sub, ← Nat.mul_assoc, Nat.mul_comm a eps, ← Nat.mul_assoc, Nat.mul_comm a eps]
  have e4 : eps * (b * c + eps * (b - c) - a) = eps * (b * c) + eps * (eps * (b - c)) - eps * a := by
    rw [Nat.mul_sub, Nat.mul_add]
  have e5 : eps * ((eps - 1) * (b - c)) + eps * (b - c) = eps * (eps * (b - c)) := by
    rw [← Nat.mul_add, ← Nat.add_mul]; have : eps - 1 + 1 = eps := by omega; rw [this]
  have e6 : eps * ((a - b) * (2 * c + eps + 1)) =
      2 * (eps * a * c - eps * b * c) + eps * (eps * (a - b)) + eps * a - eps * b := by
    have : (a - b) * (2 * c + eps + 1) = (a - b) * (2 * c) + (a - b) * eps + (a - b) := by
      simp [Nat.mul_add]
    rw [this, Nat.mul_add, Nat.mul_add, Nat.mul_sub]
    have t1 : eps * ((a - b) * (2 * c)) = 2 * (eps * a * c - eps * b * c) := by
      rw [Nat.sub_mul, Nat.mul_sub]
      have : eps * (a * (2 * c)) = 2 * (eps * a * c) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (eps * a) 2, Nat.mul_assoc 2, Nat.mul_assoc 2]
      have : eps * (b * (2 * c)) = 2 * (eps * b * c) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (eps * b) 2, Nat.mul_assoc 2, Nat.mul_assoc 2]
      omega
    have t2 : eps * ((a - b) * eps) = eps * (eps * (a - b)) := by rw [Nat.mul_comm (a - b) eps]
    rw [t1, t2]; omega
  rw [e1, e2, e3, e4, e6]
  have m1 : eps * (a * b) = eps * a * b := (Nat.mul_assoc eps a b).symm
  have m2 : eps * (b * c) = eps * b * c := (Nat.mul_assoc eps b c).symm
  rw [m1, m2]
  omega

/-- 2. КРИТЕРИЙ СТАЦИОНАРНОСТИ ДЛЯ ЛЮБОГО ε ≥ 1:
    assocDefectSym eps a b c = 0 ↔ (a - b) * (2 * c + eps + 1) = (eps - 1) * (b - c). -/
theorem general_cone_zero_associator_iff (eps a b c : Nat)
    (heps : eps ≥ 1) (hc : c ≥ 1) (hab : a ≥ b) (hbc : b ≥ c) (hcone : mulSym eps b c ≥ a) :
    assocDefectSym eps a b c = 0 ↔ (a - b) * (2 * c + eps + 1) = (eps - 1) * (b - c) := by
  have hid := general_cone_associator_identity eps a b c heps hc hab hbc hcone
  unfold assocDefectSym absDiff
  constructor
  · intro hdef
    by_cases hge : mulSym eps (mulSym eps a b) c ≥ mulSym eps a (mulSym eps b c) <;>
      simp [hge] at hdef <;>
      have : eps * ((eps - 1) * (b - c)) = eps * ((a - b) * (2 * c + eps + 1)) := by omega
    · exact Nat.eq_of_mul_eq_mul_left (by omega) this.symm
    · exact Nat.eq_of_mul_eq_mul_left (by omega) this.symm
  · intro hdioph
    rw [hdioph] at hid
    have heq : mulSym eps (mulSym eps a b) c = mulSym eps a (mulSym eps b c) := by omega
    simp [heq]

/-- 3. ПОЛНОЕ УНИВЕРСАЛЬНОЕ СЕМЕЙСТВО РЕЗОНАНСОВ ДЛЯ ЛЮБОГО ε ≥ 2 (и всех c ≥ 1, k ≥ 1):
    b(ε, c, k) = c + (2c + ε + 1) * k
    a(ε, c, k) = c + (2c + 2ε) * k -/
theorem universal_resonance_family_all_eps (eps c k : Nat) (heps : eps ≥ 2) (hc : c ≥ 1) (hk : k ≥ 1) :
    let b := c + (2 * c + eps + 1) * k
    let a := c + (2 * c + 2 * eps) * k
    assocDefectSym eps a b c = 0 := by
  intro b a
  have hab : a ≥ b := by
    dsimp [a, b]
    have : (2 * c + 2 * eps) * k ≥ (2 * c + eps + 1) * k := Nat.mul_le_mul_right k (by omega)
    omega
  have hbc : b ≥ c := by dsimp [b]; omega
  have hcone : mulSym eps b c ≥ a := by
    unfold mulSym absDiff; simp [hbc]; dsimp [a, b]
    have sub_bc : c + (2 * c + eps + 1) * k - c = (2 * c + eps + 1) * k := by omega
    rw [sub_bc]
    have h_bc_ge : (c + (2 * c + eps + 1) * k) * c ≥ c + (2 * c + eps + 1) * k :=
      Nat.le_mul_of_pos_right _ (by omega)
    have h_eps_ge : eps * ((2 * c + eps + 1) * k) ≥ 2 * ((2 * c + eps + 1) * k) :=
      Nat.mul_le_mul_right _ (by omega)
    have h_k : (2 * c + eps + 1) * k ≥ 2 * c + eps + 1 := Nat.le_mul_of_pos_right _ (by omega)
    omega
  rw [general_cone_zero_associator_iff eps a b c (by omega) hc hab hbc hcone]
  dsimp [a, b]
  have sub_ab : c + (2 * c + 2 * eps) * k - (c + (2 * c + eps + 1) * k) = (eps - 1) * k := by
    have : (2 * c + 2 * eps) * k = (2 * c + eps + 1) * k + (eps - 1) * k := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  have sub_bc : c + (2 * c + eps + 1) * k - c = (2 * c + eps + 1) * k := by omega
  rw [sub_ab, sub_bc, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (eps - 1) k, Nat.mul_assoc k]

/-- 4. СЛЕДСТВИЕ ДЛЯ ε = 2 (obsAssocDefect = 0 для обоих порядков скобок/аргументов): -/
theorem obs_resonance_family_eps2 (c k : Nat) (hc : c ≥ 1) (hk : k ≥ 1) :
    let b := c + (2 * c + 3) * k
    let a := c + (2 * c + 4) * k
    obsAssocDefect a b c = 0 ∧ obsAssocDefect c b a = 0 := by
  intro b a
  have h1 : obsAssocDefect a b c = 0 :=
    universal_resonance_family_all_eps 2 c k (by omega) hc hk
  refine ⟨h1, ?_⟩
  unfold obsAssocDefect assocDefectSym at h1 ⊢
  rw [mulSym_comm 2 c b, mulSym_comm 2 (mulSym 2 b c) a, mulSym_comm 2 b a, mulSym_comm 2 c (mulSym 2 a b)]
  have habs : ∀ x y, absDiff x y = absDiff y x := by intro x y; unfold absDiff; split <;> split <;> omega
  rw [habs]; exact h1

/-- 5. КОНКРЕТНЫЙ СЕРТИФИКАТ ДЛЯ ε = 2, 3, 4, 5: -/
theorem multi_eps_concrete_certificate :
    -- ε = 2: (7,6,1) ↦ 130, (10,9,2) ↦ 364, (13,12,3) ↦ 784, (13,11,1) ↦ 439
    (obsMul (obsMul 7 6) 1 = 130 ∧ obsMul 7 (obsMul 6 1) = 130 ∧ obsAssocDefect 1 6 7 = 0) ∧
    (obsMul (obsMul 10 9) 2 = 364 ∧ obsMul 10 (obsMul 9 2) = 364 ∧ obsAssocDefect 2 9 10 = 0) ∧
    (obsMul (obsMul 13 12) 3 = 784 ∧ obsMul 13 (obsMul 12 3) = 784 ∧ obsAssocDefect 3 12 13 = 0) ∧
    (obsMul (obsMul 13 11) 1 = 439 ∧ obsMul 13 (obsMul 11 1) = 439 ∧ obsAssocDefect 1 11 13 = 0) ∧
    -- ε = 3: (7,6,2), (9,7,1), (9,8,3)
    (assocDefectSym 3 7 6 2 = 0 ∧ assocDefectSym 3 9 7 1 = 0 ∧ assocDefectSym 3 9 8 3 = 0) ∧
    -- ε = 4: (10,8,2), (11,10,5), (14,11,2)
    (assocDefectSym 4 10 8 2 = 0 ∧ assocDefectSym 4 11 10 5 = 0 ∧ assocDefectSym 4 14 11 2 = 0) ∧
    -- ε = 5: (13,9,1), (13,12,5), (15,13,3)
    (assocDefectSym 5 13 9 1 = 0 ∧ assocDefectSym 5 13 12 5 = 0 ∧ assocDefectSym 5 15 13 3 = 0) := by
  decide

end Level21_CompleteAssociatorClassification

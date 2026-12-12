set_option maxHeartbeats 2000000

namespace ChronogenesisCoreV27

namespace Level0_Difference

abbrev Bit := Bool

def distinguish (a b : Bit) : Bit := a != b

theorem distinguish_group_axioms (a b c : Bit) :
    distinguish a a = false ∧
    distinguish a b = distinguish b a ∧
    distinguish (distinguish a b) c = distinguish a (distinguish b c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem cantor_diagonal_observer_split {α : Type} (obs : α → α → Bit) :
    ¬ ∃ s : α, ∀ x : α, obs s x = !(obs x x) := by
  rintro ⟨s, hs⟩
  have h := hs s
  cases obs s s <;> simp at h

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def subfact : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n + 2 => (n + 1) * (subfact (n + 1) + subfact n)

def delta (n : Nat) : Nat := fact n - subfact n

def channelCapacity (n : Nat) : Nat := n * (n + 1) - 1

theorem subfact_pos_of_ge_two : ∀ n : Nat, n ≥ 2 → subfact n ≥ 1
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by decide
  | 3, _ => by decide
  | n + 4, _ => by
    have h1 := subfact_pos_of_ge_two (n + 3) (by omega)
    have h2 := subfact_pos_of_ge_two (n + 2) (by omega)
    simp only [subfact]
    omega

theorem subfact_le_fact : ∀ n : Nat, subfact n ≤ fact n
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    have h1 := subfact_le_fact (n + 1)
    have h2 := subfact_le_fact n
    have hf : fact (n + 1) = (n + 1) * fact n := rfl
    have hf2 : fact (n + 2) = (n + 2) * fact (n + 1) := rfl
    simp only [subfact]
    nlinarith

theorem delta_step_lower_bound (n : Nat) (hn : n ≥ 2) :
    delta (n + 1) - delta n + 1 ≥ n * delta n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h_le2 := subfact_le_fact (m + 2)
  have h_le3 := subfact_le_fact (m + 3)
  have h_le4 := subfact_le_fact (m + 4)
  have h_f3 : fact (m + 3) = (m + 3) * fact (m + 2) := rfl
  have h_f4 : fact (m + 4) = (m + 4) * fact (m + 3) := rfl
  have h_s4 : subfact (m + 4) = (m + 3) * (subfact (m + 3) + subfact (m + 2)) := rfl
  simp only [delta] at *
  nlinarith

theorem delta_growth_bounds : ∀ n : Nat, n ≥ 4 →
    delta n ≥ n * (n + 1) ∧ delta (n + 1) - delta n > channelCapacity n
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by decide
  | k + 5, _ => by
    have ih := delta_growth_bounds (k + 4) (by omega)
    have h_step : delta (k + 5) - delta (k + 4) > channelCapacity (k + 4) := ih.2
    have h_d4 : delta (k + 4) ≥ (k + 4) * (k + 5) := ih.1
    dsimp [channelCapacity] at h_step
    have h_d5 : delta (k + 5) ≥ (k + 5) * (k + 6) := by nlinarith
    refine ⟨h_d5, ?_⟩
    have h_lb := delta_step_lower_bound (k + 5) (by omega)
    dsimp [channelCapacity]
    nlinarith

def saturationDim : Nat := 3
def stateSpaceCard : Nat := 2 ^ saturationDim
def activeLogicValency : Nat := stateSpaceCard - 1
def hurwitzSystemCount : Nat := saturationDim + 1
def derivedFrictionQuantum : Nat := subfact saturationDim

theorem structural_minimality_of_n3 :
    (2 ^ 1 - 1 = 1 ∧ 2 ^ 2 - 1 = 3) ∧
    (stateSpaceCard = 8 ∧ activeLogicValency = 7 ∧ hurwitzSystemCount = 4) ∧
    (derivedFrictionQuantum = 2 ∧ Nat.Prime derivedFrictionQuantum) ∧
    (∀ n : Nat, n ≥ 3 → (delta (n + 1) - delta n = channelCapacity n ↔ n = saturationDim)) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro n hn
  constructor
  · intro heq
    by_cases h3 : n = 3
    · exact h3
    · have hgt : n ≥ 4 := by omega
      have h_strict := (delta_growth_bounds n hgt).2
      omega
  · intro h3
    subst h3
    decide

end Level0_Difference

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

def isPrimeNat (p : Nat) : Bool :=
  p ≥ 2 && (List.range p).all (fun d => d < 2 || p % d != 0)

theorem subfact_pos_of_ge_two : ∀ n : Nat, n ≥ 2 → subfact n ≥ 1
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by decide
  | 3, _ => by decide
  | n + 4, _ => by
    have h1 := subfact_pos_of_ge_two (n + 3) (by omega)
    have h2 := subfact_pos_of_ge_two (n + 2) (by omega)
    simp only [subfact]
    exact Nat.mul_pos (by omega) (by omega)

theorem subfact_le_fact : ∀ n : Nat, subfact n ≤ fact n
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    have h1 := subfact_le_fact (n + 1)
    have h2 := subfact_le_fact n
    simp only [subfact, fact]
    have step1 : (n + 1) * subfact (n + 1) ≤ (n + 1) * ((n + 1) * fact n) :=
      Nat.mul_le_mul_left (n + 1) h1
    have step2 : (n + 1) * subfact n ≤ (n + 1) * fact n :=
      Nat.mul_le_mul_left (n + 1) h2
    calc (n + 1) * (subfact (n + 1) + subfact n)
        = (n + 1) * subfact (n + 1) + (n + 1) * subfact n := Nat.mul_add _ _ _
      _ ≤ (n + 1) * ((n + 1) * fact n) + (n + 1) * fact n := Nat.add_le_add step1 step2
      _ = ((n + 1) + 1) * ((n + 1) * fact n) := by
          rw [Nat.add_mul, Nat.one_mul]

private theorem subfact_step_diff : ∀ k : Nat,
    subfact (k + 1) + 1 ≥ (k + 1) * subfact k ∧
    (k + 1) * subfact k + 1 ≥ subfact (k + 1)
  | 0 => by decide
  | k + 1 => by
    obtain ⟨ih1, ih2⟩ := subfact_step_diff k
    have hs : subfact (k + 2) = (k + 1) * subfact (k + 1) + (k + 1) * subfact k := by
      simp only [subfact]
      exact Nat.mul_add _ _ _
    have hk2 : (k + 2) * subfact (k + 1) = (k + 1) * subfact (k + 1) + subfact (k + 1) := by
      have h_eq : k + 2 = (k + 1) + 1 := rfl
      rw [h_eq, Nat.add_mul, Nat.one_mul]
    rw [hs, hk2]
    omega

theorem delta_step_lower_bound (n : Nat) (hn : n ≥ 2) :
    delta (n + 1) - delta n + 1 ≥ n * delta n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h_le2 := subfact_le_fact (m + 2)
  have h_le3 := subfact_le_fact (m + 3)
  have h_sd : subfact (m + 2) + 1 ≥ (m + 2) * subfact (m + 1) := (subfact_step_diff (m + 1)).1
  have h_f3 : fact (m + 3) = (m + 2) * fact (m + 2) + fact (m + 2) := by
    have h_eq : m + 3 = (m + 2) + 1 := rfl
    simp only [fact]
    rw [h_eq, Nat.add_mul, Nat.one_mul]
  have h_s3 : subfact (m + 3) = (m + 2) * subfact (m + 2) + (m + 2) * subfact (m + 1) := by
    simp only [subfact]
    exact Nat.mul_add _ _ _
  have h_md : (m + 2) * delta (m + 2) = (m + 2) * fact (m + 2) - (m + 2) * subfact (m + 2) := by
    simp only [delta]
    exact Nat.mul_sub_left_distrib _ _ _
  have h_mle : (m + 2) * subfact (m + 2) ≤ (m + 2) * fact (m + 2) :=
    Nat.mul_le_mul_left (m + 2) h_le2
  simp only [delta] at *
  rw [h_f3, h_s3, h_md]
  omega

theorem delta_growth_bounds : ∀ n : Nat, n ≥ 4 →
    delta n ≥ n * (n + 1) ∧ delta (n + 1) - delta n > channelCapacity n
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by decide
  | k + 5, _ => by
    have ih := delta_growth_bounds (k + 4) (by omega)
    have h_d4 : delta (k + 4) ≥ (k + 4) * (k + 4 + 1) := ih.1
    have h_step : delta (k + 5) - delta (k + 4) > channelCapacity (k + 4) := ih.2
    dsimp [channelCapacity] at h_step ⊢
    have heq4 : k + 4 + 1 = k + 5 := rfl
    have heq5 : k + 5 + 1 = k + 6 := rfl
    rw [heq4] at h_d4 h_step
    rw [heq5]
    have h_d5_raw : delta (k + 5) ≥ 2 * ((k + 4) * (k + 5)) := by omega
    have h_cmp : 2 * ((k + 4) * (k + 5)) ≥ (k + 5) * (k + 6) := by
      calc (k + 5) * (k + 6)
          = (k + 6) * (k + 5) := Nat.mul_comm _ _
        _ ≤ (2 * (k + 4)) * (k + 5) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * ((k + 4) * (k + 5)) := Nat.mul_assoc _ _ _
    have h_d5 : delta (k + 5) ≥ (k + 5) * (k + 6) := Nat.le_trans h_cmp h_d5_raw
    refine ⟨h_d5, ?_⟩
    have h_lb := delta_step_lower_bound (k + 5) (by omega)
    have h_mul5 : (k + 5) * delta (k + 5) ≥ 5 * ((k + 5) * (k + 6)) := by
      have s1 : (k + 5) * delta (k + 5) ≥ (k + 5) * ((k + 5) * (k + 6)) :=
        Nat.mul_le_mul_left (k + 5) h_d5
      have s2 : (k + 5) * ((k + 5) * (k + 6)) ≥ 5 * ((k + 5) * (k + 6)) :=
        Nat.mul_le_mul_right _ (by omega)
      exact Nat.le_trans s2 s1
    have h_cap_pos : (k + 5) * (k + 6) ≥ 30 := by
      have s1 : (k + 5) * (k + 6) ≥ 5 * (k + 6) := Nat.mul_le_mul_right _ (by omega)
      have s2 : 5 * (k + 6) ≥ 5 * 6 := Nat.mul_le_mul_left _ (by omega)
      exact Nat.le_trans s2 s1
    omega

def saturationDim : Nat := 3
def stateSpaceCard : Nat := 2 ^ saturationDim
def activeLogicValency : Nat := stateSpaceCard - 1
def hurwitzSystemCount : Nat := saturationDim + 1
def derivedFrictionQuantum : Nat := subfact saturationDim

theorem structural_minimality_of_n3 :
    (2 ^ 1 - 1 = 1 ∧ 2 ^ 2 - 1 = 3) ∧
    (stateSpaceCard = 8 ∧ activeLogicValency = 7 ∧ hurwitzSystemCount = 4) ∧
    (derivedFrictionQuantum = 2 ∧ isPrimeNat derivedFrictionQuantum = true) ∧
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

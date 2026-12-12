namespace ChronogenesisCoreV29_AssociatorLaw

def absDiff (a b : Nat) : Nat := if a ≥ b then a - b else b - a
def obsMul (a b : Nat) : Nat := a * b + 2 * absDiff a b

private theorem obsMul_of_ge {a b : Nat} (hab : a ≥ b) :
    obsMul a b = a * b + 2 * (a - b) := by
  dsimp [obsMul, absDiff]
  split <;> omega

private theorem obsMul_ge_left {a b : Nat} (hb : b ≥ 2) :
    obsMul a b ≥ a := by
  have h1 : a * b ≥ a * 2 := Nat.mul_le_mul_left a hb
  dsimp [obsMul]
  omega

theorem associator_closed_form_ordered (a b c : Nat)
    (hc : c ≥ 2) (hab : a ≥ b) (hbc : b ≥ c) (h_dom : obsMul b c ≥ a) :
    obsMul (obsMul a b) c + 2 * (b - c) =
    obsMul a (obsMul b c) + 2 * (a - b) * (2 * c + 3) := by
  have hab_ge_b : obsMul a b ≥ b := by
    have hcomm : obsMul a b = obsMul b a := by
      dsimp [obsMul, absDiff]; rw [Nat.mul_comm a b]; split <;> split <;> omega
    rw [hcomm]
    exact obsMul_ge_left (by omega)
  have hab_ge_c : obsMul a b ≥ c := by omega
  rw [obsMul_of_ge hab_ge_c, obsMul_of_ge hab, obsMul_of_ge hbc]
  have h_dom' : b * c + 2 * (b - c) ≥ a := by
    rwa [obsMul_of_ge hbc] at h_dom
  have h_rhs_ge : obsMul a (b * c + 2 * (b - c)) =
      a * (b * c + 2 * (b - c)) + 2 * ((b * c + 2 * (b - c)) - a) := by
    dsimp [obsMul, absDiff]
    split <;> omega
  rw [h_rhs_ge]
  have h_sub_ab : 2 * (a - b) = 2 * a - 2 * b := Nat.mul_sub_left_distrib 2 a b
  have h_sub_bc : 2 * (b - c) = 2 * b - 2 * c := Nat.mul_sub_left_distrib 2 b c
  have h_lhs_mul : (a * b + 2 * (a - b)) * c = a * b * c + (2 * (a - b)) * c :=
    Nat.add_mul (a * b) (2 * (a - b)) c
  have h_rhs_mul : a * (b * c + 2 * (b - c)) = a * (b * c) + a * (2 * (b - c)) :=
    Nat.mul_add a (b * c) (2 * (b - c))
  rw [h_lhs_mul, h_rhs_mul, Nat.mul_assoc a b c]
  have h_lin1 : (2 * (a - b)) * c = 2 * (a * c) - 2 * (b * c) := by
    rw [h_sub_ab, Nat.sub_mul]
    have e1 : 2 * a * c = 2 * (a * c) := Nat.mul_assoc 2 a c
    have e2 : 2 * b * c = 2 * (b * c) := Nat.mul_assoc 2 b c
    rw [e1, e2]
  have h_lin2 : a * (2 * (b - c)) = 2 * (a * b) - 2 * (a * c) := by
    rw [h_sub_bc, Nat.mul_sub_left_distrib]
    have e1 : a * (2 * b) = 2 * (a * b) := by ac_rfl
    have e2 : a * (2 * c) = 2 * (a * c) := by ac_rfl
    rw [e1, e2]
  have h_lin3 : 2 * (a - b) * (2 * c + 3) = (2 * a - 2 * b) * (2 * c + 3) := by
    rw [h_sub_ab]
  have h_lin4 : (2 * a - 2 * b) * (2 * c + 3) =
      (4 * (a * c) + 6 * a) - (4 * (b * c) + 6 * b) := by
    rw [Nat.sub_mul, Nat.mul_add, Nat.mul_add]
    have m1 : 2 * a * (2 * c) = 4 * (a * c) := by
      have : 2 * a * (2 * c) = (2 * 2) * (a * c) := by ac_rfl
      simpa using this
    have m2 : 2 * a * 3 = 6 * a := by
      have : 2 * a * 3 = (2 * 3) * a := by ac_rfl
      simpa using this
    have m3 : 2 * b * (2 * c) = 4 * (b * c) := by
      have : 2 * b * (2 * c) = (2 * 2) * (b * c) := by ac_rfl
      simpa using this
    have m4 : 2 * b * 3 = 6 * b := by
      have : 2 * b * 3 = (2 * 3) * b := by ac_rfl
      simpa using this
    rw [m1, m2, m3, m4]
  rw [h_lin1]
  rw [h_lin2]
  rw [h_lin3]
  rw [h_lin4]
  rw [h_sub_ab]
  rw [h_sub_bc] at h_dom' ⊢
  have h_ac_bc : 2 * (a * c) ≥ 2 * (b * c) :=
    Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right c hab)
  have h_ab_ac : 2 * (a * b) ≥ 2 * (a * c) :=
    Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left a hbc)
  have h_4ac : 4 * (a * c) + 6 * a ≥ 4 * (b * c) + 6 * b := by
    have p1 : 4 * (a * c) ≥ 4 * (b * c) :=
      Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right c hab)
    omega
  generalize a * b * c = P at h_dom' ⊢
  generalize a * b = AB at h_ab_ac ⊢
  generalize b * c = BC at h_dom' h_ac_bc h_4ac ⊢
  generalize a * c = AC at h_ac_bc h_ab_ac h_4ac ⊢
  omega

end ChronogenesisCoreV29_AssociatorLaw

namespace ChronogenesisCoreV27_Block3

abbrev derivedFrictionQuantum : Nat := 2

def absDiff (a b : Nat) : Nat := if a ≥ b then a - b else b - a
def mulSym (eps a b : Nat) : Nat := a * b + eps * absDiff a b
def obsMul (a b : Nat) : Nat := mulSym derivedFrictionQuantum a b

theorem absDiff_comm (a b : Nat) : absDiff a b = absDiff b a := by
  dsimp [absDiff]; split <;> split <;> omega

theorem mulSym_comm (eps a b : Nat) : mulSym eps a b = mulSym eps b a := by
  dsimp [mulSym]; rw [Nat.mul_comm a b, absDiff_comm a b]

theorem mulSym_flexible (eps a b : Nat) :
    mulSym eps (mulSym eps a b) a = mulSym eps a (mulSym eps b a) := by
  rw [mulSym_comm eps b a, mulSym_comm eps (mulSym eps a b) a]

theorem mulSym_triple_mirror (eps a b c : Nat) :
    mulSym eps (mulSym eps c b) a = mulSym eps a (mulSym eps b c) := by
  rw [mulSym_comm eps c b, mulSym_comm eps (mulSym eps b c) a]

private theorem absDiff_of_ge {a b : Nat} (hab : a ≥ b) : absDiff a b = a - b := by
  dsimp [absDiff]; split <;> omega

theorem mulSym_shift_ge {eps a b : Nat} (hab : a ≥ b) (hae : a ≥ eps) :
    mulSym eps a b = (a - eps) * (b + eps) + eps * eps := by
  dsimp [mulSym]; rw [absDiff_of_ge hab]
  have hge1 : eps * b ≤ a * eps := by
    calc eps * b ≤ eps * a := Nat.mul_le_mul_left eps hab
      _ = a * eps := Nat.mul_comm eps a
  have hge2 : eps * b + eps * eps ≤ a * b + a * eps := by
    have h0 : eps * (b + eps) ≤ a * (b + eps) := Nat.mul_le_mul_right (b + eps) hae
    rw [Nat.mul_add a b eps, Nat.mul_add eps b eps] at h0; exact h0
  calc a * b + eps * (a - b)
      = a * b + (eps * a - eps * b) := by rw [Nat.mul_sub_left_distrib]
    _ = a * b + (a * eps - eps * b) := by rw [Nat.mul_comm eps a]
    _ = (a * b + a * eps) - eps * b := (Nat.add_sub_assoc hge1 (a * b)).symm
    _ = ((a * b + a * eps) + eps * eps) - (eps * b + eps * eps) :=
          (Nat.add_sub_add_right (a * b + a * eps) (eps * eps) (eps * b)).symm
    _ = ((a * b + a * eps) - (eps * b + eps * eps)) + eps * eps :=
          Nat.sub_add_comm hge2
    _ = (a - eps) * (b + eps) + eps * eps := by
          have hexp : (a - eps) * (b + eps) = (a * b + a * eps) - (eps * b + eps * eps) := by
            calc (a - eps) * (b + eps)
                = a * (b + eps) - eps * (b + eps) := Nat.mul_sub_right_distrib a eps (b + eps)
              _ = (a * b + a * eps) - (eps * b + eps * eps) := by
                    rw [Nat.mul_add a b eps, Nat.mul_add eps b eps]
          rw [hexp]

theorem unique_friction_quantum_off_diagonal (eps : Nat)
    (h_nontrivial : eps > 1) (h_bound : mulSym eps 2 1 ≤ 4) :
    eps = derivedFrictionQuantum := by
  dsimp [mulSym, absDiff, derivedFrictionQuantum] at *
  omega

theorem mulSym2_of_ge {a b : Nat} (hab : a ≥ b) (ha2 : a ≥ 2) :
    obsMul a b = (a - 2) * (b + 2) + 4 := by
  simpa [obsMul, derivedFrictionQuantum] using mulSym_shift_ge hab ha2

theorem mulSym2_of_lt {a b : Nat} (hab : a < b) (hb2 : b ≥ 2) :
    obsMul a b = (b - 2) * (a + 2) + 4 := by
  unfold obsMul
  rw [mulSym_comm]
  simpa [derivedFrictionQuantum] using mulSym_shift_ge (Nat.le_of_lt hab) hb2

end ChronogenesisCoreV27_Block3

/-- 1. Непрерывность на диагональном шве: вдоль `a = b` деформация зануляется (`a ∘_ε a = a²`). -/
theorem op_diagonal_seam (eps a : Nat) : op eps a a = a * a := by
  dsimp only [op, absDiff]
  simp only [Nat.sub_self, Nat.add_zero, Nat.mul_zero]

/-- 2. Дискретный лапласиан (вторая разность) поперек диагонального шва:
    при симметричном пересечении диагонали `(a - 1, a) → (a, a) → (a + 1, a)`
    вторая конечная разность равна строго `2 * ε`. -/
theorem op_seam_second_difference (eps a : Nat) (ha : 1 ≤ a) :
    op eps (a + 1) a + op eps (a - 1) a = 2 * op eps a a + 2 * eps := by
  have h1 : op eps (a + 1) a = (a + 1) * a + eps * ((a + 1) - a) :=
    op_ge eps (a + 1) a (by omega)
  have h2 : op eps (a - 1) a = (a - 1) * a + eps * (a - (a - 1)) :=
    op_le eps (a - 1) a (by omega)
  have h0 : op eps a a = a * a := op_diagonal_seam eps a
  rw [h1, h2, h0]
  have hd1 : (a + 1) - a = 1 := by omega
  have hd2 : a - (a - 1) = 1 := by omega
  rw [hd1, hd2]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
  simp only [Nat.add_sub_cancel_left]
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

/-- Вспомогательная монотонность: для любых `a ≤ b` выполнено `a ≤ a ∘_ε b`. -/
theorem le_op_left_of_le (eps a b : Nat) (hab : a ≤ b) : a ≤ op eps a b := by
  rw [op_le eps a b hab]
  rcases Nat.eq_zero_or_pos b with rfl | hbpos
  · omega
  · have hmul : a * 1 ≤ a * b := Nat.mul_le_mul_left a hbpos
    omega

/-- 3. Внутренняя карта для правой ассоциации в упорядоченном секторе `ε ≤ a ≤ b ≤ c`
    (без лишнего ограничения `1 ≤ c`): правая группировка никогда не пересекает шов. -/
theorem assocR_ordered_card (eps a b c : Nat) (ha : eps ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    assocR eps a b c = (a - eps) * ((b - eps) * (c + eps) + eps * eps + eps) + eps * eps := by
  dsimp only [assocR]
  have hb : eps ≤ b := Nat.le_trans ha hab
  have hb_le_bc : b ≤ op eps b c := le_op_left_of_le eps b c hbc
  have ha_le_bc : a ≤ op eps b c := Nat.le_trans hab hb_le_bc
  have heps_le_bc : eps ≤ op eps b c := Nat.le_trans ha ha_le_bc
  have h_bc_val : op eps b c = (b - eps) * (c + eps) + eps * eps :=
    shifted_factor_le eps b c hbc hb
  rw [shifted_factor_le eps a (op eps b c) ha_le_bc heps_le_bc, h_bc_val]

/-- 4. Двойственная карта для левой ассоциации (`ε ≤ a ≤ b ≤ c`):
    показывает расщепление формулы при переходе `op eps a b` через барьер `c`. -/
theorem assocL_ordered_cards (eps a b c : Nat) (ha : eps ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    (c ≤ op eps a b →
      assocL eps a b c = ((a - eps) * (b + eps) + eps * eps - eps) * (c + eps) + eps * eps) ∧
    (op eps a b ≤ c →
      assocL eps a b c = (c - eps) * ((a - eps) * (b + eps) + eps * eps + eps) + eps * eps) := by
  dsimp only [assocL]
  have hb : eps ≤ b := Nat.le_trans ha hab
  have hc : eps ≤ c := Nat.le_trans hb hbc
  have ha_le_ab : a ≤ op eps a b := le_op_left_of_le eps a b hab
  have heps_le_ab : eps ≤ op eps a b := Nat.le_trans ha ha_le_ab
  have h_ab_val : op eps a b = (a - eps) * (b + eps) + eps * eps :=
    shifted_factor_le eps a b hab hb
  refine ⟨?_, ?_⟩
  · intro hge
    rw [shifted_factor_ge eps (op eps a b) c hge heps_le_ab, h_ab_val]
  · intro hle
    rw [shifted_factor_le eps (op eps a b) c hle hc, h_ab_val]

end ShiftedMagma.DiagonalSeam

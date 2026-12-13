namespace ShiftedMagma.DiagonalSeam

/-! ### Блок 0. Базовые определения и фундаментальные свойства операции -/

def absDiff (a b : Nat) : Nat := (a - b) + (b - a)

def op (eps a b : Nat) : Nat := a * b + eps * absDiff a b

def assocL (eps a b c : Nat) : Nat := op eps (op eps a b) c
def assocR (eps a b c : Nat) : Nat := op eps a (op eps b c)

theorem absDiff_self (a : Nat) : absDiff a a = 0 := by
  unfold absDiff; omega

theorem absDiff_comm (a b : Nat) : absDiff a b = absDiff b a := by
  unfold absDiff; omega

theorem absDiff_add_right (a b s : Nat) : absDiff (a + s) (b + s) = absDiff a b := by
  unfold absDiff; omega

theorem op_comm (eps a b : Nat) : op eps a b = op eps b a := by
  dsimp only [op]
  rw [Nat.mul_comm a b, absDiff_comm]

theorem op_ge (eps a b : Nat) (h : b ≤ a) : op eps a b = a * b + eps * (a - b) := by
  dsimp only [op, absDiff]
  rw [Nat.sub_eq_zero_of_le h, Nat.add_zero]

theorem op_le (eps a b : Nat) (h : a ≤ b) : op eps a b = a * b + eps * (b - a) := by
  rw [op_comm, op_ge eps b a h, Nat.mul_comm b a]

theorem shifted_factor_ge (eps a b : Nat) (hge : b ≤ a) (ha : eps ≤ a) :
    op eps a b = (a - eps) * (b + eps) + eps * eps := by
  rw [op_ge eps a b hge]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
  simp only [Nat.add_sub_cancel_left]
  have h1 : (eps + k) * b + eps * (eps + k - b) + eps * b =
            (eps + k) * b + eps * ((eps + k - b) + b) := by
    rw [Nat.mul_add, Nat.add_assoc]
  rw [Nat.sub_add_cancel hge] at h1
  have h2 : (eps + k) * b + eps * (eps + k) =
            k * (b + eps) + eps * eps + eps * b := by
    rw [Nat.add_mul eps k b, Nat.mul_add eps eps k, Nat.mul_add k b eps,
        Nat.mul_comm eps k]
    omega
  rw [h2] at h1
  exact Nat.add_right_cancel h1

theorem shifted_factor_le (eps a b : Nat) (hle : a ≤ b) (hb : eps ≤ b) :
    op eps a b = (b - eps) * (a + eps) + eps * eps := by
  rw [op_comm]
  exact shifted_factor_ge eps b a hle hb

theorem op_min_max_factorization (eps a b : Nat) (ha : eps ≤ a) (hb : eps ≤ b) :
    op eps a b = (max a b - eps) * (min a b + eps) + eps * eps := by
  by_cases h : a ≤ b
  · rw [Nat.max_eq_right h, Nat.min_eq_left h]
    exact shifted_factor_le eps a b h hb
  · have hge : b ≤ a := Nat.le_of_not_le h
    rw [Nat.max_eq_left hge, Nat.min_eq_right hge]
    exact shifted_factor_ge eps a b hge ha

theorem le_op_left_of_one_le (eps a b : Nat) (hb : 1 ≤ b) : a ≤ op eps a b := by
  dsimp only [op]
  have hmul : a * 1 ≤ a * b := Nat.mul_le_mul_left a hb
  omega

theorem le_op_right_of_one_le (eps a b : Nat) (ha : 1 ≤ a) : b ≤ op eps a b := by
  rw [op_comm]
  exact le_op_left_of_one_le eps b a ha

theorem lt_op_left_of_two_le (eps a b : Nat) (ha : 1 ≤ a) (hb : 2 ≤ b) : a < op eps a b := by
  dsimp only [op]
  have hmul : a * 2 ≤ a * b := Nat.mul_le_mul_left a hb
  omega

/-! ### Блок 1–2. Геометрия диагонального шва (`a = b`) -/

/-- 1. Зануление деформации на диагонали: `a ∘_ε a = a²`. -/
theorem op_diagonal_seam (eps a : Nat) : op eps a a = a * a := by
  rw [op_ge eps a a (Nat.le_refl a), Nat.sub_self, Nat.mul_zero, Nat.add_zero]

/-- 2. Поперечная вторая разность поперёк диагонали равна строго `2 * ε`. -/
theorem op_seam_second_difference (eps a : Nat) (ha : 1 ≤ a) :
    op eps (a + 1) a + op eps (a - 1) a = 2 * op eps a a + 2 * eps := by
  rw [op_ge eps (a + 1) a (by omega),
      op_le eps (a - 1) a (by omega),
      op_diagonal_seam eps a]
  have hd1 : (a + 1) - a = 1 := by omega
  have hd2 : a - (a - 1) = 1 := by omega
  rw [hd1, hd2]
  simp only [Nat.mul_one, Nat.add_mul, Nat.sub_mul, Nat.one_mul]
  have ha2 : a ≤ a * a := Nat.le_mul_self a
  omega

/-- 3. Продольная трансляционная ковариантность вдоль диагонали: `(a + s) ∘_ε (b + s)`. -/
theorem op_diagonal_translation (eps a b s : Nat) :
    op eps (a + s) (b + s) = op eps a b + s * (a + b + s) := by
  dsimp only [op]
  rw [absDiff_add_right]
  have hmul : (a + s) * (b + s) = a * b + s * (a + b + s) := by
    rw [Nat.mul_add (a + s) b s, Nat.add_mul a s b, Nat.add_mul a s s]
    rw [Nat.mul_add s (a + b) s, Nat.mul_add s a b, Nat.mul_comm a s]
    omega
  rw [hmul]
  omega
/-! ### Блок 3–4. Секториальные замкнутые формы и дефект ассоциативности -/

/-- Вспомогательная лемма: монотонность слева `a ≤ a ∘_ε b` при `ε ≤ a ≤ b`. -/
theorem le_op_left_of_le (eps a b : Nat) (_ha : eps ≤ a) (hab : a ≤ b) :
    a ≤ op eps a b := by
  rcases Nat.eq_zero_or_pos b with rfl | hbpos
  · omega
  · exact le_op_left_of_one_le eps a b hbpos

/-- Вспомогательная симметрия: `(b - ε) * (a + ε) = (a - ε) * (b + ε)` при `ε ≤ a ≤ b`. -/
theorem sub_mul_add_symm (eps a b : Nat) (ha : eps ≤ a) (hab : a ≤ b) :
    (b - eps) * (a + eps) = (a - eps) * (b + eps) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hab
  have h1 : eps + u + v - eps = u + v := by
    rw [Nat.add_assoc, Nat.add_sub_cancel_left]
  rw [h1, Nat.add_sub_cancel_left]
  simp only [Nat.add_mul, Nat.mul_add]
  have hc1 : u * v = v * u := Nat.mul_comm u v
  have hc2 : v * eps = eps * v := Nat.mul_comm v eps
  have hc3 : u * eps = eps * u := Nat.mul_comm u eps
  rw [hc1, hc2, hc3]
  omega

/-- 4. Секториальная формула для правой ассоциации в упорядоченной области `ε ≤ a ≤ b ≤ c`:
    правая группировка не пересекает диагональный шов (`a ≤ b ∘_ε c`). -/
theorem assocR_ordered_closed_form (eps a b c : Nat) (ha : eps ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    assocR eps a b c = (a - eps) * ((b - eps) * (c + eps) + eps * eps + eps) + eps * eps := by
  dsimp only [assocR]
  have hb : eps ≤ b := Nat.le_trans ha hab
  have hc : eps ≤ c := Nat.le_trans hb hbc
  have ha_le_bc : a ≤ op eps b c := Nat.le_trans hab (le_op_left_of_le eps b c hb hbc)
  have h_bc_eq : op eps b c = (b - eps) * (c + eps) + eps * eps := by
    rw [shifted_factor_le eps b c hbc hc, sub_mul_add_symm eps b c hb hbc]
  have ha_le_expr : a ≤ (b - eps) * (c + eps) + eps * eps := by
    rwa [← h_bc_eq]
  rw [shifted_factor_le eps a (op eps b c) ha_le_bc (Nat.le_trans ha ha_le_bc),
      h_bc_eq,
      sub_mul_add_symm eps a ((b - eps) * (c + eps) + eps * eps) ha ha_le_expr]

/-- 5. Глобальная замкнутая форма для левой ассоциации при `ε ≤ a ≤ b` и любом `c`:
    справедлива как в надкритическом (`c ≤ a ∘_ε b`), так и в подкритическом (`a ∘_ε b ≤ c`) режиме. -/
theorem assocL_ordered_closed_form (eps a b c : Nat) (ha : eps ≤ a) (hab : a ≤ b) :
    assocL eps a b c = ((a - eps) * (b + eps) + eps * eps - eps) * (c + eps) + eps * eps := by
  dsimp only [assocL]
  have hb : eps ≤ b := Nat.le_trans ha hab
  have ha_le_ab : a ≤ op eps a b := le_op_left_of_le eps a b ha hab
  have heps_ab : eps ≤ op eps a b := Nat.le_trans ha ha_le_ab
  have h_ab_eq : op eps a b = (a - eps) * (b + eps) + eps * eps := by
    rw [shifted_factor_le eps a b hab hb, sub_mul_add_symm eps a b ha hab]
  rcases Nat.le_total c (op eps a b) with hge | hle
  · rw [shifted_factor_ge eps (op eps a b) c hge heps_ab, h_ab_eq]
  · have hc : eps ≤ c := Nat.le_trans heps_ab hle
    rw [shifted_factor_le eps (op eps a b) c hle hc,
        sub_mul_add_symm eps (op eps a b) c heps_ab hle,
        h_ab_eq]

/-- 6. Точная факторизованная формула дефекта ассоциативности во всей упорядоченной области
    `ε ≤ a ≤ b ≤ c`:
    `a ∘_ε (b ∘_ε c) - (a ∘_ε b) ∘_ε c = ε * (c - a) * (b - ε + 1)`. -/
theorem associator_ordered_closed_form (eps a b c : Nat) (ha : eps ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) :
    assocR eps a b c - assocL eps a b c = eps * (c - a) * (b - eps + 1) := by
  rw [assocR_ordered_closed_form eps a b c ha hab hbc,
      assocL_ordered_closed_form eps a b c ha hab]
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hbc
  have hsub1 : eps + u - eps = u := Nat.add_sub_cancel_left eps u
  have hsub2 : eps + u + v - eps = u + v := by
    rw [Nat.add_assoc, Nat.add_sub_cancel_left]
  have hsub3 : eps + u + v + w - (eps + u) = v + w := by
    have : eps + u + v + w = (eps + u) + (v + w) := by omega
    rw [this, Nat.add_sub_cancel_left]
  rw [hsub1, hsub2, hsub3]
  have hge_eps : eps ≤ u * (eps + u + v + eps) + eps * eps := by
    rcases Nat.eq_zero_or_pos eps with rfl | hepos
    · omega
    · exact Nat.le_trans (Nat.le_mul_of_pos_right eps hepos) (Nat.le_add_left _ _)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hge_eps
  have hm_rev : m + eps = u * (eps + u + v + eps) + eps * eps := by
    rw [Nat.add_comm]; exact hm.symm
  rw [← hm_rev, Nat.add_sub_cancel]
  have hlin : (m + eps) * (eps + u + v + w + eps) =
              m * (eps + u + v + w + eps) + eps * (eps + u + v + w + eps) :=
    Nat.add_mul m eps _
  have hdiff_cancel :
      u * ((u + v) * (eps + u + v + w + eps) + eps * eps + eps) + eps * eps -
      (m * (eps + u + v + w + eps) + eps * eps) =
      eps * (v + w) * (u + v + 1) := by
    have h_identity :
        u * ((u + v) * (eps + u + v + w + eps) + eps * eps + eps) + eps * eps =
        (m * (eps + u + v + w + eps) + eps * eps) + eps * (v + w) * (u + v + 1) := by
      have hmul_m : (m + eps) * (eps + u + v + w + eps) =
                    (u * (eps + u + v + eps) + eps * eps) * (eps + u + v + w + eps) := by
        rw [hm_rev]
      rw [hlin] at hmul_m
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one] at hmul_m ⊢
      have hc1 : u * (eps * eps) = eps * (u * eps) := by
        rw [← Nat.mul_assoc, Nat.mul_comm u eps, Nat.mul_assoc]
      have hc2 : u * (v * eps) = eps * (u * v) := by
        rw [← Nat.mul_assoc, Nat.mul_comm u v, Nat.mul_assoc, Nat.mul_comm v eps, ← Nat.mul_assoc]
      have hc3 : u * (w * eps) = eps * (u * w) := by
        rw [← Nat.mul_assoc, Nat.mul_comm u w, Nat.mul_assoc, Nat.mul_comm w eps, ← Nat.mul_assoc]
      have hc4 : u * (v * u) = u * (u * v) := by rw [Nat.mul_comm v u]
      have hc5 : u * (w * u) = u * (u * w) := by rw [Nat.mul_comm w u]
      have hc6 : eps * (v * u) = eps * (u * v) := by rw [Nat.mul_comm v u]
      have hc7 : eps * (w * u) = eps * (u * w) := by rw [Nat.mul_comm w u]
      have hc8 : eps * (v * eps) = eps * (eps * v) := by rw [Nat.mul_comm v eps]
      have hc9 : eps * (w * eps) = eps * (eps * w) := by rw [Nat.mul_comm w eps]
      rw [hc1, hc2, hc3, hc4, hc5]
      rw [hc6, hc7, hc8, hc9] at hmul_m ⊢
      omega
    rw [h_identity, Nat.add_sub_cancel_left]
  rw [hlin, ← Nat.add_assoc]
  exact hdiff_cancel

/-- 7. Монотонность ассоциации во всей упорядоченной области `ε ≤ a ≤ b ≤ c`: `assocL ≤ assocR`. -/
theorem assocL_le_assocR_ordered (eps a b c : Nat) (ha : eps ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) :
    assocL eps a b c ≤ assocR eps a b c := by
  rcases Nat.le_total (assocL eps a b c) (assocR eps a b c) with hle | hgt
  · exact hle
  · have hdiff := associator_ordered_closed_form eps a b c ha hab hbc
    have hzero : eps * (c - a) * (b - eps + 1) = 0 := by omega
    rcases Nat.mul_eq_zero.mp hzero with h12 | h3
    · rcases Nat.mul_eq_zero.mp h12 with heps | hca
      · subst heps
        dsimp only [assocL, assocR, op]
        rw [Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero,
            Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero]
        exact Nat.le_of_eq (Nat.mul_assoc a b c)
      · have hac : c = a := by omega
        have hab_eq : b = a := by omega
        rw [hac, hab_eq]
        dsimp only [assocL, assocR]
        exact Nat.le_of_eq (op_comm eps (op eps a a) a)
    · omega

end ShiftedMagma.DiagonalSeam

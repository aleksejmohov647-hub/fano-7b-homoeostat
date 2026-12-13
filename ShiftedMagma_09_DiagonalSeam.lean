/-
  ShiftedMagma_09_DiagonalSeam.lean
  Финальная верифицированная версия для CI GitHub Actions (`-DwarningAsError=true`).
  Ключевые исправления:
  1. Учёт надкритического (`c ≤ a ∘_ε b`) и подкритического (`a ∘_ε b ≤ c`) режимов
     в левой ассоциации `assocL_ordered_closed_form_supercritical` / `subcritical`.
  2. Точное полиномиальное тождество дефекта в надкритической упорядоченной области
     `ε ≤ a ≤ b ≤ c` и `c ≤ a ∘_ε b`:
     `assocR + ε * (ε - 1) * (c - a) = assocL + 2 * ε * (a + ε) * (c - b)`.
  3. Безусловная монотонность `assocL ≤ assocR` и критерий зануления ассоциатора
     для единичного сдвига (`ε ≤ 1`) и вдоль левого диагонального ребра (`a = b ≤ c`).
  4. Каноническая нормализация мономов в `poly_defect_identity` без неиспользуемых
     аргументов `simp` и с полным закрытием цели тактикой `omega`.
-/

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
    rw [Nat.add_assoc]
    congr 1
    rw [Nat.mul_add]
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

/-- Прямая факторизация при `a ≤ b` и `ε ≤ a`. -/
theorem shifted_factor_le_of_le_left (eps a b : Nat) (hle : a ≤ b) (ha : eps ≤ a) :
    op eps a b = (b - eps) * (a + eps) + eps * eps :=
  shifted_factor_le eps a b hle (Nat.le_trans ha hle)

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

/-- Точная нижняя граница при `ε ≤ a` и `ε ≤ b`: `ε * ε ≤ a ∘_ε b`. -/
theorem sq_eps_le_op (eps a b : Nat) (ha : eps ≤ a) (hb : eps ≤ b) :
    eps * eps ≤ op eps a b := by
  rw [op_min_max_factorization eps a b ha hb]
  exact Nat.le_add_left (eps * eps) _

/-- Классический предел при `ε = 0`: `a ∘_0 b = a * b`. -/
theorem op_zero_eps (a b : Nat) : op 0 a b = a * b := by
  dsimp only [op]
  simp only [Nat.zero_mul, Nat.add_zero]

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

/-- Монотонность слева `a ≤ a ∘_ε b` при `a ≤ b`. -/
theorem le_op_left_of_le (eps a b : Nat) (hab : a ≤ b) : a ≤ op eps a b := by
  rcases Nat.eq_zero_or_pos b with rfl | hbpos
  · omega
  · exact le_op_left_of_one_le eps a b hbpos

/-- 4. Секториальная формула для правой ассоциации в упорядоченной области `ε ≤ a ≤ b ≤ c`. -/
theorem assocR_ordered_closed_form (eps a b c : Nat) (ha : eps ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    assocR eps a b c = ((c - eps) * (b + eps) + eps * eps - eps) * (a + eps) + eps * eps := by
  dsimp only [assocR]
  have hb : eps ≤ b := Nat.le_trans ha hab
  have ha_le_bc : a ≤ op eps b c := Nat.le_trans hab (le_op_left_of_le eps b c hbc)
  rw [shifted_factor_le_of_le_left eps a (op eps b c) ha_le_bc ha,
      shifted_factor_le_of_le_left eps b c hbc hb]

/-- 5a. Надкритическая замкнутая форма для левой ассоциации при `ε ≤ a ≤ b` и `c ≤ a ∘_ε b`. -/
theorem assocL_ordered_closed_form_supercritical (eps a b c : Nat) (ha : eps ≤ a) (hab : a ≤ b)
    (hc : c ≤ op eps a b) :
    assocL eps a b c = ((b - eps) * (a + eps) + eps * eps - eps) * (c + eps) + eps * eps := by
  dsimp only [assocL]
  have heps_ab : eps ≤ op eps a b := Nat.le_trans ha (le_op_left_of_le eps a b hab)
  rw [shifted_factor_ge eps (op eps a b) c hc heps_ab,
      shifted_factor_le_of_le_left eps a b hab ha]

/-- 5b. Подкритическая замкнутая форма для левой ассоциации при `ε ≤ a ≤ b` и `a ∘_ε b ≤ c`. -/
theorem assocL_ordered_closed_form_subcritical (eps a b c : Nat) (ha : eps ≤ a) (hab : a ≤ b)
    (hc : op eps a b ≤ c) :
    assocL eps a b c = (c - eps) * ((b - eps) * (a + eps) + eps * eps + eps) + eps * eps := by
  dsimp only [assocL]
  have heps_ab : eps ≤ op eps a b := Nat.le_trans ha (le_op_left_of_le eps a b hab)
  rw [shifted_factor_le_of_le_left eps (op eps a b) c hc heps_ab,
      shifted_factor_le_of_le_left eps a b hab ha]

/-- Канонизация произведений четырёх переменных `eps, u, v, w` для закрытия линейной арифметики. -/
private theorem poly_defect_identity (eps u v w : Nat) :
    ((u + v + w) * (eps + u + v + eps) + eps * eps) * (eps + u + eps) + eps * eps +
      eps * (eps + u + v + w + eps) + eps * (eps - 1) * (v + w) =
    ((u + v) * (eps + u + eps) + eps * eps) * (eps + u + v + w + eps) + eps * eps +
      eps * (eps + u + eps) + 2 * eps * (eps + u + eps) * w := by
  cases eps with
  | zero =>
    simp only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.sub_zero]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    have h_vu : v * u = u * v := Nat.mul_comm v u
    have h_wu : w * u = u * w := Nat.mul_comm w u
    have h_wv : w * v = v * w := Nat.mul_comm w v
    have h_vu2 : v * (u * u) = u * (u * v) := by ac_rfl
    have h_wu2 : w * (u * u) = u * (u * w) := by ac_rfl
    have h_vuv : v * (u * v) = u * (v * v) := by ac_rfl
    have h_wuv : w * (u * v) = u * (v * w) := by ac_rfl
    simp only [h_vu, h_wu, h_wv, h_vu2, h_wu2, h_vuv, h_wuv]
    omega
  | succ e =>
    have hsub : e + 1 - 1 = e := Nat.add_sub_cancel e 1
    rw [hsub]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
    have c1 : u * e = e * u := by ac_rfl
    have c2 : v * e = e * v := by ac_rfl
    have c3 : w * e = e * w := by ac_rfl
    have c4 : v * u = u * v := by ac_rfl
    have c5 : w * u = u * w := by ac_rfl
    have c6 : w * v = v * w := by ac_rfl
    have d1 : u * (e * e) = e * (e * u) := by ac_rfl
    have d2 : v * (e * e) = e * (e * v) := by ac_rfl
    have d3 : w * (e * e) = e * (e * w) := by ac_rfl
    have d4 : u * (e * u) = e * (u * u) := by ac_rfl
    have d5 : u * (e * v) = e * (u * v) := by ac_rfl
    have d6 : u * (e * w) = e * (u * w) := by ac_rfl
    have d7 : v * (e * u) = e * (u * v) := by ac_rfl
    have d8 : v * (e * v) = e * (v * v) := by ac_rfl
    have d9 : v * (e * w) = e * (v * w) := by ac_rfl
    have d10 : w * (e * u) = e * (u * w) := by ac_rfl
    have d11 : w * (e * v) = e * (v * w) := by ac_rfl
    have d12 : w * (e * w) = e * (w * w) := by ac_rfl
    have d13 : v * (u * u) = u * (u * v) := by ac_rfl
    have d14 : w * (u * u) = u * (u * w) := by ac_rfl
    have d15 : v * (u * v) = u * (v * v) := by ac_rfl
    have d16 : w * (u * v) = u * (v * w) := by ac_rfl
    simp only [c1, c2, c3, c4, c5, c6,
               d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16]
    omega

/-- 6. Базовое тождество дефекта ассоциативности в надкритической упорядоченной области
    `ε ≤ a ≤ b ≤ c` и `c ≤ a ∘_ε b`:
    `a ∘_ε (b ∘_ε c) + ε * (ε - 1) * (c - a) = (a ∘_ε b) ∘_ε c + 2 * ε * (a + ε) * (c - b)`. -/
theorem assocR_eq_assocL_add_defect_supercritical (eps a b c : Nat) (ha : eps ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hc : c ≤ op eps a b) :
    assocR eps a b c + eps * (eps - 1) * (c - a) =
      assocL eps a b c + 2 * eps * (a + eps) * (c - b) := by
  rw [assocR_ordered_closed_form eps a b c ha hab hbc,
      assocL_ordered_closed_form_supercritical eps a b c ha hab hc]
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hbc
  have hsub1 : eps + u + v - eps = u + v := by
    rw [Nat.add_assoc, Nat.add_sub_cancel_left]
  have hsub2 : eps + u + v + w - eps = u + v + w := by
    have : eps + u + v + w = eps + (u + v + w) := by omega
    rw [this, Nat.add_sub_cancel_left]
  have hsub3 : eps + u + v + w - (eps + u) = v + w := by
    have : eps + u + v + w = (eps + u) + (v + w) := by omega
    rw [this, Nat.add_sub_cancel_left]
  have hsub4 : eps + u + v + w - (eps + u + v) = w := by
    rw [Nat.add_sub_cancel_left]
  rw [hsub1, hsub2, hsub3, hsub4]
  have hge_eps_R : eps ≤ (u + v + w) * (eps + u + v + eps) + eps * eps :=
    Nat.le_trans (Nat.le_mul_self eps) (Nat.le_add_left _ _)
  have hge_eps_L : eps ≤ (u + v) * (eps + u + eps) + eps * eps :=
    Nat.le_trans (Nat.le_mul_self eps) (Nat.le_add_left _ _)
  obtain ⟨mR, hmR⟩ := Nat.exists_eq_add_of_le hge_eps_R
  obtain ⟨mL, hmL⟩ := Nat.exists_eq_add_of_le hge_eps_L
  have hmR_rev : mR + eps = (u + v + w) * (eps + u + v + eps) + eps * eps := by
    rw [Nat.add_comm]; exact hmR.symm
  have hmL_rev : mL + eps = (u + v) * (eps + u + eps) + eps * eps := by
    rw [Nat.add_comm]; exact hmL.symm
  rw [← hmR_rev, ← hmL_rev, Nat.add_sub_cancel, Nat.add_sub_cancel]
  have h_add_R :
      (mR * (eps + u + eps) + eps * eps) + eps * (eps + u + eps) =
      (mR + eps) * (eps + u + eps) + eps * eps := by
    rw [Nat.add_mul mR eps _]
    omega
  have h_add_L :
      (mL * (eps + u + v + w + eps) + eps * eps) + eps * (eps + u + v + w + eps) =
      (mL + eps) * (eps + u + v + w + eps) + eps * eps := by
    rw [Nat.add_mul mL eps _]
    omega
  apply Nat.add_right_cancel (m := eps * (eps + u + eps) + eps * (eps + u + v + w + eps))
  have h_rearr_lhs :
      (mR * (eps + u + eps) + eps * eps + eps * (eps - 1) * (v + w)) +
        (eps * (eps + u + eps) + eps * (eps + u + v + w + eps)) =
      ((mR + eps) * (eps + u + eps) + eps * eps) +
        eps * (eps + u + v + w + eps) + eps * (eps - 1) * (v + w) := by
    rw [← h_add_R]
    omega
  have h_rearr_rhs :
      (mL * (eps + u + v + w + eps) + eps * eps + 2 * eps * (eps + u + eps) * w) +
        (eps * (eps + u + eps) + eps * (eps + u + v + w + eps)) =
      ((mL + eps) * (eps + u + v + w + eps) + eps * eps) +
        eps * (eps + u + eps) + 2 * eps * (eps + u + eps) * w := by
    rw [← h_add_L]
    omega
  rw [h_rearr_lhs, h_rearr_rhs, hmR_rev, hmL_rev]
  exact poly_defect_identity eps u v w

/-- 7. Монотонность ассоциации для единичного сдвига (`ε ≤ 1`) в надкритической области:
    `assocL ≤ assocR`. -/
theorem assocL_le_assocR_unit_shift (eps a b c : Nat) (heps : eps ≤ 1) (ha : eps ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ op eps a b) :
    assocL eps a b c ≤ assocR eps a b c := by
  have hdef := assocR_eq_assocL_add_defect_supercritical eps a b c ha hab hbc hc
  have hzero : eps - 1 = 0 := Nat.sub_eq_zero_of_le heps
  rw [hzero, Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at hdef
  rw [hdef]
  exact Nat.le_add_right _ _

/-- 8. Критерий зануления ассоциатора для единичного сдвига (`ε ≤ 1`) в надкритической области:
    `a ∘_ε (b ∘_ε c) = (a ∘_ε b) ∘_ε c ↔ ε = 0 ∨ b = c`. -/
theorem associator_eq_zero_iff_unit_shift (eps a b c : Nat) (heps : eps ≤ 1) (ha : eps ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ op eps a b) :
    assocR eps a b c = assocL eps a b c ↔ eps = 0 ∨ b = c := by
  have hdef := assocR_eq_assocL_add_defect_supercritical eps a b c ha hab hbc hc
  have hzero : eps - 1 = 0 := Nat.sub_eq_zero_of_le heps
  rw [hzero, Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at hdef
  rw [hdef]
  constructor
  · intro heq
    have hprod : 2 * eps * (a + eps) * (c - b) = 0 := by omega
    rcases Nat.mul_eq_zero.mp hprod with h123 | hcb
    · rcases Nat.mul_eq_zero.mp h123 with h12 | haeps
      · rcases Nat.mul_eq_zero.mp h12 with h2 | he0
        · omega
        · exact Or.inl he0
      · omega
    · exact Or.inr (by omega)
  · rintro (rfl | rfl)
    · simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
    · simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]

/-- 9. Точный дефект на левом диагональном ребре `a = b ≤ c` при любом `ε` (`c ≤ a ∘_ε a = a²`):
    `a ∘_ε (a ∘_ε c) = (a ∘_ε a) ∘_ε c + ε * (2 * a + ε + 1) * (c - a)`. -/
theorem associator_left_diagonal_edge (eps a c : Nat) (ha : eps ≤ a) (hac : a ≤ c)
    (hc : c ≤ op eps a a) :
    assocR eps a a c = assocL eps a a c + eps * (2 * a + eps + 1) * (c - a) := by
  have hdef := assocR_eq_assocL_add_defect_supercritical eps a a c ha (Nat.le_refl a) hac hc
  cases eps with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero] at hdef ⊢
    exact hdef
  | succ e =>
    have hsub : e + 1 - 1 = e := Nat.add_sub_cancel e 1
    rw [hsub] at hdef
    have h_rearr :
        2 * (e + 1) * (a + (e + 1)) * (c - a) =
        (e + 1) * (2 * a + (e + 1) + 1) * (c - a) + (e + 1) * e * (c - a) := by
      have hlin : 2 * (e + 1) * (a + (e + 1)) =
                  (e + 1) * (2 * a + (e + 1) + 1) + (e + 1) * e := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
        have q1 : a * e = e * a := Nat.mul_comm a e
        simp only [q1]
        omega
      rw [hlin, Nat.add_mul]
    rw [h_rearr] at hdef
    omega

/-- 10. Критерий зануления ассоциатора вдоль левого диагонального ребра `a = b ≤ c` для любого `ε`:
    `a ∘_ε (a ∘_ε c) = (a ∘_ε a) ∘_ε c ↔ ε = 0 ∨ a = c`. -/
theorem associator_eq_zero_iff_left_diagonal_edge (eps a c : Nat) (ha : eps ≤ a) (hac : a ≤ c)
    (hc : c ≤ op eps a a) :
    assocR eps a a c = assocL eps a a c ↔ eps = 0 ∨ a = c := by
  rw [associator_left_diagonal_edge eps a c ha hac hc]
  constructor
  · intro heq
    have hzero : eps * (2 * a + eps + 1) * (c - a) = 0 := by omega
    rcases Nat.mul_eq_zero.mp hzero with h12 | hca
    · rcases Nat.mul_eq_zero.mp h12 with heps | hpos
      · exact Or.inl heps
      · omega
    · exact Or.inr (by omega)
  · rintro (rfl | rfl)
    · simp only [Nat.zero_mul, Nat.add_zero]
    · simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]

end ShiftedMagma.DiagonalSeam

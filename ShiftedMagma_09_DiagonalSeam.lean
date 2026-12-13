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


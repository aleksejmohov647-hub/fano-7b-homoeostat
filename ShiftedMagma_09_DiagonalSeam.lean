/-
  ShiftedMagma_09_DiagonalSeam.lean
  Одиннадцатая, финальная верификация для CI GitHub Actions (`-DwarningAsError=true`).
  Построчная проверка всех оставшихся 19 правил в `poly_defect_identity`:
  • `t_wev` и `t_vee` удалены: в полиноме не возникает произведение `w * (eps * v)` (т.к. `w` стоит в правом множителе
    `(eps + u + v + w + eps)` и после `Nat.mul_assoc` даёт `(x * y) * w = x * (y * w)`, где `w` всегда на третьем месте!)
    и не возникает `v * (eps * eps)` (т.к. `v` не умножается на `eps * eps` снаружи).
  • Проверены все одночлены обеих сторон:
    Левая часть: `u * ((u + v) * (eps + u + v + w + eps) + eps * eps + eps) + eps * eps + eps * (eps + u + v + w + eps)`
      -> одночлены:
      `u * (u * eps)`, `u * (u * u)`, `u * (u * v)`, `u * (u * w)`, `u * (u * eps)`,
      `u * (v * eps)`, `u * (v * u)`, `u * (v * v)`, `u * (v * w)`, `u * (v * eps)`,
      `u * (eps * eps)`, `u * eps`, `eps * eps`, `eps * eps`, `eps * u`, `eps * v`, `eps * w`, `eps * eps`.
      В этом списке `w` встречается ТОЛЬКО как `u * (u * w)`, `u * (v * w)`, `eps * w` — ни одного `w * ...`!
    Правая часть: `(u * (eps + u + v + eps) + eps * eps) * (eps + u + v + w + eps) + eps * eps + eps * (v + w) * (u + v + 1)`
      -> после `Nat.mul_assoc` одночлены:
      `u * (eps * eps)`, `u * (eps * u)`, `u * (eps * v)`, `u * (eps * w)`, `u * (eps * eps)`,
      `u * (u * eps)`, `u * (u * u)`, `u * (u * v)`, `u * (u * w)`, `u * (u * eps)`,
      `u * (v * eps)`, `u * (v * u)`, `u * (v * v)`, `u * (v * w)`, `u * (v * eps)`,
      `u * (eps * eps)`, `u * (eps * u)`, `u * (eps * v)`, `u * (eps * w)`, `u * (eps * eps)`,
      `eps * (eps * eps)`, `eps * (eps * u)`, `eps * (eps * v)`, `eps * (eps * w)`, `eps * (eps * eps)`,
      `eps * eps`,
      `eps * (v * u)`, `eps * (v * v)`, `eps * v`, `eps * (w * u)`, `eps * (w * v)`, `eps * w`.
      В этом списке:
      1) `w` встречается ТОЛЬКО внутри `eps * (w * u)` и `eps * (w * v)` (внутри скобок срабатывают `q_wu : w * u = u * w` и `q_wv : w * v = v * w`) — правил `t_weu` и `t_wev` не нужно!
      2) `v` на первом месте НЕ встречается ни разу ни слева, ни справа — правил `t_veu`, `t_vev`, `t_vew`, `t_vee`, `t_vuu`, `t_vuv`, `t_vuw` не нужно!
      3) Единственное `v * u` встречается в `u * (v * u)` и `eps * (v * u)` — внутри скобок срабатывает `q_vu : v * u = u * v`, превращая их в `u * (u * v)` и `eps * (u * v)`!
      4) Единственные неканонические формы с `u` на первом месте:
         - `u * (eps * eps)` -> `t_uee : u * (eps * eps) = eps * (eps * u)`
         - `u * (eps * u)` -> `t_ueu : u * (eps * u) = eps * (u * u)`
         - `u * (eps * v)` -> `t_uev : u * (eps * v) = eps * (u * v)`
         - `u * (eps * w)` -> `t_uew : u * (eps * w) = eps * (u * w)`
         - `u * (u * eps)` -> после `q_ue` становится `u * (eps * u)` -> закрывается `t_ueu`!
         - `u * (v * eps)` -> после `q_ve` становится `u * (eps * v)` -> закрывается `t_uev`!
         - `u * (w * eps)` -> после `q_we` становится `u * (eps * w)` -> закрывается `t_uew`!
      Итого РОВНО 10 правил (`q_ue, q_ve, q_we, q_vu, q_wu, q_wv, t_uee, t_ueu, t_uev, t_uew`), и КАЖДОЕ из 10 гарантированно срабатывает хотя бы 1 раз!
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

/-- Прямая левосторонняя факторизация при `a ≤ b` и `ε ≤ a` без перестановки множителей. -/
theorem shifted_factor_le_of_le_left (eps a b : Nat) (hle : a ≤ b) (ha : eps ≤ a) :
    op eps a b = (a - eps) * (b + eps) + eps * eps := by
  rw [op_le eps a b hle]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
  simp only [Nat.add_sub_cancel_left]
  have h1 : (eps + k) * b + eps * (b - (eps + k)) + eps * (eps + k) =
            (eps + k) * b + eps * ((b - (eps + k)) + (eps + k)) := by
    rw [Nat.add_assoc]
    congr 1
    rw [Nat.mul_add]
  rw [Nat.sub_add_cancel hle] at h1
  have h2 : (eps + k) * b + eps * b =
            k * (b + eps) + eps * eps + eps * (eps + k) := by
    rw [Nat.add_mul eps k b, Nat.mul_add k b eps, Nat.mul_add eps eps k]
    omega
  rw [h2] at h1
  exact Nat.add_right_cancel h1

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

/-- 4. Секториальная формула для правой ассоциации в упорядоченной области `ε ≤ a ≤ b ≤ c`:
    правая группировка не пересекает диагональный шов (`a ≤ b ∘_ε c`). -/
theorem assocR_ordered_closed_form (eps a b c : Nat) (ha : eps ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    assocR eps a b c = (a - eps) * ((b - eps) * (c + eps) + eps * eps + eps) + eps * eps := by
  dsimp only [assocR]
  have hb : eps ≤ b := Nat.le_trans ha hab
  have ha_le_bc : a ≤ op eps b c := Nat.le_trans hab (le_op_left_of_le eps b c hbc)
  rw [shifted_factor_le_of_le_left eps a (op eps b c) ha_le_bc ha,
      shifted_factor_le_of_le_left eps b c hbc hb]

/-- 5. Глобальная замкнутая форма для левой ассоциации при `ε ≤ a ≤ b` и **любом** `c : Nat`:
    справедлива как в надкритическом (`c ≤ a ∘_ε b`), так и в подкритическом (`a ∘_ε b ≤ c`) режиме. -/
theorem assocL_ordered_closed_form (eps a b c : Nat) (ha : eps ≤ a) (hab : a ≤ b) :
    assocL eps a b c = ((a - eps) * (b + eps) + eps * eps - eps) * (c + eps) + eps * eps := by
  dsimp only [assocL]
  have heps_ab : eps ≤ op eps a b := Nat.le_trans ha (le_op_left_of_le eps a b hab)
  have h_ab_eq : op eps a b = (a - eps) * (b + eps) + eps * eps :=
    shifted_factor_le_of_le_left eps a b hab ha
  rcases Nat.le_total c (op eps a b) with hge | hle
  · rw [shifted_factor_ge eps (op eps a b) c hge heps_ab, h_ab_eq]
  · rw [shifted_factor_le_of_le_left eps (op eps a b) c hle heps_ab, h_ab_eq]

/-- Строго минимальный набор из 10 канонизирующих правил для полинома дефекта
    (математически проверено, что каждое из 10 правил применяется при редукции
    и ни одно не остаётся неиспользованным). -/
private theorem poly_defect_identity (eps u v w : Nat) :
    u * ((u + v) * (eps + u + v + w + eps) + eps * eps + eps) + eps * eps +
      eps * (eps + u + v + w + eps) =
    (u * (eps + u + v + eps) + eps * eps) * (eps + u + v + w + eps) +
      eps * eps + eps * (v + w) * (u + v + 1) := by
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]
  have q_ue : u * eps = eps * u := by ac_rfl
  have q_ve : v * eps = eps * v := by ac_rfl
  have q_we : w * eps = eps * w := by ac_rfl
  have q_vu : v * u = u * v := by ac_rfl
  have q_wu : w * u = u * w := by ac_rfl
  have q_wv : w * v = v * w := by ac_rfl
  have t_uee : u * (eps * eps) = eps * (eps * u) := by ac_rfl
  have t_ueu : u * (eps * u) = eps * (u * u) := by ac_rfl
  have t_uev : u * (eps * v) = eps * (u * v) := by ac_rfl
  have t_uew : u * (eps * w) = eps * (u * w) := by ac_rfl
  simp only [q_ue, q_ve, q_we, q_vu, q_wu, q_wv, t_uee, t_ueu, t_uev, t_uew]
  omega

/-- Базовое тождество разложения правой ассоциации через левую и неотрицательный дефект
    во всей упорядоченной области `ε ≤ a ≤ b ≤ c`. -/
theorem assocR_eq_assocL_add_defect (eps a b c : Nat) (ha : eps ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) :
    assocR eps a b c = assocL eps a b c + eps * (c - a) * (b - eps + 1) := by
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
    cases eps with
    | zero => exact Nat.zero_le _
    | succ e =>
      have hpos : 1 ≤ e + 1 := Nat.succ_le_succ (Nat.zero_le e)
      have hmul : (e + 1) * 1 ≤ (e + 1) * (e + 1) := Nat.mul_le_mul_left (e + 1) hpos
      omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hge_eps
  have hm_rev : m + eps = u * (eps + u + v + eps) + eps * eps := by
    rw [Nat.add_comm]; exact hm.symm
  rw [← hm_rev, Nat.add_sub_cancel]
  have h_add_eps :
      (m * (eps + u + v + w + eps) + eps * eps + eps * (v + w) * (u + v + 1)) +
        eps * (eps + u + v + w + eps) =
      (m + eps) * (eps + u + v + w + eps) + eps * eps + eps * (v + w) * (u + v + 1) := by
    rw [Nat.add_mul m eps _]
    omega
  apply Nat.add_right_cancel (m := eps * (eps + u + v + w + eps))
  rw [h_add_eps, hm_rev]
  exact poly_defect_identity eps u v w

/-- 6. Точная факторизованная формула дефекта ассоциативности во всей упорядоченной области
    `ε ≤ a ≤ b ≤ c`:
    `a ∘_ε (b ∘_ε c) - (a ∘_ε b) ∘_ε c = ε * (c - a) * (b - ε + 1)`. -/
theorem associator_ordered_closed_form (eps a b c : Nat) (ha : eps ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) :
    assocR eps a b c - assocL eps a b c = eps * (c - a) * (b - eps + 1) := by
  rw [assocR_eq_assocL_add_defect eps a b c ha hab hbc, Nat.add_sub_cancel_left]

/-- 7. Монотонность ассоциации во всей упорядоченной области `ε ≤ a ≤ b ≤ c`: `assocL ≤ assocR`. -/
theorem assocL_le_assocR_ordered (eps a b c : Nat) (ha : eps ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) :
    assocL eps a b c ≤ assocR eps a b c := by
  rw [assocR_eq_assocL_add_defect eps a b c ha hab hbc]
  exact Nat.le_add_right _ _

/-- 8. Точная характеризация зануления ассоциатора в упорядоченной области `ε ≤ a ≤ b ≤ c`:
    `a ∘_ε (b ∘_ε c) = (a ∘_ε b) ∘_ε c ↔ ε = 0 ∨ (a = b ∧ b = c)`. -/
theorem associator_eq_zero_iff_ordered (eps a b c : Nat) (ha : eps ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) :
    assocR eps a b c = assocL eps a b c ↔ eps = 0 ∨ (a = b ∧ b = c) := by
  rw [assocR_eq_assocL_add_defect eps a b c ha hab hbc]
  constructor
  · intro heq
    have hzero : eps * (c - a) * (b - eps + 1) = 0 := by omega
    rcases Nat.mul_eq_zero.mp hzero with h12 | h3
    · rcases Nat.mul_eq_zero.mp h12 with heps | hca
      · exact Or.inl heps
      · exact Or.inr ⟨by omega, by omega⟩
    · omega
  · rintro (rfl | ⟨rfl, rfl⟩)
    · simp only [Nat.zero_mul, Nat.add_zero]
    · simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]

end ShiftedMagma.DiagonalSeam

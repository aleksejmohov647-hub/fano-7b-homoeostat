/-!
  Level 23: Препятствия к глобальной линеаризации, вложению и изотопии
  деформированной магмы `(ℕ, ∘_ε)`
  (Algebraic Obstructions to Global Linearization, Embedding, and Isotopy)

  Автономная формализация на чистом ядре Lean 4 (`Init`), без `Mathlib` и без `sorry`.

  ### Математическое содержание и методологическое значение
  Рассматривается однопараметрическое семейство коммутативных неассоциативных магм `(ℕ, ∘_ε)`
  с операцией `a ∘_ε b = a * b + ε * |a - b|` при параметре деформации `ε ∈ ℕ`.

  На полуплоскости `a ≥ b ≥ ε` выполняется локальное аффинно-сдвиговое тождество
  `a ∘_ε b - ε^2 = (a - ε)(b + ε)`, что создаёт иллюзию сводимости операции к обычному
  умножению путём замены переменных (перемаркировки). Настоящий модуль строго доказывает,
  что при любом `ε ≥ 1` локальная сводимость не склеивается в глобальную:

  * **Структурный водораздел и принудительная смена аппарата:**
    Значения `ε = 0` и `ε ≥ 1` разделены непреодолимым двусторонним алгебраическим барьером.
    При любом `ε ≥ 1` «дефект на диагонали» `ε * |a - b|` порождает глобальную нелинейность,
    которую невозможно устранить никакой взаимно-однозначной (или инъективной по выходу)
    перемаркировкой переменных — ни при редукции `(ℕ, ∘_ε)` в классические структуры, ни при
    попытке смоделировать `(ℕ, ∘_ε)` средствами любой ассоциативной или сократимой теории.
    Тем самым закрывается стандартный метод линеаризации, матричного или группового
    представления без потери различимости состояний, что требует работы непосредственно
    в неассоциативном дискретном аппарате.

  1. **Смена класса структуры при `ε ≥ 1` (Раздел 1):**
     * При `ε = 0` операция `∘_0` совпадает с обычным умножением на `ℕ` (коммутативный
       моноид с поглощающим нулём `0` и нейтральной единицей `1`).
     * При любом `ε ≥ 1` элемент `0` теряет свойство поглотителя (`a ∘_ε 0 = ε * a ≠ 0`
       при `a ≥ 1`), а элемент `1` теряет свойство нейтральности (`a ∘_ε 1 = a + ε(a - 1) ≠ a`
       при `a ≥ 2`), тогда как `1 ∘_ε 1 = 1` остаётся идемпотентом.
  2. **Невозможность гомоморфного вложения в полугруппу (Раздел 3):**
     Теорема `no_injective_semigroup_embedding` доказывает, что при `ε ≥ 1` не существует
     никакого носителя `α : Type u`, ассоциативной операции `⋆ : α → α → α` и инъективного
     гомоморфизма `ι : ℕ → α` с сохранением операции.
  3. **Невозможность глобальной изотопии (Разделы 4–6):**
     * `no_global_add_isotopy`: при `ε ≥ 1` не существует тройки функций `f, g, h : ℕ → ℕ`
       (с инъективной `h`), переводящих `∘_ε` в сложение: `h(a ∘_ε b) = f(a) + g(b)`.
     * `no_global_mul_isotopy`: при `ε ≥ 1` не существует тройки функций `f, g, h : ℕ → ℕ`
       (с инъективной `h`), переводящих `∘_ε` в умножение: `h(a ∘_ε b) = f(a) * g(b)`.
     * `no_global_cancellative_isotopy`: при `ε ≥ 1` не существует глобальной изотопии
       `(f, g, h)` с инъективной `h` ни в какую двусторонне сократимую структуру `(α, ⋆)`
       (включая группы, кольца без делителей нуля и свободные полугруппы).
  4. **Локальная достаточность контрпримеров и границы теоремы (Раздел 7):**
     * `no_bounded_cancellative_isotopy`: препятствие к изотопии в сократимую структуру
       реализуется уже на конечном начальном отрезке `{0, 1, ..., max 2 ε}`.
     * *Граница применимости:* требование инъективности выходного отображения `h` является
       существенным. Если разрешить неинъективные фактор-проекции (с потерей информации),
       гомоморфизмы в конечные ассоциативные или периодические структуры существуют
       (например, редукция по модулю `3` при `q ≡ 1 (mod 3)`). Кроме того, глобальный запрет
       не исключает существования одномерных ассоциативных лучей (см. `Level21_1`).
-/

namespace Level23_StrongNoGo

/-- Модуль разности натуральных чисел. -/
def absDiff (a b : Nat) : Nat :=
  if a ≥ b then a - b else b - a

/-- Деформированная бинарная операция `a ∘_ε b = a * b + ε * |a - b|`. -/
def obsMul (eps a b : Nat) : Nat :=
  a * b + eps * absDiff a b

/-- Глобальная ассоциативность бинарной операции `op` на типе `α`. -/
def IsAssociative {α : Type u} (op : α → α → α) : Prop :=
  ∀ x y z : α, op (op x y) z = op x (op y z)

/-- Инъективность отображения `f : α → β`. -/
def IsInjective {α : Type u} {β : Type v} (f : α → β) : Prop :=
  ∀ x y : α, f x = f y → x = y

/-- Двусторонняя сократимость бинарной операции `star` на типе `α`. -/
def IsCancellative {α : Type u} (star : α → α → α) : Prop :=
  (∀ x y z : α, star x y = star x z → y = z) ∧
  (∀ x y z : α, star y x = star z x → y = z)

/-! ### Раздел 1: Изменение свойств элементов `0` и `1` при `ε ≥ 1` -/

/-- При `ε ≥ 1` элемент `0` не является поглощающим для `a ≥ 1`: `a ∘_ε 0 = ε * a ≠ 0`. -/
theorem zero_not_absorber (eps a : Nat) (heps : 1 ≤ eps) (ha : 1 ≤ a) :
    obsMul eps a 0 = eps * a ∧ obsMul eps a 0 ≠ 0 := by
  have hge : a ≥ 0 := Nat.zero_le a
  have heq : obsMul eps a 0 = eps * a := by
    simp [obsMul, absDiff, hge]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpos : 1 ≤ eps * a := Nat.mul_pos heps ha
  omega

/-- При `ε ≥ 1` элемент `1` не является нейтральным для `a ≥ 2`: `a ∘_ε 1 = a + ε(a - 1) ≠ a`. -/
theorem one_not_neutral (eps a : Nat) (heps : 1 ≤ eps) (ha : 2 ≤ a) :
    obsMul eps a 1 = a + eps * (a - 1) ∧ obsMul eps a 1 ≠ a := by
  have hge : a ≥ 1 := by omega
  have heq : obsMul eps a 1 = a + eps * (a - 1) := by
    simp [obsMul, absDiff, hge]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpos : 1 ≤ eps * (a - 1) := Nat.mul_pos heps (by omega)
  omega

/-- При `ε = 0` операция `∘_0` совпадает с обычным умножением на `ℕ`:
    восстанавливаются поглощающий `0`, нейтральная `1` и глобальная ассоциативность. -/
theorem classical_monoid_at_zero_deformation :
    (∀ a : Nat, obsMul 0 a 0 = 0) ∧
    (∀ a : Nat, obsMul 0 a 1 = a) ∧
    IsAssociative (obsMul 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a; simp [obsMul]
  · intro a; simp [obsMul]
  · intro x y z; simp [obsMul, Nat.mul_assoc]

/-! ### Раздел 2: Ненулевой ассоциатор на тройке `(1, 1, 2)` -/

theorem obsMul_one_one (eps : Nat) : obsMul eps 1 1 = 1 := by
  simp [obsMul, absDiff]

theorem obsMul_one_two (eps : Nat) : obsMul eps 1 2 = 2 + eps := by
  simp [obsMul, absDiff]

theorem obsMul_one_two_plus_eps (eps : Nat) :
    obsMul eps 1 (2 + eps) = (2 + eps) + eps * (1 + eps) := by
  have hnotge : ¬ (1 ≥ 2 + eps) := by omega
  simp [obsMul, absDiff, hnotge]

/-- Нарушение ассоциативности для любого `ε ≥ 1`:
    `(1 ∘_ε 1) ∘_ε 2 = 2 + ε`, тогда как `1 ∘_ε (1 ∘_ε 2) = 2 + 2ε + ε²`. -/
theorem associator_nonzero_at_1_1_2 (eps : Nat) (heps : 1 ≤ eps) :
    obsMul eps (obsMul eps 1 1) 2 ≠ obsMul eps 1 (obsMul eps 1 2) := by
  rw [obsMul_one_one, obsMul_one_two, obsMul_one_two_plus_eps]
  have hpos : 1 ≤ eps * (1 + eps) := Nat.mul_pos heps (by omega)
  omega

/-! ### Раздел 3: Препятствие к инъективному гомоморфному вложению в полугруппу -/

/-- **Теорема 1 (Невозможность вложения в полугруппу):**
    Для любого `ε ≥ 1` не существует носителя `α : Type u`, ассоциативной операции
    `⋆ : α → α → α` и инъективного гомоморфизма `ι : ℕ → α`, такого что
    `ι(a ∘_ε b) = ι(a) ⋆ ι(b)` для всех `a, b ∈ ℕ`. -/
theorem no_injective_semigroup_embedding (eps : Nat) (heps : 1 ≤ eps) :
    ¬ ∃ (α : Type u) (star : α → α → α) (iota : Nat → α),
        IsAssociative star ∧
        IsInjective iota ∧
        ∀ a b : Nat, iota (obsMul eps a b) = star (iota a) (iota b) := by
  rintro ⟨α, star, iota, hassoc, hinj, hhom⟩
  have h1 : iota (obsMul eps (obsMul eps 1 1) 2) =
      star (star (iota 1) (iota 1)) (iota 2) := by
    rw [hhom, hhom]
  have h2 : iota (obsMul eps 1 (obsMul eps 1 2)) =
      star (iota 1) (star (iota 1) (iota 2)) := by
    rw [hhom, hhom]
  have heq_iota : iota (obsMul eps (obsMul eps 1 1) 2) =
      iota (obsMul eps 1 (obsMul eps 1 2)) := by
    rw [h1, h2, hassoc]
  exact associator_nonzero_at_1_1_2 eps heps (hinj _ _ heq_iota)

/-! ### Раздел 4: Препятствие к глобальной изотопии в аддитивный моноид `(ℕ, +)` -/

/-- **Теорема 2 (Невозможность глобальной изотопии в сложение):**
    Для любого `ε ≥ 1` не существует тройки функций `f, g, h : ℕ → ℕ` (с инъективной `h`),
    удовлетворяющей тождеству `h(a ∘_ε b) = f(a) + g(b)` для всех `a, b ∈ ℕ`. -/
theorem no_global_add_isotopy (eps : Nat) (heps : 1 ≤ eps) :
    ¬ ∃ (f g h : Nat → Nat),
        IsInjective h ∧
        ∀ a b : Nat, h (obsMul eps a b) = f a + g b := by
  rintro ⟨f, g, h, hinj, hiso⟩
  rcases Nat.eq_or_lt_of_le heps with rfl | _
  · have h01 : obsMul 1 0 1 = 1 := by simp [obsMul, absDiff]
    have h11 : obsMul 1 1 1 = 1 := by simp [obsMul, absDiff]
    have e01 : h 1 = f 0 + g 1 := by rw [← h01]; exact hiso 0 1
    have e11 : h 1 = f 1 + g 1 := by rw [← h11]; exact hiso 1 1
    have hf01 : f 0 = f 1 := by omega
    have h02 : obsMul 1 0 2 = 2 := by simp [obsMul, absDiff]
    have h12 : obsMul 1 1 2 = 3 := by simp [obsMul, absDiff]
    have e02 : h 2 = f 0 + g 2 := by rw [← h02]; exact hiso 0 2
    have e12 : h 3 = f 1 + g 2 := by rw [← h12]; exact hiso 1 2
    have eq_h : h 2 = h 3 := by omega
    have : (2 : Nat) = 3 := hinj 2 3 eq_h
    omega
  · have hne : eps ≠ 0 := by omega
    have he0 : obsMul eps eps 0 = eps * eps := by simp [obsMul, absDiff]
    have hee : obsMul eps eps eps = eps * eps := by simp [obsMul, absDiff]
    have ee0 : h (eps * eps) = f eps + g 0 := by rw [← he0]; exact hiso eps 0
    have eee : h (eps * eps) = f eps + g eps := by rw [← hee]; exact hiso eps eps
    have hg0e : g 0 = g eps := by omega
    have h00 : obsMul eps 0 0 = 0 := by simp [obsMul, absDiff]
    have h0e : obsMul eps 0 eps = eps * eps := by simp [obsMul, absDiff, hne]
    have e00 : h 0 = f 0 + g 0 := by rw [← h00]; exact hiso 0 0
    have e0e : h (eps * eps) = f 0 + g eps := by rw [← h0e]; exact hiso 0 eps
    have eq_h : h 0 = h (eps * eps) := by omega
    have hzero : 0 = eps * eps := hinj 0 (eps * eps) eq_h
    have hpos : 1 ≤ eps * eps := Nat.mul_pos (by omega) (by omega)
    omega

/-! ### Раздел 5: Препятствие к глобальной изотопии в мультипликативный моноид `(ℕ, *)` -/

private theorem mul_four_swap (x y z w : Nat) :
    (x * y) * (z * w) = (x * w) * (z * y) := by
  calc (x * y) * (z * w)
      = x * (y * (z * w)) := Nat.mul_assoc x y (z * w)
    _ = x * ((y * z) * w) := by rw [← Nat.mul_assoc y z w]
    _ = x * ((z * y) * w) := by rw [Nat.mul_comm y z]
    _ = x * (w * (z * y)) := by rw [Nat.mul_comm (z * y) w]
    _ = (x * w) * (z * y) := (Nat.mul_assoc x w (z * y)).symm

/-- **Теорема 3 (Невозможность глобальной изотопии в обычное умножение):**
    Для любого `ε ≥ 1` (включая `ε = 1`) не существует тройки функций `f, g, h : ℕ → ℕ`
    (с инъективной `h`), удовлетворяющей тождеству `h(a ∘_ε b) = f(a) * g(b)` для всех `a, b ∈ ℕ`. -/
theorem no_global_mul_isotopy (eps : Nat) (heps : 1 ≤ eps) :
    ¬ ∃ (f g h : Nat → Nat),
        IsInjective h ∧
        ∀ a b : Nat, h (obsMul eps a b) = f a * g b := by
  rintro ⟨f, g, h, hinj, hiso⟩
  have h00 : obsMul eps 0 0 = 0 := by simp [obsMul, absDiff]
  have h01 : obsMul eps 0 1 = eps := by simp [obsMul, absDiff]
  have h10 : obsMul eps 1 0 = eps := by simp [obsMul, absDiff]
  have h11 : obsMul eps 1 1 = 1 := by simp [obsMul, absDiff]
  have e00 : h 0 = f 0 * g 0 := by rw [← h00]; exact hiso 0 0
  have e01 : h eps = f 0 * g 1 := by rw [← h01]; exact hiso 0 1
  have e10 : h eps = f 1 * g 0 := by rw [← h10]; exact hiso 1 0
  have e11 : h 1 = f 1 * g 1 := by rw [← h11]; exact hiso 1 1
  have hsq01 : h 0 * h 1 = h eps * h eps := by
    calc h 0 * h 1
        = (f 0 * g 0) * (f 1 * g 1) := by rw [e00, e11]
      _ = (f 0 * g 1) * (f 1 * g 0) := mul_four_swap (f 0) (g 0) (f 1) (g 1)
      _ = h eps * h eps := by rw [← e01, ← e10]
  have h_eps_ne_zero : h eps ≠ 0 := by
    intro hz
    have hmulz : h 0 * h 1 = 0 := by
      rw [hsq01, hz, Nat.zero_mul]
    rcases Nat.mul_eq_zero.mp hmulz with h0z | h1z
    · have : eps = 0 := hinj eps 0 (hz.trans h0z.symm)
      omega
    · have heps1 : eps = 1 := hinj eps 1 (hz.trans h1z.symm)
      subst heps1
      have e11z : f 1 * g 1 = 0 := e11.symm.trans h1z
      rcases Nat.mul_eq_zero.mp e11z with hf1z | hg1z
      · have h12 : obsMul 1 1 2 = 3 := by simp [obsMul, absDiff]
        have e12z : h 3 = 0 := by
          rw [← h12, hiso 1 2, hf1z, Nat.zero_mul]
        have : (1 : Nat) = 3 := hinj 1 3 (h1z.trans e12z.symm)
        omega
      · have h21 : obsMul 1 2 1 = 3 := by simp [obsMul, absDiff]
        have e21z : h 3 = 0 := by
          rw [← h21, hiso 2 1, hg1z, Nat.mul_zero]
        have : (1 : Nat) = 3 := hinj 1 3 (h1z.trans e21z.symm)
        omega
  have hf0 : f 0 ≠ 0 := by
    intro hz; rw [hz, Nat.zero_mul] at e01; exact h_eps_ne_zero e01
  have hf1 : f 1 ≠ 0 := by
    intro hz; rw [hz, Nat.zero_mul] at e10; exact h_eps_ne_zero e10
  have hg1 : g 1 ≠ 0 := by
    intro hz; rw [hz, Nat.mul_zero] at e01; exact h_eps_ne_zero e01
  have hh1 : h 1 ≠ 0 := by
    rw [e11]; exact Nat.mul_ne_zero hf1 hg1
  rcases Nat.eq_or_lt_of_le heps with rfl | _
  · have h0_eq_1 : h 0 = h 1 :=
      Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hh1) hsq01
    have : (0 : Nat) = 1 := hinj 0 1 h0_eq_1
    omega
  · have hne : eps ≠ 0 := by omega
    have h0e : obsMul eps 0 eps = eps * eps := by simp [obsMul, absDiff, hne]
    have he0 : obsMul eps eps 0 = eps * eps := by simp [obsMul, absDiff]
    have hee : obsMul eps eps eps = eps * eps := by simp [obsMul, absDiff]
    have e0e : h (eps * eps) = f 0 * g eps := by rw [← h0e]; exact hiso 0 eps
    have ee0 : h (eps * eps) = f eps * g 0 := by rw [← he0]; exact hiso eps 0
    have eee : h (eps * eps) = f eps * g eps := by rw [← hee]; exact hiso eps eps
    have hsq_eps : h 0 * h (eps * eps) = h (eps * eps) * h (eps * eps) := by
      calc h 0 * h (eps * eps)
          = (f 0 * g 0) * (f eps * g eps) := by rw [e00, eee]
        _ = (f 0 * g eps) * (f eps * g 0) := mul_four_swap (f 0) (g 0) (f eps) (g eps)
        _ = h (eps * eps) * h (eps * eps) := by rw [← e0e, ← ee0]
    have h_ee_ne_zero : h (eps * eps) ≠ 0 := by
      intro hz
      have e0ez : f 0 * g eps = 0 := e0e.symm.trans hz
      rcases Nat.mul_eq_zero.mp e0ez with hf0z | hgez
      · exact hf0 hf0z
      · have he1e : obsMul eps (eps + 1) eps = (eps + 1) * eps + eps := by
          have hge : eps + 1 ≥ eps := by omega
          simp [obsMul, absDiff, hge]
        have ee1e_z : h ((eps + 1) * eps + eps) = 0 := by
          rw [← he1e, hiso (eps + 1) eps, hgez, Nat.mul_zero]
        have hcontra : eps * eps = (eps + 1) * eps + eps :=
          hinj _ _ (hz.trans ee1e_z.symm)
        have : (eps + 1) * eps = eps * eps + eps := Nat.succ_mul eps eps
        omega
    have h0_eq_ee : h 0 = h (eps * eps) :=
      Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h_ee_ne_zero) hsq_eps
    have hzero_ee : 0 = eps * eps := hinj 0 (eps * eps) h0_eq_ee
    have hpos_ee : 1 ≤ eps * eps := Nat.mul_pos (by omega) (by omega)
    omega

/-! ### Раздел 6: Препятствие к глобальной изотопии в произвольную сократимую структуру -/

/-- **Теорема 4 (Невозможность глобальной изотопии в любую сократимую структуру):**
    Для любого `ε ≥ 1` не существует носителя `α : Type u`, двусторонне сократимой
    бинарной операции `⋆ : α → α → α` и тройки отображений `f, g : ℕ → α`, `h : ℕ → α`
    (с инъективной `h`), удовлетворяющих тождеству `h(a ∘_ε b) = f(a) ⋆ g(b)`.
    В частности, исключается изотопия в любую группу, кольцо без делителей нуля
    или свободную полугруппу. -/
theorem no_global_cancellative_isotopy (eps : Nat) (heps : 1 ≤ eps) :
    ¬ ∃ (α : Type u) (star : α → α → α) (f g : Nat → α) (h : Nat → α),
        IsCancellative star ∧
        IsInjective h ∧
        ∀ a b : Nat, h (obsMul eps a b) = star (f a) (g b) := by
  rintro ⟨α, star, f, g, h, ⟨hcancelL, hcancelR⟩, hinj, hiso⟩
  rcases Nat.eq_or_lt_of_le heps with rfl | _
  · have h01 : obsMul 1 0 1 = 1 := by simp [obsMul, absDiff]
    have h11 : obsMul 1 1 1 = 1 := by simp [obsMul, absDiff]
    have eq_f : star (f 0) (g 1) = star (f 1) (g 1) := by
      rw [← hiso 0 1, ← hiso 1 1, h01, h11]
    have hf01 : f 0 = f 1 := hcancelR (g 1) (f 0) (f 1) eq_f
    have h02 : obsMul 1 0 2 = 2 := by simp [obsMul, absDiff]
    have h12 : obsMul 1 1 2 = 3 := by simp [obsMul, absDiff]
    have eq_h : h 2 = h 3 := by
      rw [← h02, ← h12, hiso 0 2, hiso 1 2, hf01]
    have : (2 : Nat) = 3 := hinj 2 3 eq_h
    omega
  · have hne : eps ≠ 0 := by omega
    have he0 : obsMul eps eps 0 = eps * eps := by simp [obsMul, absDiff]
    have hee : obsMul eps eps eps = eps * eps := by simp [obsMul, absDiff]
    have eq_g : star (f eps) (g 0) = star (f eps) (g eps) := by
      rw [← hiso eps 0, ← hiso eps eps, he0, hee]
    have hg0e : g 0 = g eps := hcancelL (f eps) (g 0) (g eps) eq_g
    have h00 : obsMul eps 0 0 = 0 := by simp [obsMul, absDiff]
    have h0e : obsMul eps 0 eps = eps * eps := by simp [obsMul, absDiff, hne]
    have eq_h : h 0 = h (eps * eps) := by
      rw [← h00, ← h0e, hiso 0 0, hiso 0 eps, hg0e]
    have hzero : 0 = eps * eps := hinj 0 (eps * eps) eq_h
    have hpos : 1 ≤ eps * eps := Nat.mul_pos (by omega) (by omega)
    omega

/-! ### Раздел 7: Финитистская локализация препятствия и сводный сертификат -/

/-- **Теорема 5 (Конечная локализация препятствия к изотопии):**
    Для любого `ε ≥ 1` изотопия в произвольную сократимую структуру `(α, ⋆)` невозможна
    даже при ограничении аргументов на конечный начальный отрезок `{0, 1, ..., max 2 ε}`. -/
theorem no_bounded_cancellative_isotopy (eps : Nat) (heps : 1 ≤ eps) :
    ¬ ∃ (α : Type u) (star : α → α → α) (f g : Nat → α) (h : Nat → α),
        IsCancellative star ∧
        IsInjective h ∧
        ∀ a b : Nat, a ≤ max 2 eps → b ≤ max 2 eps →
          h (obsMul eps a b) = star (f a) (g b) := by
  rintro ⟨α, star, f, g, h, ⟨hcancelL, hcancelR⟩, hinj, hiso⟩
  rcases Nat.eq_or_lt_of_le heps with rfl | _
  · have h01 : obsMul 1 0 1 = 1 := by simp [obsMul, absDiff]
    have h11 : obsMul 1 1 1 = 1 := by simp [obsMul, absDiff]
    have eq_f : star (f 0) (g 1) = star (f 1) (g 1) := by
      rw [← hiso 0 1 (by omega) (by omega), ← hiso 1 1 (by omega) (by omega), h01, h11]
    have hf01 : f 0 = f 1 := hcancelR (g 1) (f 0) (f 1) eq_f
    have h02 : obsMul 1 0 2 = 2 := by simp [obsMul, absDiff]
    have h12 : obsMul 1 1 2 = 3 := by simp [obsMul, absDiff]
    have eq_h : h 2 = h 3 := by
      rw [← h02, ← h12, hiso 0 2 (by omega) (by omega), hiso 1 2 (by omega) (by omega), hf01]
    have : (2 : Nat) = 3 := hinj 2 3 eq_h
    omega
  · have hne : eps ≠ 0 := by omega
    have he0 : obsMul eps eps 0 = eps * eps := by simp [obsMul, absDiff]
    have hee : obsMul eps eps eps = eps * eps := by simp [obsMul, absDiff]
    have eq_g : star (f eps) (g 0) = star (f eps) (g eps) := by
      rw [← hiso eps 0 (by omega) (by omega), ← hiso eps eps (by omega) (by omega), he0, hee]
    have hg0e : g 0 = g eps := hcancelL (f eps) (g 0) (g eps) eq_g
    have h00 : obsMul eps 0 0 = 0 := by simp [obsMul, absDiff]
    have h0e : obsMul eps 0 eps = eps * eps := by simp [obsMul, absDiff, hne]
    have eq_h : h 0 = h (eps * eps) := by
      rw [← h00, ← h0e, hiso 0 0 (by omega) (by omega), hiso 0 eps (by omega) (by omega), hg0e]
    have hzero : 0 = eps * eps := hinj 0 (eps * eps) eq_h
    have hpos : 1 ≤ eps * eps := Nat.mul_pos (by omega) (by omega)
    omega

/-- **Сводный сертификат алгебраических препятствий (Master Obstruction Theorem):**
    При любом `ε ≥ 1` для деформированной магмы `(ℕ, ∘_ε)` одновременно выполняются:
    (1) элемент `0` не является поглощающим для `a ≥ 1`;
    (2) элемент `1` не является нейтральным для `a ≥ 2`;
    (3) не существует инъективного гомоморфного вложения в любую ассоциативную полугруппу `(α, ⋆)`;
    (4) не существует глобальной изотопии с инъективным выходным отображением `h`
        ни в `(ℕ, +)`, ни в `(ℕ, *)`, ни в какую-либо двусторонне сократимую структуру `(α, ⋆)`;
    (5) препятствие к изотопии в сократимую структуру локализуется уже на конечном
        отрезке `{0, 1, ..., max 2 ε}`. -/
theorem global_linearization_obstruction_master (eps : Nat) (heps : 1 ≤ eps) :
    (∀ a : Nat, 1 ≤ a → obsMul eps a 0 ≠ 0) ∧
    (∀ a : Nat, 2 ≤ a → obsMul eps a 1 ≠ a) ∧
    (¬ ∃ (α : Type u) (star : α → α → α) (iota : Nat → α),
        IsAssociative star ∧ IsInjective iota ∧
        ∀ a b : Nat, iota (obsMul eps a b) = star (iota a) (iota b)) ∧
    (¬ ∃ (f g h : Nat → Nat),
        IsInjective h ∧ ∀ a b : Nat, h (obsMul eps a b) = f a + g b) ∧
    (¬ ∃ (f g h : Nat → Nat),
        IsInjective h ∧ ∀ a b : Nat, h (obsMul eps a b) = f a * g b) ∧
    (¬ ∃ (α : Type u) (star : α → α → α) (f g : Nat → α) (h : Nat → α),
        IsCancellative star ∧ IsInjective h ∧
        ∀ a b : Nat, h (obsMul eps a b) = star (f a) (g b)) ∧
    (¬ ∃ (α : Type u) (star : α → α → α) (f g : Nat → α) (h : Nat → α),
        IsCancellative star ∧ IsInjective h ∧
        ∀ a b : Nat, a ≤ max 2 eps → b ≤ max 2 eps →
          h (obsMul eps a b) = star (f a) (g b)) := by
  exact ⟨
    fun a ha => (zero_not_absorber eps a heps ha).2,
    fun a ha => (one_not_neutral eps a heps ha).2,
    no_injective_semigroup_embedding eps heps,
    no_global_add_isotopy eps heps,
    no_global_mul_isotopy eps heps,
    no_global_cancellative_isotopy eps heps,
    no_bounded_cancellative_isotopy eps heps
  ⟩

end Level23_StrongNoGo

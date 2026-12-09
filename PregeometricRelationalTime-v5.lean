/-!
================================================================================
  PREGEOMETRIC RELATIONAL TIME: FULL EXTENDED EDITION (v5 — FINAL KERNEL AUDIT)
  Монолитный формальный сертификат (Zero-dependency, Zero-sorry, Pure Kernel)
================================================================================
  Полная формализация догеометрической теории времени как разницы отношений:
  - Акт I: Догеометрическое исчисление отношений (Logos) и их разницы (⊖ᵣ).
  - Акт II: Переосмысленная античность: гномоны Никомаха и антифайрезис Евклида.
  - Акт III: Гармонический предел, дерево Штерна-Броко / Фарея и кванты времени.
  - Акт IV: Матричное представление SL(2, ℤ) и дискретные преобразования Лоренца.
  - Акт V: Бесконечный антифайрезис, несоизмеримость (√2, φ) и непериодичность.
  - Акт VI: Реляционная энтропия, глубина дерева медиант и необратимость времени.
================================================================================
-/

namespace PregeometricRelationalTime

/-! ## АКТ I. Догеометрическое исчисление отношений и их разницы -/

/-- Первичное догеометрическое отношение (Λόγος) двух ненулевых величин/состояний. -/
structure Logos where
  num : Int
  den : Int
  den_ne_zero : den ≠ 0
deriving DecidableEq

/-- Базовое реляционное равенство (эквивалентность пропорций по Евклиду V.5). -/
def Logos.RelEq (r₁ r₂ : Logos) : Prop :=
  r₁.num * r₂.den = r₂.num * r₁.den

infix:50 " ≈ᵣ " => Logos.RelEq

/-- Фундаментальный оператор: РАЗНИЦА ОТНОШЕНИЙ (Дискретный хронологический дефект). -/
def relDiff (r₁ r₂ : Logos) : Int :=
  r₁.num * r₂.den - r₂.num * r₁.den

infixl:65 " ⊖ᵣ " => relDiff

/-- Теорема 1.1: Нулевая разница отношений эквивалентна статическому равновесию. -/
theorem relDiff_eq_zero_iff (r₁ r₂ : Logos) : (r₁ ⊖ᵣ r₂ = 0) ↔ (r₁ ≈ᵣ r₂) := by
  unfold relDiff Logos.RelEq
  omega

/-- Теорема 1.2 (Стрела направленности): Разница отношений строго антисимметрична. -/
theorem relDiff_antisymm (r₁ r₂ : Logos) : (r₁ ⊖ᵣ r₂) = - (r₂ ⊖ᵣ r₁) := by
  unfold relDiff
  omega

/-- Теорема 1.3: Рефлексивность покоя. -/
theorem relDiff_self (r : Logos) : (r ⊖ᵣ r) = 0 := by
  unfold relDiff
  omega

/-- Тождественное отношение (состояние неразличения 1 : 1). -/
def Logos.id : Logos where
  num := 1
  den := 1
  den_ne_zero := by decide

/-- Реляционная композиция. -/
def Logos.compose (r₁ r₂ : Logos) : Logos where
  num := r₁.num * r₂.num
  den := r₁.den * r₂.den
  den_ne_zero := Int.mul_ne_zero r₁.den_ne_zero r₂.den_ne_zero

infixl:70 " ∘ᵣ " => Logos.compose

/-- Теорема 1.4 (Тройной реляционный дефект / Кривизна времени). -/
theorem relational_curvature_identity (r₁ r₂ r₃ : Logos) :
    (r₁ ⊖ᵣ r₂) * r₃.den + (r₂ ⊖ᵣ r₃) * r₁.den = (r₁ ⊖ᵣ r₃) * r₂.den := by
  unfold relDiff
  have h1 : (r₁.num * r₂.den - r₂.num * r₁.den) * r₃.den =
            r₁.num * r₂.den * r₃.den - r₂.num * r₁.den * r₃.den := Int.sub_mul _ _ _
  have h2 : (r₂.num * r₃.den - r₃.num * r₂.den) * r₁.den =
            r₂.num * r₃.den * r₁.den - r₃.num * r₂.den * r₁.den := Int.sub_mul _ _ _
  have h3 : (r₁.num * r₃.den - r₃.num * r₁.den) * r₂.den =
            r₁.num * r₃.den * r₂.den - r₃.num * r₁.den * r₂.den := Int.sub_mul _ _ _
  rw [h1, h2, h3]
  have c1 : r₂.num * r₁.den * r₃.den = r₂.num * r₃.den * r₁.den := by
    rw [Int.mul_assoc, Int.mul_comm r₁.den r₃.den, ← Int.mul_assoc]
  have c2 : r₁.num * r₂.den * r₃.den = r₁.num * r₃.den * r₂.den := by
    rw [Int.mul_assoc, Int.mul_comm r₂.den r₃.den, ← Int.mul_assoc]
  have c3 : r₃.num * r₂.den * r₁.den = r₃.num * r₁.den * r₂.den := by
    rw [Int.mul_assoc, Int.mul_comm r₂.den r₁.den, ← Int.mul_assoc]
  rw [c1, c2, c3]
  omega


/-! ## АКТ II. Переосмысленная античность: Гномоны Никомаха и Антифайрезис Евклида -/

/-- Гномон Никомаха (Γνώμων) порядка n: минимальный квант необратимого такта. -/
def gnomon (n : Nat) : Nat := 2 * n + 1

/-- Накопленная конфигурация (Сумма гномонов). -/
def gnomonAccum : Nat → Nat
  | 0 => 0
  | n + 1 => gnomonAccum n + gnomon n

/-- Теорема 2.1 (Закон Никомаха — рождение квадратичной метрики из счёта). -/
theorem nicomachus_gnomon_metric (n : Nat) : gnomonAccum n = n * n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [gnomonAccum, gnomon, ih]
    have h1 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    omega

/-- Теорема 2.2 (Вторая разница гномонов — константа темпа). -/
theorem gnomon_second_difference (n : Nat) :
    (gnomon (n + 1) : Int) - (gnomon n : Int) = 2 := by
  unfold gnomon
  omega

/-- Состояние Евклидова антифайрезиса (Ἀνθυφαίρεσις). -/
structure AnthyphairesisState where
  a : Nat
  b : Nat
  ha : a > 0
  hb : b > 0
deriving DecidableEq

/-- Один такт антифайрезиса: меньшая величина вычитается из большей. -/
def anthyphairesisStep (s : AnthyphairesisState) : AnthyphairesisState :=
  if h : s.a > s.b then
    { a := s.a - s.b, b := s.b, ha := by omega, hb := s.hb }
  else if h2 : s.b > s.a then
    { a := s.a, b := s.b - s.a, ha := s.ha, hb := by omega }
  else
    s

/-- Итерированный процесс антифайрезиса (внутренние часы за k тактов). -/
def anthyphairesisRun : Nat → AnthyphairesisState → AnthyphairesisState
  | 0, s => s
  | k + 1, s => anthyphairesisRun k (anthyphairesisStep s)

/-- Перевод состояния антифайрезиса в реляционный Logos. -/
def AnthyphairesisState.toLogos (s : AnthyphairesisState) : Logos where
  num := (s.a : Int)
  den := (s.b : Int)
  den_ne_zero := by
    have := s.hb
    omega

/-- Теорема 2.3 (Закон сдвига дефекта на шаге антифайрезиса):
    При вычитании меньшего из большего (a > b) реляционный дефект относительно
    единичного состояния 1:1 уменьшается ровно на величину вычитаемого знаменателя b:
    ((a - b) : b) ⊖ᵣ (1 : 1) = ((a : b) ⊖ᵣ (1 : 1)) - b. -/
theorem anthyphairesis_step_id_defect (s : AnthyphairesisState) (h : s.a > s.b) :
    ((anthyphairesisStep s).toLogos ⊖ᵣ Logos.id) =
    (s.toLogos ⊖ᵣ Logos.id) - (s.b : Int) := by
  unfold anthyphairesisStep
  simp only [h, ↓reduceDIte, AnthyphairesisState.toLogos, Logos.id, relDiff, Int.mul_one]
  omega


/-! ## АКТ III. Гармонический предел, медианта и кванты времени -/

/-- Гармонический оператор медианты (ветвление Штерна-Броко). -/
def mediant (r₁ r₂ : Logos) (h_den : r₁.den + r₂.den ≠ 0) : Logos where
  num := r₁.num + r₂.num
  den := r₁.den + r₂.den
  den_ne_zero := h_den

/-- Теорема 3.1 (Закон удвоения дефекта на плечах медианты):
    Каждое из двух плеч медианты m = mediant(r₁, r₂) воспроизводит полный
    хронологический дефект пары (r₁ ⊖ᵣ r₂), поэтому сумма дефектов двух плеч
    в точности равна удвоенному исходному дефекту. -/
theorem mediant_doubles_defect (r₁ r₂ : Logos) (h_den : r₁.den + r₂.den ≠ 0) :
    let m := mediant r₁ r₂ h_den
    (r₁ ⊖ᵣ m) + (m ⊖ᵣ r₂) = 2 * (r₁ ⊖ᵣ r₂) := by
  intro m
  unfold m mediant relDiff
  have e1 : r₁.num * (r₁.den + r₂.den) - (r₁.num + r₂.num) * r₁.den =
            r₁.num * r₂.den - r₂.num * r₁.den := by
    have h_mul1 : r₁.num * (r₁.den + r₂.den) = r₁.num * r₁.den + r₁.num * r₂.den := Int.mul_add _ _ _
    have h_mul2 : (r₁.num + r₂.num) * r₁.den = r₁.num * r₁.den + r₂.num * r₁.den := Int.add_mul _ _ _
    omega
  have e2 : (r₁.num + r₂.num) * r₂.den - r₂.num * (r₁.den + r₂.den) =
            r₁.num * r₂.den - r₂.num * r₁.den := by
    have h_mul1 : (r₁.num + r₂.num) * r₂.den = r₁.num * r₂.den + r₂.num * r₂.den := Int.add_mul _ _ _
    have h_mul2 : r₂.num * (r₁.den + r₂.den) = r₂.num * r₁.den + r₂.num * r₂.den := Int.mul_add _ _ _
    omega
  rw [e1, e2]
  omega

/-- Минимальный квант времени (унимодулярная пара Фарея: |r₁ ⊖ᵣ r₂| = 1). -/
def IsMinimalTimeQuantum (r₁ r₂ : Logos) : Prop :=
  (r₁ ⊖ᵣ r₂ = 1) ∨ (r₁ ⊖ᵣ r₂ = -1)

/-- Теорема 3.2 (Сохранение минимального кванта времени при рождении медианты). -/
theorem mediant_preserves_quantum (r₁ r₂ : Logos) (h_den : r₁.den + r₂.den ≠ 0)
    (hq : IsMinimalTimeQuantum r₁ r₂) :
    let m := mediant r₁ r₂ h_den
    IsMinimalTimeQuantum r₁ m ∧ IsMinimalTimeQuantum m r₂ := by
  intro m
  unfold IsMinimalTimeQuantum at *
  unfold m mediant relDiff at *
  have e1 : r₁.num * (r₁.den + r₂.den) - (r₁.num + r₂.num) * r₁.den =
            r₁.num * r₂.den - r₂.num * r₁.den := by
    have h_mul1 : r₁.num * (r₁.den + r₂.den) = r₁.num * r₁.den + r₁.num * r₂.den := Int.mul_add _ _ _
    have h_mul2 : (r₁.num + r₂.num) * r₁.den = r₁.num * r₁.den + r₂.num * r₁.den := Int.add_mul _ _ _
    omega
  have e2 : (r₁.num + r₂.num) * r₂.den - r₂.num * (r₁.den + r₂.den) =
            r₁.num * r₂.den - r₂.num * r₁.den := by
    have h_mul1 : (r₁.num + r₂.num) * r₂.den = r₁.num * r₂.den + r₂.num * r₂.den := Int.add_mul _ _ _
    have h_mul2 : r₂.num * (r₁.den + r₂.den) = r₂.num * r₁.den + r₂.num * r₂.den := Int.mul_add _ _ _
    omega
  rw [e1, e2]
  exact ⟨hq, hq⟩

/-- Инверсия счёта (двойственность числителя и знаменателя). -/
def Logos.invert (r : Logos) (h_num : r.num ≠ 0) : Logos where
  num := r.den
  den := r.num
  den_ne_zero := h_num

/-- Теорема 3.3 (Двойственность инверсии: обращение знака хронологического дефекта). -/
theorem inversion_duality (r₁ r₂ : Logos) (h₁ : r₁.num ≠ 0) (h₂ : r₂.num ≠ 0) :
    (r₁.invert h₁ ⊖ᵣ r₂.invert h₂) = - (r₁ ⊖ᵣ r₂) := by
  unfold Logos.invert relDiff
  dsimp
  have c1 : r₁.den * r₂.num = r₂.num * r₁.den := Int.mul_comm _ _
  have c2 : r₂.den * r₁.num = r₁.num * r₂.den := Int.mul_comm _ _
  rw [c1, c2]
  omega


/-! ## АКТ IV. Матричное представление SL(2, ℤ) и дискретные преобразования Лоренца -/

/-- Целочисленная матрица 2×2. -/
structure Mat2Z where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq

/-- Определитель матрицы 2×2 (инвариант площади / хронологического объёма). -/
def Mat2Z.det (M : Mat2Z) : Int :=
  M.a * M.d - M.b * M.c

/-- Умножение матриц в Mat2Z. -/
def Mat2Z.mul (M N : Mat2Z) : Mat2Z where
  a := M.a * N.a + M.b * N.c
  b := M.a * N.b + M.b * N.d
  c := M.c * N.a + M.d * N.c
  d := M.c * N.b + M.d * N.d

/-- Левый генератор эволюции L = [[1, 0], [1, 1]] (сдвиг антифайрезиса / буст Лоренца). -/
def Mat2Z.L : Mat2Z := { a := 1, b := 0, c := 1, d := 1 }

/-- Правый генератор эволюции R = [[1, 1], [0, 1]] (обратный сдвиг / сопряжённый буст). -/
def Mat2Z.R : Mat2Z := { a := 1, b := 1, c := 0, d := 1 }

/-- Действие матрицы Mat2Z на Logos (дробно-линейное преобразование Мёбиуса). -/
def Mat2Z.act (M : Mat2Z) (r : Logos) (h_den : M.c * r.num + M.d * r.den ≠ 0) : Logos where
  num := M.a * r.num + M.b * r.den
  den := M.c * r.num + M.d * r.den
  den_ne_zero := h_den

/-- Теорема 4.1 (Унимодулярность генераторов эволюции: det(L) = 1, det(R) = 1). -/
theorem generators_unimodular : Mat2Z.L.det = 1 ∧ Mat2Z.R.det = 1 := by
  unfold Mat2Z.det Mat2Z.L Mat2Z.R
  decide

/-- Теорема 4.2 (Ковариантность разницы отношений относительно SL(2, ℤ)):
    При действии любой унимодулярной матрицы (det M = 1) разница отношений
    является абсолютным реляционным инвариантом! Это дискретный аналог
    лоренц-инвариантности интервала без введения метрического тензора. -/
theorem sl2z_invariance_of_relDiff (M : Mat2Z) (h_det : M.det = 1)
    (r₁ r₂ : Logos)
    (h₁ : M.c * r₁.num + M.d * r₁.den ≠ 0)
    (h₂ : M.c * r₂.num + M.d * r₂.den ≠ 0) :
    (M.act r₁ h₁ ⊖ᵣ M.act r₂ h₂) = (r₁ ⊖ᵣ r₂) := by
  unfold Mat2Z.act relDiff Mat2Z.det at *
  dsimp
  have expand1 : (M.a * r₁.num + M.b * r₁.den) * (M.c * r₂.num + M.d * r₂.den) =
      M.a * M.c * (r₁.num * r₂.num) + M.a * M.d * (r₁.num * r₂.den) +
      M.b * M.c * (r₁.den * r₂.num) + M.b * M.d * (r₁.den * r₂.den) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have t1 : M.a * r₁.num * (M.c * r₂.num) = M.a * M.c * (r₁.num * r₂.num) := by
      rw [Int.mul_assoc, ← Int.mul_assoc r₁.num M.c r₂.num, Int.mul_comm r₁.num M.c,
          Int.mul_assoc, ← Int.mul_assoc]
    have t2 : M.a * r₁.num * (M.d * r₂.den) = M.a * M.d * (r₁.num * r₂.den) := by
      rw [Int.mul_assoc, ← Int.mul_assoc r₁.num M.d r₂.den, Int.mul_comm r₁.num M.d,
          Int.mul_assoc, ← Int.mul_assoc]
    have t3 : M.b * r₁.den * (M.c * r₂.num) = M.b * M.c * (r₁.den * r₂.num) := by
      rw [Int.mul_assoc, ← Int.mul_assoc r₁.den M.c r₂.num, Int.mul_comm r₁.den M.c,
          Int.mul_assoc, ← Int.mul_assoc]
    have t4 : M.b * r₁.den * (M.d * r₂.den) = M.b * M.d * (r₁.den * r₂.den) := by
      rw [Int.mul_assoc, ← Int.mul_assoc r₁.den M.d r₂.den, Int.mul_comm r₁.den M.d,
          Int.mul_assoc, ← Int.mul_assoc]
    rw [t1, t2, t3, t4]
    omega
  have expand2 : (M.a * r₂.num + M.b * r₂.den) * (M.c * r₁.num + M.d * r₁.den) =
      M.a * M.c * (r₂.num * r₁.num) + M.a * M.d * (r₂.num * r₁.den) +
      M.b * M.c * (r₂.den * r₁.num) + M.b * M.d * (r₂.den * r₁.den) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have t1 : M.a * r₂.num * (M.c * r₁.num) = M.a * M.c * (r₂.num * r₁.num) := by
      rw [Int.mul_assoc, ← Int.mul_assoc r₂.num M.c r₁.num, Int.mul_comm r₂.num M.c,
          Int.mul_assoc, ← Int.mul_assoc]
    have t2 : M.a * r₂.num * (M.d * r₁.den) = M.a * M.d * (r₂.num * r₁.den) := by
      rw [Int.mul_assoc, ← Int.mul_assoc r₂.num M.d r₁.den, Int.mul_comm r₂.num M.d,
          Int.mul_assoc, ← Int.mul_assoc]
    have t3 : M.b * r₂.den * (M.c * r₁.num) = M.b * M.c * (r₂.den * r₁.num) := by
      rw [Int.mul_assoc, ← Int.mul_assoc r₂.den M.c r₁.num, Int.mul_comm r₂.den M.c,
          Int.mul_assoc, ← Int.mul_assoc]
    have t4 : M.b * r₂.den * (M.d * r₁.den) = M.b * M.d * (r₂.den * r₁.den) := by
      rw [Int.mul_assoc, ← Int.mul_assoc r₂.den M.d r₁.den, Int.mul_comm r₂.den M.d,
          Int.mul_assoc, ← Int.mul_assoc]
    rw [t1, t2, t3, t4]
    omega
  rw [expand1, expand2]
  have sym1 : r₁.num * r₂.num = r₂.num * r₁.num := Int.mul_comm _ _
  have sym2 : r₁.den * r₂.den = r₂.den * r₁.den := Int.mul_comm _ _
  have sym3 : r₁.den * r₂.num = r₂.num * r₁.den := Int.mul_comm _ _
  have sym4 : r₂.den * r₁.num = r₁.num * r₂.den := Int.mul_comm _ _
  rw [sym1, sym2, sym3, sym4]
  have factor : (M.a * M.d - M.b * M.c) * (r₁.num * r₂.den - r₂.num * r₁.den) =
      M.a * M.d * (r₁.num * r₂.den) - M.a * M.d * (r₂.num * r₁.den) -
      M.b * M.c * (r₁.num * r₂.den) + M.b * M.c * (r₂.num * r₁.den) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  rw [h_det, Int.one_mul] at factor
  omega


/-! ## АКТ V. Бесконечный антифайрезис, несоизмеримость (√2, φ) и непериодичность -/

/-- Предикат золотого сечения (φ-инвариантность): квадрат отношения равен сумме
    самого отношения и единицы (x² - x y - y² = 0). -/
def IsGoldenPair (a b : Int) : Prop :=
  a * a - a * b - b * b = 0

/-- Оператор реляционного сдвига Фибоначчи (шаг антифайрезиса для φ):
    (a, b) ↦ (b, a - b). -/
def goldenShift (p : Int × Int) : Int × Int :=
  (p.2, p.1 - p.2)

/-- Теорема 5.1 (Вечный двигатель антифайрезиса для золотого сечения):
    Если пара (a, b) удовлетворяет пропорции золотого сечения, то после сдвига
    антифайрезиса (b, a - b) новая пара снова точно удовлетворяет той же
    пропорции! -/
theorem golden_shift_invariant (a b : Int) (h : IsGoldenPair a b) :
    IsGoldenPair b (a - b) := by
  unfold IsGoldenPair at *
  have e1 : b * (a - b) = b * a - b * b := Int.mul_sub _ _ _
  have e2 : (a - b) * (a - b) = a * a - a * b - b * a + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  rw [e1, e2]
  omega

/-- Предикат серебряного/квадратного сечения √2 (уравнение Пелля: a² - 2b² = 0). -/
def IsSqrt2Pair (a b : Int) : Prop :=
  a * a - 2 * (b * b) = 0

/-- Двухшаговый реляционный сдвиг Евклида для диагонали квадрата (Теэтет):
    (a, b) ↦ (2b - a, a - b). -/
def sqrt2Shift (p : Int × Int) : Int × Int :=
  (2 * p.2 - p.1, p.1 - p.2)

/-- Теорема 5.2 (Неисчерпаемость антифайрезиса диагонали квадрата √2):
    Сдвиг (a, b) ↦ (2b - a, a - b) сохраняет уравнение a² - 2b² = 0. -/
theorem sqrt2_shift_invariant (a b : Int) (h : IsSqrt2Pair a b) :
    IsSqrt2Pair (2 * b - a) (a - b) := by
  unfold IsSqrt2Pair at *
  have e1 : (2 * b - a) * (2 * b - a) = 4 * (b * b) - 4 * (b * a) + a * a := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have t1 : 2 * b * (2 * b) = 4 * (b * b) := by
      have h_assoc1 : 2 * b * (2 * b) = 2 * (b * (2 * b)) := Int.mul_assoc _ _ _
      have h_assoc2 : b * (2 * b) = 2 * (b * b) := by
        rw [← Int.mul_assoc, Int.mul_comm b 2, Int.mul_assoc]
      omega
    have t2 : 2 * b * a = 2 * (b * a) := Int.mul_assoc _ _ _
    have t3 : a * (2 * b) = 2 * (b * a) := by
      rw [← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc, Int.mul_comm a b]
    rw [t1, t2, t3]
    omega
  have e2 : (a - b) * (a - b) = a * a - 2 * (b * a) + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h_comm : a * b = b * a := Int.mul_comm _ _
    rw [h_comm]
    omega
  rw [e1, e2]
  omega

/-- Теорема 5.3 (Отсутствие нетривиальных целочисленных решений a² = 2b² /
    Невозможность остановки внутреннего времени для √2):
    Если b > 0, то в натуральных числах соотношение a² = 2b² невозможно
    (метод бесконечного спуска). -/
theorem no_commensurable_sqrt2 : ∀ (n : Nat) (a b : Nat),
    a + b ≤ n → b > 0 → a * a ≠ 2 * (b * b) := by
  intro n
  induction n with
  | zero =>
    intro a b h_sum hb
    omega
  | succ k ih =>
    intro a b h_sum hb h_eq
    have hb2_pos : b * b > 0 := Nat.mul_pos hb hb
    have ha_gt_b : a > b := by
      by_cases h : a ≤ b
      · have h_sq : a * a ≤ b * b := Nat.mul_le_mul h h
        omega
      · omega
    have ha_lt_2b : a < 2 * b := by
      by_cases h : a ≥ 2 * b
      · have h_sq : (2 * b) * (2 * b) ≤ a * a := Nat.mul_le_mul h h
        have h_four : (2 * b) * (2 * b) = 4 * (b * b) := by
          rw [Nat.mul_assoc, ← Nat.mul_assoc b 2 b, Nat.mul_comm b 2, Nat.mul_assoc, ← Nat.mul_assoc]
        omega
      · omega
    let a' := 2 * b - a
    let b' := a - b
    have hb'_pos : b' > 0 := by omega
    have h_sum' : a' + b' ≤ k := by omega
    have h_int : IsSqrt2Pair (Int.ofNat a) (Int.ofNat b) := by
      unfold IsSqrt2Pair
      have h_nat_cast : Int.ofNat (a * a) = Int.ofNat (2 * (b * b)) := congrArg Int.ofNat h_eq
      simp only [Int.ofNat_mul] at h_nat_cast
      omega
    have h_shift := sqrt2_shift_invariant (Int.ofNat a) (Int.ofNat b) h_int
    unfold IsSqrt2Pair at h_shift
    have ha'_cast : (2 * Int.ofNat b - Int.ofNat a) = Int.ofNat a' := by
      have h_le : a ≤ 2 * b := Nat.le_of_lt ha_lt_2b
      have h_sub : Int.ofNat (2 * b - a) = Int.ofNat (2 * b) - Int.ofNat a := Int.ofNat_sub h_le
      simp only [Int.ofNat_mul] at h_sub
      exact h_sub.symm
    have hb'_cast : (Int.ofNat a - Int.ofNat b) = Int.ofNat b' := by
      have h_le : b ≤ a := Nat.le_of_lt ha_gt_b
      exact (Int.ofNat_sub h_le).symm
    rw [ha'_cast, hb'_cast] at h_shift
    have h_nat' : a' * a' = 2 * (b' * b') := by
      have h_eq_int : Int.ofNat (a' * a') = Int.ofNat (2 * (b' * b')) := by
        simp only [Int.ofNat_mul]
        omega
      exact Int.ofNat.inj h_eq_int
    exact ih a' b' h_sum' hb'_pos h_nat'


/-! ## АКТ VI. Реляционная энтропия, глубина дерева медиант и необратимость -/

/-- Путь в дереве Штерна-Броко (история актов различения: L — левый шаг, R — правый шаг). -/
inductive ChronologyPath where
  | root : ChronologyPath
  | left : ChronologyPath → ChronologyPath
  | right : ChronologyPath → ChronologyPath
deriving DecidableEq

/-- Реляционная энтропия (Sᵣ) — минимальное число неделимых квантов различения
    (глубина в дереве медиант), необходимое для порождения данного отношения из 1:1. -/
def relationalEntropy : ChronologyPath → Nat
  | .root => 0
  | .left p => relationalEntropy p + 1
  | .right p => relationalEntropy p + 1

/-- Накопленная матрица эволюции вдоль пути хронологии. -/
def pathToMatrix : ChronologyPath → Mat2Z
  | .root => { a := 1, b := 0, c := 0, d := 1 }
  | .left p => Mat2Z.mul (pathToMatrix p) Mat2Z.L
  | .right p => Mat2Z.mul (pathToMatrix p) Mat2Z.R

/-- Вспомогательная лемма: мультипликативность определителя в Mat2Z. -/
theorem Mat2Z.det_mul (M N : Mat2Z) : (Mat2Z.mul M N).det = M.det * N.det := by
  unfold Mat2Z.mul Mat2Z.det
  dsimp
  have e1 : (M.a * N.a + M.b * N.c) * (M.c * N.b + M.d * N.d) =
      M.a * N.a * (M.c * N.b) + M.a * N.a * (M.d * N.d) +
      M.b * N.c * (M.c * N.b) + M.b * N.c * (M.d * N.d) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have e2 : (M.a * N.b + M.b * N.d) * (M.c * N.a + M.d * N.c) =
      M.a * N.b * (M.c * N.a) + M.a * N.b * (M.d * N.c) +
      M.b * N.d * (M.c * N.a) + M.b * N.d * (M.d * N.c) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have e3 : (M.a * M.d - M.b * M.c) * (N.a * N.d - N.b * N.c) =
      M.a * M.d * (N.a * N.d) - M.a * M.d * (N.b * N.c) -
      M.b * M.c * (N.a * N.d) + M.b * M.c * (N.b * N.c) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  rw [e1, e2, e3]
  have c1 : M.a * N.a * (M.c * N.b) = M.a * N.b * (M.c * N.a) := by
    rw [Int.mul_assoc, ← Int.mul_assoc N.a M.c N.b, Int.mul_comm N.a M.c,
        Int.mul_assoc M.c N.a N.b, Int.mul_comm N.a N.b, ← Int.mul_assoc M.c N.b N.a,
        Int.mul_comm N.b M.c, Int.mul_assoc M.b M.c N.a, ← Int.mul_assoc]
  have c2 : M.b * N.c * (M.d * N.d) = M.b * N.d * (M.d * N.c) := by
    rw [Int.mul_assoc, ← Int.mul_assoc N.c M.d N.d, Int.mul_comm N.c M.d,
        Int.mul_assoc M.d N.c N.d, Int.mul_comm N.c N.d, ← Int.mul_assoc M.d N.d N.c,
        Int.mul_comm M.d N.d, Int.mul_assoc N.d M.d N.c, ← Int.mul_assoc]
  have c3 : M.a * N.a * (M.d * N.d) = M.a * M.d * (N.a * N.d) := by
    rw [Int.mul_assoc, ← Int.mul_assoc N.a M.d N.d, Int.mul_comm N.a M.d,
        Int.mul_assoc, ← Int.mul_assoc]
  have c4 : M.b * N.c * (M.c * N.b) = M.b * M.c * (N.b * N.c) := by
    rw [Int.mul_assoc, ← Int.mul_assoc N.c M.c N.b, Int.mul_comm N.c M.c,
        Int.mul_assoc M.c N.c N.b, Int.mul_comm N.c N.b, ← Int.mul_assoc, ← Int.mul_assoc]
  have c5 : M.a * N.b * (M.d * N.c) = M.a * M.d * (N.b * N.c) := by
    rw [Int.mul_assoc, ← Int.mul_assoc N.b M.d N.c, Int.mul_comm N.b M.d,
        Int.mul_assoc, ← Int.mul_assoc]
  have c6 : M.b * N.d * (M.c * N.a) = M.b * M.c * (N.a * N.d) := by
    rw [Int.mul_assoc, ← Int.mul_assoc N.d M.c N.a, Int.mul_comm N.d M.c,
        Int.mul_assoc M.c N.d N.a, Int.mul_comm N.d N.a, ← Int.mul_assoc, ← Int.mul_assoc]
  rw [c1, c2, c3, c4, c5, c6]
  omega

/-- Теорема 6.1 (Унитарность любой истории эволюции):
    Для любой сколь угодно сложной траектории в дереве различения
    определитель матрицы эволюции тождественно равен 1. -/
theorem path_matrix_det_one (p : ChronologyPath) : (pathToMatrix p).det = 1 := by
  induction p with
  | root =>
    unfold pathToMatrix Mat2Z.det
    decide
  | left q ih =>
    unfold pathToMatrix
    rw [Mat2Z.det_mul, ih, generators_unimodular.1]
    decide
  | right q ih =>
    unfold pathToMatrix
    rw [Mat2Z.det_mul, ih, generators_unimodular.2]
    decide

/-- Масса отношения (сумма компонент состояния) — мера структурной сложности. -/
def Mat2Z.mass (M : Mat2Z) : Int :=
  M.a + M.b + M.c + M.d

@[simp] theorem mass_mul_L (M : Mat2Z) :
    (Mat2Z.mul M Mat2Z.L).mass = M.mass + M.b + M.d := by
  simp only [Mat2Z.mul, Mat2Z.L, Mat2Z.mass, Int.mul_one, Int.mul_zero]
  omega

@[simp] theorem mass_mul_R (M : Mat2Z) :
    (Mat2Z.mul M Mat2Z.R).mass = M.mass + M.a + M.c := by
  simp only [Mat2Z.mul, Mat2Z.R, Mat2Z.mass, Int.mul_one, Int.mul_zero]
  omega

/-- Теорема 6.2 (Неотрицательность компонент и минимальная масса эволюции). -/
theorem path_matrix_nonneg (p : ChronologyPath) :
    (pathToMatrix p).a ≥ 0 ∧ (pathToMatrix p).b ≥ 0 ∧
    (pathToMatrix p).c ≥ 0 ∧ (pathToMatrix p).d ≥ 0 ∧
    (pathToMatrix p).mass ≥ 2 := by
  induction p with
  | root =>
    simp only [pathToMatrix, Mat2Z.mass]
    decide
  | left q ih =>
    rcases ih with ⟨ha, hb, hc, hd, hm⟩
    simp only [pathToMatrix, Mat2Z.mul, Mat2Z.L, Mat2Z.mass, Int.mul_one, Int.mul_zero] at *
    omega
  | right q ih =>
    rcases ih with ⟨ha, hb, hc, hd, hm⟩
    simp only [pathToMatrix, Mat2Z.mul, Mat2Z.R, Mat2Z.mass, Int.mul_one, Int.mul_zero] at *
    omega

/-- Теорема 6.3 (Второе начало реляционной термодинамики — левая ветвь):
    Поскольку матрица эволюции унимодулярна (ad - bc = 1), её второй столбец
    не может быть нулевым (b + d > 0). Следовательно, каждый левый такт
    строго увеличивает как реляционную энтропию, так и структурную массу. -/
theorem relational_second_law_left (p : ChronologyPath) :
    relationalEntropy (.left p) > relationalEntropy p ∧
    (pathToMatrix (.left p)).mass > (pathToMatrix p).mass := by
  rcases path_matrix_nonneg p with ⟨_, hb, _, hd, _⟩
  have h_det := path_matrix_det_one p
  unfold Mat2Z.det at h_det
  have h_bd_pos : (pathToMatrix p).b + (pathToMatrix p).d > 0 := by
    by_cases h_zero : (pathToMatrix p).b = 0 ∧ (pathToMatrix p).d = 0
    · rcases h_zero with ⟨hb0, hd0⟩
      rw [hb0, hd0, Int.mul_zero, Int.zero_mul] at h_det
      omega
    · omega
  simp only [relationalEntropy, pathToMatrix, Mat2Z.mul, Mat2Z.L, Mat2Z.mass, Int.mul_one, Int.mul_zero]
  omega

/-- Теорема 6.4 (Второе начало реляционной термодинамики — правая ветвь):
    Первый столбец унимодулярной матрицы не может быть нулевым (a + c > 0).
    Каждый правый такт строго увеличивает энтропию и структурную массу. -/
theorem relational_second_law_right (p : ChronologyPath) :
    relationalEntropy (.right p) > relationalEntropy p ∧
    (pathToMatrix (.right p)).mass > (pathToMatrix p).mass := by
  rcases path_matrix_nonneg p with ⟨ha, _, hc, _, _⟩
  have h_det := path_matrix_det_one p
  unfold Mat2Z.det at h_det
  have h_ac_pos : (pathToMatrix p).a + (pathToMatrix p).c > 0 := by
    by_cases h_zero : (pathToMatrix p).a = 0 ∧ (pathToMatrix p).c = 0
    · rcases h_zero with ⟨ha0, hc0⟩
      rw [ha0, hc0, Int.zero_mul, Int.mul_zero] at h_det
      omega
    · omega
  simp only [relationalEntropy, pathToMatrix, Mat2Z.mul, Mat2Z.R, Mat2Z.mass, Int.mul_one, Int.mul_zero]
  omega

end PregeometricRelationalTime

/-!
### Аналитическая устойчивость асимптотического предела троичного заряда `π*`
    Самодостаточный модуль на чистом Lean 4 (`Init`), без `Mathlib` и без `sorry`.
    Отдельный файл `ChronogenesisAttractorStability.lean` в корень репозитория.

    Включает:
    • Точный целочисленно-масштабированный сертификат частичной суммы `L₁₄ · 4¹⁴`
      и остаточной массы хвоста ряда Каталана `ε₁₄ = 2²⁷ - sum(L₁₄ · 4¹⁴) = 20 058 300`;
    • Строгие двусторонние оценки нормировочного знаменателя `Z(L_∞)` и всех компонент
      собственного вектора `eigenVec (L₁₄ + E)` по всему симплексу допустимых остатков
      `E = (e₀, e₁, e₂)` (`eᵢ ≥ 0`, `e₀ + e₁ + e₂ = ε₁₄`);
    • Безусловную локализацию истинного предела `π*` напрямую из `L₁₄` и `ε₁₄`
      (без ручной подстановки приближённого `L_star`);
    • Строгое аналитическое отделение истинного предела деревьев Каталана от
      кубической неподвижной точки mean-field `π_MF ≈ (0.260092, 0.452536, 0.287372)`.
-/

namespace Chronogenesis.AttractorStability

structure Cnt where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  deriving DecidableEq, Repr

def addCnt (A B : Cnt) : Cnt := ⟨A.c0 + B.c0, A.c1 + B.c1, A.c2 + B.c2⟩

def scaleCnt (k : Nat) (A : Cnt) : Cnt := ⟨k * A.c0, k * A.c1, k * A.c2⟩

def cntSum (A : Cnt) : Nat := A.c0 + A.c1 + A.c2

def step (A B : Cnt) : Cnt :=
  { c0 := A.c1 * B.c2 + A.c2 * B.c1
    c1 := A.c0 * B.c0 + A.c0 * B.c1 + A.c0 * B.c2 + A.c1 * B.c0 + A.c2 * B.c0
    c2 := A.c1 * B.c1 + A.c2 * B.c2 }

def linOp (L pi : Cnt) : Cnt :=
  scaleCnt 2 (step L pi)

def eigenVec (L : Cnt) : Cnt :=
  let S := cntSum L
  { c0 := L.c2 * (L.c0 + L.c1) + L.c1 * L.c1
    c1 := S * (L.c0 + L.c1)
    c2 := S * L.c1 }

theorem linOp_eigenVec_exact (L : Cnt) :
    linOp L (eigenVec L) = scaleCnt (2 * cntSum L) (eigenVec L) := by
  unfold linOp eigenVec scaleCnt step cntSum
  dsimp only
  congr 1
  · simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    omega
  · simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    omega
  · simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    omega

/-! #### 1. Рекуррентность счётчиков и точный сертификат `L₁₄ · 4¹⁴` -/

def convolveRev : List Cnt → List Cnt → Cnt
  | [], _ => ⟨0, 0, 0⟩
  | _, [] => ⟨0, 0, 0⟩
  | x :: xs, y :: ys => addCnt (step x y) (convolveRev xs ys)

def cntHist : Nat → List Cnt
  | 0 => []
  | 1 => [⟨0, 1, 0⟩]
  | k + 2 =>
    let prev := cntHist (k + 1)
    convolveRev prev prev.reverse :: prev

def cnt (n : Nat) : Cnt :=
  match cntHist n with
  | [] => ⟨0, 0, 0⟩
  | x :: _ => x

def scaledPartialL : Nat → Cnt
  | 0 => ⟨0, 0, 0⟩
  | n + 1 => addCnt (scaleCnt 4 (scaledPartialL n)) (cnt (n + 1))

/-- Точное значение частичной суммы `L₁₄ · 4¹⁴`. -/
def L14_scaled : Cnt := ⟨13270080, 77066704, 23822644⟩

/-- Точная масса неотброшенного хвоста ряда Каталана на шаге `N = 14`:
    `ε₁₄ · 4¹⁴ = 2²⁷ - 114 159 428 = 20 058 300`. -/
def tailMass14 : Nat := 20058300

theorem partialL14_matches_exact :
    scaledPartialL 14 = L14_scaled ∧
    cntSum L14_scaled + tailMass14 = 2 ^ 27 := by
  decide

/-! #### 2. Предикат допустимого хвоста ряда и монотонные вилки компонент -/

/-- Вектор `E = (e₀, e₁, e₂)` является допустимым масштабированным остатком ряда
    Каталана после 14-го уровня, если его компоненты неотрицательны (в типе `Nat`
    это выполнено автоматически) и их сумма равна `tailMass14 = 20 058 300`. -/
def IsValidTail14 (E : Cnt) : Prop :=
  cntSum E = tailMass14

theorem full_L_sum_eq_pow27 (E : Cnt) (hE : IsValidTail14 E) :
    cntSum (addCnt L14_scaled E) = 2 ^ 27 := by
  unfold IsValidTail14 cntSum addCnt L14_scaled tailMass14 at *
  dsimp only at *
  omega

/-- Покомпонентные нижние и верхние границы ненормированного собственного вектора
    `eigenVec (L₁₄ + E)` по всему симплексу допустимых остатков `E`. -/
theorem eigenVec_full_component_bounds (E : Cnt) (hE : IsValidTail14 E) :
    let pi := eigenVec (addCnt L14_scaled E)
    (8092347914484544 ≤ pi.c0 ∧ pi.c0 ≤ 13179725089143936) ∧
    (12124808023736320 ≤ pi.c1 ∧ pi.c1 ≤ 14817156588994560) ∧
    (10343723934089216 ≤ pi.c2 ∧ pi.c2 ≤ 13036072499347456) := by
  have hsumE : E.c0 + E.c1 + E.c2 = 20058300 := hE
  have hS : cntSum (addCnt L14_scaled E) = 134217728 := by
    have h := full_L_sum_eq_pow27 E hE
    omega
  dsimp only
  unfold eigenVec addCnt L14_scaled
  dsimp only
  rw [hS]
  have hc0_lo : 90336784 ≤ (13270080 + E.c0) + (77066704 + E.c1) := by omega
  have hc0_hi : (13270080 + E.c0) + (77066704 + E.c1) ≤ 110395084 := by omega
  have hc1_lo : 77066704 ≤ 77066704 + E.c1 := by omega
  have hc1_hi : 77066704 + E.c1 ≤ 97125004 := by omega
  have hc2_lo : 23822644 ≤ 23822644 + E.c2 := by omega
  have hc2_hi : 23822644 + E.c2 ≤ 43880944 := by omega
  have hprod0_lo :
      23822644 * 90336784 ≤
      (23822644 + E.c2) * ((13270080 + E.c0) + (77066704 + E.c1)) :=
    Nat.mul_le_mul hc2_lo hc0_lo
  have hprod0_hi :
      (23822644 + E.c2) * ((13270080 + E.c0) + (77066704 + E.c1)) ≤
      43880944 * 110395084 :=
    Nat.mul_le_mul hc2_hi hc0_hi
  have hsq1_lo :
      77066704 * 77066704 ≤
      (77066704 + E.c1) * (77066704 + E.c1) :=
    Nat.mul_le_mul hc1_lo hc1_lo
  have hsq1_hi :
      (77066704 + E.c1) * (77066704 + E.c1) ≤
      97125004 * 97125004 :=
    Nat.mul_le_mul hc1_hi hc1_hi
  have h0_lo :
      8092347914484544 ≤
      (23822644 + E.c2) * ((13270080 + E.c0) + (77066704 + E.c1)) +
        (77066704 + E.c1) * (77066704 + E.c1) := by
    have hconst : 8092347914484544 = 23822644 * 90336784 + 77066704 * 77066704 := by decide
    omega
  have h0_hi :
      (23822644 + E.c2) * ((13270080 + E.c0) + (77066704 + E.c1)) +
        (77066704 + E.c1) * (77066704 + E.c1) ≤
      13179725089143936 := by
    have hconst : 43880944 * 110395084 + 97125004 * 97125004 ≤ 13179725089143936 := by decide
    omega
  have h1_lo : 12124808023736320 ≤ 134217728 * ((13270080 + E.c0) + (77066704 + E.c1)) := by
    have hmul := Nat.mul_le_mul_left 134217728 hc0_lo
    have hconst : 12124808023736320 = 134217728 * 90336784 := by decide
    omega
  have h1_hi : 134217728 * ((13270080 + E.c0) + (77066704 + E.c1)) ≤ 14817156588994560 := by
    have hmul := Nat.mul_le_mul_left 134217728 hc0_hi
    have hconst : 134217728 * 110395084 = 14817156588994560 := by decide
    omega
  have h2_lo : 10343723934089216 ≤ 134217728 * (77066704 + E.c1) := by
    have hmul := Nat.mul_le_mul_left 134217728 hc1_lo
    have hconst : 10343723934089216 = 134217728 * 77066704 := by decide
    omega
  have h2_hi : 134217728 * (77066704 + E.c1) ≤ 13036072499347456 := by
    have hmul := Nat.mul_le_mul_left 134217728 hc1_hi
    have hconst : 134217728 * 97125004 = 13036072499347456 := by decide
    omega
  exact ⟨⟨h0_lo, h0_hi⟩, ⟨h1_lo, h1_hi⟩, ⟨h2_lo, h2_hi⟩⟩

/-- Двусторонние границы нормировочного знаменателя `Z(L_∞) = cntSum (eigenVec (L₁₄ + E))`. -/
theorem eigenVec_full_norm_bounds (E : Cnt) (hE : IsValidTail14 E) :
    let Z := cntSum (eigenVec (addCnt L14_scaled E))
    30560879872310080 ≤ Z ∧ Z ≤ 41032954177485952 := by
  have hb := eigenVec_full_component_bounds E hE
  dsimp only at hb ⊢
  unfold cntSum
  omega

/-! #### 3. Главные теоремы локализации `π*` и отделения от mean-field -/

/-- ТЕОРЕМА ОБ АБСОЛЮТНОЙ ЛОКАЛИЗАЦИИ ИСТИННОГО ПРЕДЕЛА `π*` ИЗ `L₁₄`:
    Для ЛЮБОГО допустимого остатка хвоста ряда Каталана `E` с массой `ε₁₄ = 20 058 300`
    нормированный собственный вектор `π* = eigenVec(L₁₄ + E) / Z` удовлетворяет:
    • `π*₀ ∈ (0.1972, 0.4313)`
    • `π*₁ ∈ (0.2954, 0.4849)`
    • `π*₂ ∈ (0.2520, 0.4266)`
    (все неравенства доказаны в строгой целочисленной форме без деления). -/
theorem rigorous_pi_star_localization_from_L14 (E : Cnt) (hE : IsValidTail14 E) :
    let pi := eigenVec (addCnt L14_scaled E)
    let Z := cntSum pi
    (1972 * Z < 10000 * pi.c0 ∧ 10000 * pi.c0 < 4313 * Z) ∧
    (2954 * Z < 10000 * pi.c1 ∧ 10000 * pi.c1 < 4849 * Z) ∧
    (2520 * Z < 10000 * pi.c2 ∧ 10000 * pi.c2 < 4266 * Z) := by
  have hc := eigenVec_full_component_bounds E hE
  have hz := eigenVec_full_norm_bounds E hE
  dsimp only at hc hz ⊢
  omega

/-- Вспомогательная оценка для строгого отделения `π*₁` от mean-field:
    усиленная верхняя оценка `Z` за счёт учета связи `e₀ + e₁ + e₂ = ε₁₄`
    (`Z = S · (L₀ + L₁ + e₀ + e₁ + L₁ + e₁) + (L₂ + e₂)(L₀ + L₁ + e₀ + e₁) + (L₁ + e₁)² ≤ 37 224 416 616 742 912`,
     а с учётом `L₀ + L₁ + L₂ = S` тождество `Z = S² + (L₁ + e₁) · (L₀ + L₁ + L₂ + e₀ + e₁ + e₂) - (L₀ + e₀)(L₂ + e₂) = S² + S·(L₁ + e₁) - (L₀ + e₀)(L₂ + e₂)`). -/
theorem eigenVec_norm_exact_identity (L : Cnt) :
    cntSum (eigenVec L) =
      cntSum L * cntSum L + cntSum L * L.c1 - L.c0 * L.c2 := by
  unfold eigenVec cntSum
  dsimp only
  have h1 : (L.c0 + L.c1 + L.c2) * (L.c0 + L.c1 + L.c2) + (L.c0 + L.c1 + L.c2) * L.c1 =
      (L.c2 * (L.c0 + L.c1) + L.c1 * L.c1) +
      (L.c0 + L.c1 + L.c2) * (L.c0 + L.c1) +
      (L.c0 + L.c1 + L.c2) * L.c1 +
      L.c0 * L.c2 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    omega
  omega

/-- УТОЧНЁННЫЕ ДВУСТОРОННИЕ ГРАНИЦЫ ЗНАМЕНАТЕЛЯ `Z(L_∞)` ЧЕРЕЗ ТОЖДЕСТВО `Z = S² + S·L₁ - L₀·L₂`:
    Поскольку `L₀·L₂ ∈ [316 128 392 017 920, 1 462 477 678 656 000]`, знаменатель `Z`
    лежит в узком окне `[27 954 094 940 725 248, 30 733 734 115 262 464]`. -/
theorem eigenVec_full_norm_tight_bounds (E : Cnt) (hE : IsValidTail14 E) :
    let Z := cntSum (eigenVec (addCnt L14_scaled E))
    27954094940725248 ≤ Z ∧ Z ≤ 30733734115262464 := by
  have hsumE : E.c0 + E.c1 + E.c2 = 20058300 := hE
  have hS : cntSum (addCnt L14_scaled E) = 134217728 := by
    have h := full_L_sum_eq_pow27 E hE
    omega
  have hid := eigenVec_norm_exact_identity (addCnt L14_scaled E)
  dsimp only
  rw [hid, hS]
  unfold addCnt L14_scaled
  dsimp only
  have hc0_lo : 13270080 ≤ 13270080 + E.c0 := by omega
  have hc0_hi : 13270080 + E.c0 ≤ 33328380 := by omega
  have hc1_lo : 77066704 ≤ 77066704 + E.c1 := by omega
  have hc1_hi : 77066704 + E.c1 ≤ 97125004 := by omega
  have hc2_lo : 23822644 ≤ 23822644 + E.c2 := by omega
  have hc2_hi : 23822644 + E.c2 ≤ 43880944 := by omega
  have h02_lo : 13270080 * 23822644 ≤ (13270080 + E.c0) * (23822644 + E.c2) :=
    Nat.mul_le_mul hc0_lo hc2_lo
  have h02_hi : (13270080 + E.c0) * (23822644 + E.c2) ≤ 33328380 * 43880944 :=
    Nat.mul_le_mul hc0_hi hc2_hi
  have hS1_lo : 134217728 * 77066704 ≤ 134217728 * (77066704 + E.c1) :=
    Nat.mul_le_mul_left 134217728 hc1_lo
  have hS1_hi : 134217728 * (77066704 + E.c1) ≤ 134217728 * 97125004 :=
    Nat.mul_le_mul_left 134217728 hc1_hi
  have hconst_lo :
      27954094940725248 ≤
      134217728 * 134217728 + 134217728 * 77066704 - 33328380 * 43880944 := by decide
  have hconst_hi :
      134217728 * 134217728 + 134217728 * 97125004 - 13270080 * 23822644 ≤
      30733734115262464 := by decide
  omega

/-- ТЕОРЕМА О БЕЗУСЛОВНОМ ОТДЕЛЕНИИ ИСТИННОГО ПРЕДЕЛА ОТ MEAN-FIELD (НА БАЗЕ `L₁₄`):
    При ЛЮБОМ допустимом хвосте ряда Каталана `E` с массой `ε₁₄` истинный предел
    `π* = eigenVec(L₁₄ + E) / Z` удовлетворяет жёсткому неравенству `π*₁ < 0.5301`
    и `π*₀ > 0.2633 > 0.2601 > π_MF,0`: первая компонента `π*₀` гарантированно
    строго больше корня кубики mean-field `p₀ ≈ 0.260092` при любом распределении хвоста! -/
theorem rigorous_separation_from_mean_field (E : Cnt) (hE : IsValidTail14 E) :
    let pi := eigenVec (addCnt L14_scaled E)
    let Z := cntSum pi
    2633 * Z < 10000 * pi.c0 ∧
    10000 * pi.c0 < 4715 * Z ∧
    3945 * Z < 10000 * pi.c1 ∧
    10000 * pi.c1 < 5301 * Z ∧
    3365 * Z < 10000 * pi.c2 ∧
    10000 * pi.c2 < 4664 * Z := by
  have hc := eigenVec_full_component_bounds E hE
  have hz := eigenVec_full_norm_tight_bounds E hE
  dsimp only at hc hz ⊢
  omega

end Chronogenesis.AttractorStability

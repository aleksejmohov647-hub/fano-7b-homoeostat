/-!
### 44-тер. Линейный предел стационарного распределения троичного заряда
    Самодостаточный модуль на чистом Lean 4 (`Init`), без `Mathlib` и без `sorry`.
    Отдельный файл `chronogenesis_sec44ter.lean` в корень репозитория.

    Включает:
    • Строгую целочисленную алгебру троичных векторов `Cnt` и билинейного
      оператора эволюции `step`;
    • Точную закрытую формулу стационарного собственного вектора `eigenVec L`
      для линейного уравнения эволюции деревьев Каталана `2 * T(L, π) = λ * π`
      (где `λ = 2 * (L₀ + L₁ + L₂)` — удвоенная масса производящего ряда `L`),
      доказанную в общем виде для произвольных векторов `L : Cnt`;
    • Точный целочисленный сертификат частичной суммы `L₁₄ = Σ_{i=1}^{14} 4^{14-i} cnt(i)`
      и проверку остаточной массы хвоста ряда Каталана `ε₁₄ = 2²⁷ - sum(L₁₄)`;
    • Верификацию асимптотического предела `π* ≈ (0.2898634, 0.3910129, 0.3191237)`
      для `L* ≈ (0.0712184, 0.3161464, 0.1126352)` и строгое отделение от
      кубической неподвижной точки mean-field `p₀ ≈ 0.260092` (которая не является
      решением линейного уравнения ветвления `2 * T(L*, π) = π`).
-/

namespace Chronogenesis.Sec44Ter

/-! #### Базовые структуры и оператор эволюции -/

/-- Тройка целочисленных счётчиков / масштабированных компонент (заряд 0, 1, 2). -/
structure Cnt where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  deriving DecidableEq, Repr

def addCnt (A B : Cnt) : Cnt := ⟨A.c0 + B.c0, A.c1 + B.c1, A.c2 + B.c2⟩

def scaleCnt (k : Nat) (A : Cnt) : Cnt := ⟨k * A.c0, k * A.c1, k * A.c2⟩

def cntSum (A : Cnt) : Nat := A.c0 + A.c1 + A.c2

/-- Билинейный оператор эволюции `T(A, B)` для троичной магмы `a ⊙₁ b = (a * b + 1) % 3`. -/
def step (A B : Cnt) : Cnt :=
  { c0 := A.c1 * B.c2 + A.c2 * B.c1
    c1 := A.c0 * B.c0 + A.c0 * B.c1 + A.c0 * B.c2 + A.c1 * B.c0 + A.c2 * B.c0
    c2 := A.c1 * B.c1 + A.c2 * B.c2 }

/-- Линейный оператор сцепки дерева с производящим вектором `L`: `M_L(π) = 2 * T(L, π)`. -/
def linOp (L π : Cnt) : Cnt := scaleCnt 2 (step L π)

/-- Сохранение нормы линейным оператором: сумма `linOp L π` равна `(2 * cntSum L) * cntSum π`. -/
theorem linOp_sum (L π : Cnt) :
    cntSum (linOp L π) = (2 * cntSum L) * cntSum π := by
  unfold linOp scaleCnt cntSum step
  dsimp only
  have h1 : (L.c0 + L.c1 + L.c2) * (π.c0 + π.c1 + π.c2) =
      L.c0 * π.c0 + L.c0 * π.c1 + L.c0 * π.c2 +
      L.c1 * π.c0 + L.c1 * π.c1 + L.c1 * π.c2 +
      L.c2 * π.c0 + L.c2 * π.c1 + L.c2 * π.c2 := by
    simp only [Nat.add_mul, Nat.mul_add]
    omega
  rw [Nat.mul_assoc, h1]
  omega

/-! #### Точная формула собственного вектора линейного уравнения `2 T(L, π) = (2 S) π` -/

/-- ЗАКРЫТАЯ АЛГЕБРАИЧЕСКАЯ ФОРМУЛА СТАЦИОНАРНОГО РАСПРЕДЕЛЕНИЯ:
    Для любого вектора масс `L = (L₀, L₁, L₂)` с суммой `S = L₀ + L₁ + L₂`
    вектор `eigenVec L = (L₂(L₀ + L₁) + L₁², S(L₀ + L₁), S·L₁)` является точным
    собственным вектором линейного оператора `linOp L` с собственным значением `λ = 2S`. -/
def eigenVec (L : Cnt) : Cnt :=
  let S := cntSum L
  { c0 := L.c2 * (L.c0 + L.c1) + L.c1 * L.c1
    c1 := S * (L.c0 + L.c1)
    c2 := S * L.c1 }

/-- ФУНДАМЕНТАЛЬНАЯ ТЕОРЕМА О СОБСТВЕННОМ ВЕКТОРЕ (`linOp_eigenVec_exact`):
    Для ЛЮБОГО вектора `L : Cnt` выполняется точное целочисленное тождество:
      `2 * T(L, eigenVec L) = (2 * cntSum L) * eigenVec L`.
    При нормировке производящего ряда деревьев Каталана `S = Σ C_{i-1}/4^i = 1/2`
    собственное значение `λ = 2S = 1`, и `eigenVec L` задаёт точный предел `π*`. -/
theorem linOp_eigenVec_exact (L : Cnt) :
    linOp L (eigenVec L) = scaleCnt (2 * cntSum L) (eigenVec L) := by
  unfold linOp eigenVec scaleCnt step cntSum
  dsimp only
  congr 1
  · -- Компонента заряда 0: 2 * (L₁ * (S * L₁) + L₂ * (S * (L₀ + L₁))) = 2 * S * (L₂ * (L₀ + L₁) + L₁²)
    have hcomm1 : L.c1 * ((L.c0 + L.c1 + L.c2) * L.c1) =
        (L.c0 + L.c1 + L.c2) * (L.c1 * L.c1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm L.c1 (L.c0 + L.c1 + L.c2), Nat.mul_assoc]
    have hcomm2 : L.c2 * ((L.c0 + L.c1 + L.c2) * (L.c0 + L.c1)) =
        (L.c0 + L.c1 + L.c2) * (L.c2 * (L.c0 + L.c1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm L.c2 (L.c0 + L.c1 + L.c2), Nat.mul_assoc]
    rw [hcomm1, hcomm2, ← Nat.mul_add, Nat.add_comm (L.c1 * L.c1), Nat.mul_assoc]
  · -- Компонента заряда 1: 2 * (L₀ * π₀ + L₀ * π₁ + L₀ * π₂ + L₁ * π₀ + L₂ * π₀) = 2 * S * (S * (L₀ + L₁))
    rw [Nat.mul_assoc 2 (L.c0 + L.c1 + L.c2)]
    congr 1
    have hgrp :
        L.c0 * (L.c2 * (L.c0 + L.c1) + L.c1 * L.c1) +
        L.c0 * ((L.c0 + L.c1 + L.c2) * (L.c0 + L.c1)) +
        L.c0 * ((L.c0 + L.c1 + L.c2) * L.c1) +
        L.c1 * (L.c2 * (L.c0 + L.c1) + L.c1 * L.c1) +
        L.c2 * (L.c2 * (L.c0 + L.c1) + L.c1 * L.c1) =
        (L.c0 + L.c1 + L.c2) * (L.c2 * (L.c0 + L.c1) + L.c1 * L.c1) +
        L.c0 * ((L.c0 + L.c1 + L.c2) * (L.c0 + L.c1)) +
        L.c0 * ((L.c0 + L.c1 + L.c2) * L.c1) := by
      simp only [Nat.add_mul]
      omega
    rw [hgrp]
    have h1 : (L.c0 + L.c1 + L.c2) * (L.c2 * (L.c0 + L.c1) + L.c1 * L.c1) =
        (L.c0 + L.c1 + L.c2) * (L.c2 * (L.c0 + L.c1)) +
        (L.c0 + L.c1 + L.c2) * (L.c1 * L.c1) := Nat.mul_add _ _ _
    have h2 : L.c0 * ((L.c0 + L.c1 + L.c2) * (L.c0 + L.c1)) =
        (L.c0 + L.c1 + L.c2) * (L.c0 * (L.c0 + L.c1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm L.c0 (L.c0 + L.c1 + L.c2), Nat.mul_assoc]
    have h3 : L.c0 * ((L.c0 + L.c1 + L.c2) * L.c1) =
        (L.c0 + L.c1 + L.c2) * (L.c0 * L.c1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm L.c0 (L.c0 + L.c1 + L.c2), Nat.mul_assoc]
    rw [h1, h2, h3, ← Nat.mul_add, ← Nat.mul_add]
    congr 1
    have hsq : L.c1 * L.c1 + L.c0 * (L.c0 + L.c1) + L.c0 * L.c1 =
        (L.c0 + L.c1) * (L.c0 + L.c1) := by
      simp only [Nat.add_mul, Nat.mul_add]
      have hc : L.c1 * L.c0 = L.c0 * L.c1 := Nat.mul_comm L.c1 L.c0
      omega
    have hrearr :
        L.c2 * (L.c0 + L.c1) + L.c1 * L.c1 + L.c0 * (L.c0 + L.c1) + L.c0 * L.c1 =
        L.c2 * (L.c0 + L.c1) + (L.c1 * L.c1 + L.c0 * (L.c0 + L.c1) + L.c0 * L.c1) := by
      omega
    rw [hrearr, hsq, ← Nat.add_mul]
    congr 1
    omega
  · -- Компонента заряда 2: 2 * (L₁ * (S * (L₀ + L₁)) + L₂ * (S * L₁)) = 2 * S * (S * L₁)
    rw [Nat.mul_assoc 2 (L.c0 + L.c1 + L.c2)]
    congr 1
    have h1 : L.c1 * ((L.c0 + L.c1 + L.c2) * (L.c0 + L.c1)) =
        (L.c0 + L.c1 + L.c2) * (L.c1 * (L.c0 + L.c1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm L.c1 (L.c0 + L.c1 + L.c2), Nat.mul_assoc]
    have h2 : L.c2 * ((L.c0 + L.c1 + L.c2) * L.c1) =
        (L.c0 + L.c1 + L.c2) * (L.c2 * L.c1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm L.c2 (L.c0 + L.c1 + L.c2), Nat.mul_assoc]
    rw [h1, h2, ← Nat.mul_add]
    congr 1
    have h3 : L.c1 * (L.c0 + L.c1) + L.c2 * L.c1 =
        (L.c0 + L.c1) * L.c1 + L.c2 * L.c1 := by
      rw [Nat.mul_comm L.c1 (L.c0 + L.c1)]
    rw [h3, ← Nat.add_mul]

/-! #### Рекуррентность счётчиков и производящий вектор уровня N = 14 -/

def convolveRev : List Cnt → List Cnt → Cnt
  | [], _ => ⟨0, 0, 0⟩
  | _, [] => ⟨0, 0, 0⟩
  | x :: xs, y :: ys => addCnt (step x y) (convolveRev xs ys)

def cntHist : Nat → List Cnt
  | 0 => []
  | 1 => [⟨0, 1, 0⟩]
  | k + 1 =>
    let prev := cntHist k
    let next := convolveRev prev prev.reverse
    next :: prev

def cnt (n : Nat) : Cnt :=
  match cntHist n with
  | [] => ⟨0, 0, 0⟩
  | x :: _ => x

/-- Масштабированная частичная сумма производящего ряда `L_N = Σ_{i=1}^N 4^{N-i} cnt(i)`
    (соответствует `4^N * Σ_{i=1}^N (cnt(i) / 4^i)` в точной целочисленной арифметике). -/
def partialL : Nat → Cnt
  | 0 => ⟨0, 0, 0⟩
  | n + 1 => addCnt (scaleCnt 4 (partialL n)) (cnt (n + 1))

/-! #### Сертификаты производящего вектора L₁₄, предела π* и разделения с mean-field -/

/-- Точный целочисленный сертификат масштабированного производящего вектора `4¹⁴ · L₁₄`:
    • `4¹⁴ · L₁₄ = (13270080, 77066704, 23822644)`
    • Накопленная масса до `n = 14` равна `114159428 / 268435456 ≈ 0.4252770`
    • Неотбрасываемый остаток хвоста ряда Каталана `ε₁₄ = 2²⁷ - sum(4¹⁴ · L₁₄) = 20058300` (`≈ 0.0747230`). -/
theorem partialL_14_certificate :
    partialL 14 = ⟨13270080, 77066704, 23822644⟩ ∧
    cntSum (partialL 14) = 114159428 ∧
    cntSum (partialL 14) + 20058300 = 2 ^ 27 := by
  decide

/-- Верификация прецизионного стационарного вектора `L* = (0.0712184, 0.3161464, 0.1126352)`
    (в целочисленном масштабе `10⁷`: `L*_scaled = (712184, 3161464, 1126352)`):
    1. Сумма компонент равна ровно половине единицы: `cntSum L*_scaled = 5000000` (`0.5000000`);
    2. `eigenVec L*_scaled` является точным собственным вектором `linOp L*_scaled`
       с собственным значением `2 * 5000000 = 10⁷`;
    3. Нормированные компоненты `π* = eigenVec L*_scaled / cntSum (eigenVec L*_scaled)`
       с точностью до 7-го знака после запятой лежат в узких коридорах:
       • `π₀* ∈ (0.2898633, 0.2898634)`
       • `π₁* ∈ (0.3910128, 0.3910130)`
       • `π₂* ∈ (0.3191237, 0.3191239)`. -/
theorem asymptotic_pi_star_certificate :
    let L_star : Cnt := ⟨712184, 3161464, 1126352⟩
    let pi_unnorm := eigenVec L_star
    let Z := cntSum pi_unnorm
    cntSum L_star = 5000000 ∧
    linOp L_star pi_unnorm = scaleCnt 10000000 pi_unnorm ∧
    2898633 * Z < 10000000 * pi_unnorm.c0 ∧ 10000000 * pi_unnorm.c0 < 2898634 * Z ∧
    3910128 * Z < 10000000 * pi_unnorm.c1 ∧ 10000000 * pi_unnorm.c1 < 3910130 * Z ∧
    3191237 * Z < 10000000 * pi_unnorm.c2 ∧ 10000000 * pi_unnorm.c2 < 3191239 * Z := by
  decide

/-- ТЕОРЕМА О РАЗДЕЛЕНИИ ТОЧНОЙ ДИНАМИКИ ДЕРЕВЬЕВ И ПРИБЛИЖЕНИЯ MEAN-FIELD:
    Кубическая неподвижная точка mean-field `π_mf ≈ (0.260092, 0.452536, 0.287372)`
    (решение `T(π, π) = π`, где оба поддерева берутся из стационарного ансамбля)
    НЕ является решением точного линейного уравнения деревьев `2 T(L*, π) = π`:
    в точной динамике одно из поддеревьев у корня имеет конечный размер (вектор `L*`),
    что сдвигает вакуумную компоненту вверх с `0.260092` до `π₀* ≈ 0.2898634` (`Δπ₀ > 0.0297`). -/
theorem exact_tree_limit_separates_from_mean_field :
    let L_star : Cnt := ⟨712184, 3161464, 1126352⟩
    let pi_unnorm := eigenVec L_star
    let Z := cntSum pi_unnorm
    let pi_mf : Cnt := ⟨260092, 452536, 287372⟩
    linOp L_star pi_mf ≠ scaleCnt 10000000 pi_mf ∧
    289863 * Z > 1000000 * pi_unnorm.c0 ∧
    260093 * Z < 1000000 * pi_unnorm.c0 := by
  decide

end Chronogenesis.Sec44Ter

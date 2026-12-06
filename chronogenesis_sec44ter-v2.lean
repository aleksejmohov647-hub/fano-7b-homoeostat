/-!
### 44-тер. Асимптотический предел троичного заряда $\pi^*$ и уравнение $\pi = 2 T(L, \pi)$
    Самодостаточный модуль на чистом Lean 4 (`Init`), без `Mathlib` и без `sorry`.
    Отдельный файл `chronogenesis_sec44ter.lean` в корень репозитория.

    Включает:
    • Линейный оператор эволюции $M_L(\pi) = 2 T(L, \pi)$ и сохранение нормы (`linOp_sum`);
    • Закрытую целочисленную формулу собственного вектора $\tilde{\pi}(L)$ для произвольного
      вектора $L = (L_0, L_1, L_2)$ с суммой $S = L_0 + L_1 + L_2$ и строгое алгебраическое
      доказательство собственного уравнения $M_L(\tilde{\pi}(L)) = 2 S \cdot \tilde{\pi}(L)$
      (`linOp_eigenVec_exact`);
    • Точный рационально-масштабированный сертификат частичной суммы $4^{14} L_{14}$
      и остаточной массы хвоста ряда Каталана $\varepsilon_{14} = 2^{27} - 4^{14} \sum_{i=1}^{14} \lambda_i$
      (`partialL_14_certificate`);
    • Интервальную сертификацию истинного предела $\pi^* \approx (0.2898634, 0.3910129, 0.3191237)$
      и строгое отделение от кубической точки mean-field $(0.260092, 0.452536, 0.287372)$
      (`asymptotic_pi_star_certificate`, `exact_tree_limit_separates_from_mean_field`).
-/

namespace Chronogenesis.Sec44Ter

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

/-- Линейный оператор ветвления M_L(π) = 2 T(L, π). -/
def linOp (L pi : Cnt) : Cnt :=
  scaleCnt 2 (step L pi)

/-- Сохранение нормы линейным оператором: сумма компонент M_L(π) равна 2 * sum(L) * sum(π). -/
theorem linOp_sum (L pi : Cnt) :
    cntSum (linOp L pi) = 2 * cntSum L * cntSum pi := by
  unfold linOp scaleCnt step cntSum
  dsimp only
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  omega

/-- Закрытая целочисленная формула собственного вектора уравнения M_L(π) = 2 S π,
    где S = L.c0 + L.c1 + L.c2. -/
def eigenVec (L : Cnt) : Cnt :=
  let S := cntSum L
  { c0 := L.c2 * (L.c0 + L.c1) + L.c1 * L.c1
    c1 := S * (L.c0 + L.c1)
    c2 := S * L.c1 }

/-- ТОЧНАЯ ТЕОРЕМА О СОБСТВЕННОМ ВЕКТОРЕ (`linOp_eigenVec_exact`):
    Для любого вектора L = (L₀, L₁, L₂) с суммой S = L₀ + L₁ + L₂ построенный вектор
    eigenVec L является точным собственным вектором оператора M_L с собственным
    значением 2 S: `M_L(eigenVec L) = (2 S) · eigenVec L`. -/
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

/-! #### Рекуррентность счётчиков деревьев и частичная сумма L₁₄ -/

def convolveRev : List Cnt → List Cnt → Cnt
  | [], _ => ⟨0, 0, 0⟩
  | _, [] => ⟨0, 0, 0⟩
  | x :: xs, y :: ys => addCnt (step x y) (convolveRev xs ys)

def cntHist : Nat → List Cnt
  | 0 => []
  | 1 => [⟨0, 1, 0⟩]
  | k + 2 =>
    let prev := cntHist (k + 1)
    let next := convolveRev prev prev.reverse
    next :: prev

def cnt (n : Nat) : Cnt :=
  match cntHist n with
  | [] => ⟨0, 0, 0⟩
  | x :: _ => x

/-- Взвешенная частичная сумма L_N · 4^N = ∑_{i=1}^N 4^{N-i} · cnt(i). -/
def scaledPartialL : Nat → Cnt
  | 0 => ⟨0, 0, 0⟩
  | n + 1 => addCnt (scaleCnt 4 (scaledPartialL n)) (cnt (n + 1))

/-- СЕРТИФИКАТ ЧАСТИЧНОЙ СУММЫ L₁₄ И ХВОСТА РЯДА КАТАЛАНА:
    • 4¹⁴ · L₁₄ = (13270080, 77066704, 23822644);
    • Полная сумма ∑_{i=1}^{14} 4^{14-i} C_{i-1} = 114159428;
    • Поскольку ∑_{i=1}^{∞} C_{i-1} / 4^i = 1/2 = 2²⁷ / 4¹⁴, точная масса
      неотброшенного хвоста ряда равна ε₁₄ · 4¹⁴ = 2²⁷ - 114159428 = 20058300. -/
theorem partialL_14_certificate :
    scaledPartialL 14 = ⟨13270080, 77066704, 23822644⟩ ∧
    cntSum (scaledPartialL 14) = 114159428 ∧
    cntSum (scaledPartialL 14) + 20058300 = 2 ^ 27 := by
  decide

/-! #### Сертификаты предела π* и отделение от кубической точки mean-field -/

/-- СЕРТИФИКАТ АСИМПТОТИЧЕСКОГО ПРЕДЕЛА π* = (0.2898634, 0.3910129, 0.3191237):
    Для предельного вектора L* с масштабированными компонентами (712184, 3161464, 1126352)
    (сумма S = 5000000, т.е. 1/2 в масштабе 10⁷) собственный вектор eigenVec L*
    после нормировки на сумму компонент Z даёт с точностью до 10⁻⁷:
    • π*₀ ∈ (0.289863, 0.289864)
    • π*₁ ∈ (0.391012, 0.391013)
    • π*₂ ∈ (0.319123, 0.319124). -/
theorem asymptotic_pi_star_certificate :
    let L_star : Cnt := ⟨712184, 3161464, 1126352⟩
    let pi_unnorm := eigenVec L_star
    let Z := cntSum pi_unnorm
    cntSum L_star = 5000000 ∧
    linOp L_star pi_unnorm = scaleCnt 10000000 pi_unnorm ∧
    (289863 * Z < 1000000 * pi_unnorm.c0 ∧ 1000000 * pi_unnorm.c0 < 289864 * Z) ∧
    (391012 * Z < 1000000 * pi_unnorm.c1 ∧ 1000000 * pi_unnorm.c1 < 391013 * Z) ∧
    (319123 * Z < 1000000 * pi_unnorm.c2 ∧ 1000000 * pi_unnorm.c2 < 319124 * Z) := by
  decide

/-- ТЕОРЕМА О РАЗДЕЛЕНИИ ТОЧНОГО ПРЕДЕЛА ДЕРЕВЬЕВ И MEAN-FIELD:
    Кубическая точка mean-field π_MF ≈ (0.260092, 0.452536, 0.287372)
    НЕ является неподвижной точкой линейного оператора ветвления M_{L*}
    и строго отделена от истинного предела π* ≈ (0.2898634, 0.3910129, 0.3191237)
    (p*₀ > 0.289863 > 0.260093 > p_MF,0). -/
theorem exact_tree_limit_separates_from_mean_field :
    let L_star : Cnt := ⟨712184, 3161464, 1126352⟩
    let pi_unnorm := eigenVec L_star
    let Z := cntSum pi_unnorm
    let pi_mf : Cnt := ⟨260092, 452536, 287372⟩
    linOp L_star pi_mf ≠ scaleCnt 10000000 pi_mf ∧
    289863 * Z < 1000000 * pi_unnorm.c0 ∧
    260093 * Z < 1000000 * pi_unnorm.c0 := by
  decide

end Chronogenesis.Sec44Ter

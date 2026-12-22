/-!
# RankJump: Симметрийный пробой и выход за пределы `so(W_n)`
Автономный верифицированный модуль на чистом ядре Lean 4 (`Init`).
-/

namespace CliffordOdd.RankJump

/-- Индекс в гиперкубе `𝔽₂ⁿ` (`0 .. 2^n - 1`). -/
abbrev CubeIdx (n : Nat) := Fin (2 ^ n)

/-- Размерность подпространства различения `W_n = ⟨e_0, e_ω⟩⊥`. -/
def workDim (n : Nat) : Nat := 2 ^ n - 2

/-- Индекс базисного вектора в `W_n` (`0 .. 2^n - 3`). -/
abbrev WorkIdx (n : Nat) := Fin (workDim n)

/-- Побитовый XOR индексов гиперкуба. -/
def xorIdx {n : Nat} (x y : CubeIdx n) : CubeIdx n :=
  ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow x.isLt y.isLt⟩

/-- Маска внутреннего объёма `W_n`: исключает скаляр `0` и псевдоскаляр `ω = 2^n - 1`. -/
def inWorkMask {n : Nat} (x : CubeIdx n) : Bool :=
  decide (0 < x.val ∧ x.val + 1 < 2 ^ n)

/-- Вложение рабочего индекса `j : WorkIdx n` в гиперкуб (`j ↦ j + 1`). -/
def embedWork {n : Nat} (j : WorkIdx n) : CubeIdx n :=
  ⟨j.val + 1, by have hj : j.val < 2 ^ n - 2 := j.isLt; omega⟩

theorem inWorkMask_embedWork {n : Nat} (j : WorkIdx n) :
    inWorkMask (embedWork j) = true := by
  dsimp [inWorkMask, embedWork]
  have hj : j.val < 2 ^ n - 2 := j.isLt
  simp only [decide_eq_true_eq]; omega

/-- Генератор `e_a` (`2^a`) в гиперкубе `𝔽₂ⁿ`. -/
def genIdx {n : Nat} (a : Fin n) : CubeIdx n :=
  ⟨2 ^ a.val, Nat.pow_lt_pow_right (by decide) a.isLt⟩

/-- Знаковая 2-коцепь `𝔽₂ⁿ × 𝔽₂ⁿ → {±1}`. -/
def SignCochain (n : Nat) := CubeIdx n → CubeIdx n → Int

/-- Строгая знаковость и нормировка 2-коцепи (`F(x, y) ∈ {±1}`, `F(0, x) = F(x, 0) = 1`). -/
def IsValidCochain {n : Nat} (F : SignCochain n) : Prop :=
  (∀ x y : CubeIdx n, F x y = 1 ∨ F x y = -1) ∧
  (∀ x : CubeIdx n, F ⟨0, Nat.two_pow_pos n⟩ x = 1 ∧ F x ⟨0, Nat.two_pow_pos n⟩ = 1)

/-- Нормированная 1-коцепь (знаковая калибровка `s : 𝔽₂ⁿ → {±1}`, `s(0) = 1`). -/
def SignGauge (n : Nat) := CubeIdx n → Int

def IsValidGauge {n : Nat} (s : SignGauge n) : Prop :=
  (∀ x : CubeIdx n, s x = 1 ∨ s x = -1) ∧ s ⟨0, Nat.two_pow_pos n⟩ = 1

/-- Калибровочное преобразование `F^s(x, y) = s(x) s(y) s(x ⊕ y) F(x, y)`. -/
def applyGauge {n : Nat} (s : SignGauge n) (F : SignCochain n) : SignCochain n :=
  fun x y => s x * s y * s (xorIdx x y) * F x y

/-- Целочисленная матрица размера `workDim n × workDim n`. -/
def WorkMat (n : Nat) := WorkIdx n → WorkIdx n → Int

/-- Сжатый оператор левого умножения `L_a^{(F)} = P_W L_a P_W`. -/
def compressedL {n : Nat} (F : SignCochain n) (a : Fin n) : WorkMat n :=
  fun i j => if xorIdx (genIdx a) (embedWork j) = embedWork i then F (genIdx a) (embedWork j) else 0

/-- Сжатый оператор правого умножения `R_b^{(F)} = P_W R_b P_W`. -/
def compressedR {n : Nat} (F : SignCochain n) (b : Fin n) : WorkMat n :=
  fun i j => if xorIdx (embedWork j) (genIdx b) = embedWork i then F (embedWork j) (genIdx b) else 0

end CliffordOdd.RankJump

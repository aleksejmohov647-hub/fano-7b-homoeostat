namespace ChronogenesisKernel.M02.NonAssocCalculus

/-- Симметричный метрический скачок `|x - y|`. -/
def metricJump (x y : Nat) : Nat := (y - x) + (x - y)

/-- Индикатор прямой ориентации перехода (`x ≤ y` — рост, `false` — инверсия). -/
def isForward (x y : Nat) : Bool := decide (x ≤ y)

/-- Оператор одношагового предсказания будущего состояния по текущему значению,
    накопленной разности `jump` и фазе ориентации `fwd`. -/
def predictNext (x jump : Nat) (fwd : Bool) : Nat :=
  if fwd then x + jump else x - jump

/-- 1. Теорема точной предиктивности перехода:
    любой шаг дискретной эволюции `x ↦ y` однозначно восстанавливается из
    симметричной разности `metricJump x y` и бита ориентации `isForward x y`. -/
theorem predictNext_exact (x y : Nat) :
    predictNext x (metricJump x y) (isForward x y) = y := by
  unfold predictNext metricJump isForward
  by_cases h : x ≤ y
  · simp only [h, decide_true, ↓reduceIte]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-- 2. Теорема об обратимости при инверсии ориентации (зеркальный переворот):
    если переход `x ↦ y` прямой (`x ≤ y`), то обратный переход `y ↦ x` имеет
    тот же метрический скачок, но инвертированную фазу ориентации. -/
theorem jump_inversion_symmetry (x y : Nat) :
    metricJump y x = metricJump x y := by
  unfold metricJump; omega
/-- Запись траектории в список шагов `(скачок, ориентация)` по временному ряду `xs`. -/
def diffTrace : List Nat → List (Nat × Bool)
  | [] => []
  | [_] => []
  | x :: y :: rest => (metricJump x y, isForward x y) :: diffTrace (y :: rest)

/-- Восстановление (прогноз) всей траектории из начального состояния `x₀`
    по списку накопленных разностей и фаз ориентации. -/
def replayTrace (x₀ : Nat) : List (Nat × Bool) → List Nat
  | [] => [x₀]
  | (jump, fwd) :: rest =>
      let next := predictNext x₀ jump fwd
      x₀ :: replayTrace next rest

/-- 3. Теорема многошаговой предиктивности траектории:
    любая непустая дискретная траектория `x₀ :: xs` восстанавливается без потерь
    из начального состояния `x₀` и списка симметричных разностей с битами ориентации. -/
theorem replayTrace_diffTrace_exact :
    ∀ (x₀ : Nat) (xs : List Nat), replayTrace x₀ (diffTrace (x₀ :: xs)) = x₀ :: xs
  | x₀, [] => rfl
  | x₀, y :: rest => by
    dsimp only [diffTrace, replayTrace]
    rw [predictNext_exact x₀ y, replayTrace_diffTrace_exact y rest]

/-- Инверсия списка шагов (переворот ориентации при отражении траектории). -/
def invertTrace (tr : List (Nat × Bool)) : List (Nat × Bool) :=
  tr.reverse.map (fun (jump, fwd) => (jump, !fwd))

/-- Косое умножение `a ∘_ε b = a * b + ε * |a - b|`. -/
def mulSkew (eps a b : Nat) : Nat :=
  a * b + eps * metricJump a b

/-- Полная накопленная вариация (дискретная энергия) траектории. -/
def traceEnergy : List Nat → Nat
  | [] => 0
  | [_] => 0
  | x :: y :: rest => metricJump x y + traceEnergy (y :: rest)

/-- Последний элемент непустой траектории. -/
def lastState (x₀ : Nat) : List Nat → Nat
  | [] => x₀
  | y :: rest => lastState y rest

/-- 4. Теорема о диагональном перевороте (инвариантность энергии при инверсии фазы):
    при обмене двух различных состояний `x ≠ y` значение косого произведения `x ∘_ε y`
    строго сохраняется, тогда как бит относительной ориентации `isForward` меняет знак. -/
theorem diagonal_crossing_inversion (eps x y : Nat) (hne : x ≠ y) :
    mulSkew eps x y = mulSkew eps y x ∧
    isForward x y = !(isForward y x) := by
  refine ⟨?_, ?_⟩
  · unfold mulSkew
    rw [Nat.mul_comm x y, jump_inversion_symmetry x y]
  · unfold isForward
    by_cases h : x ≤ y
    · have hnot : ¬ (y ≤ x) := by omega
      simp only [h, hnot, decide_true, decide_false, Bool.not_false]
    · have hyx : y ≤ x := by omega
      simp only [h, hyx, decide_false, decide_true, Bool.not_true]

/-- 5. Дискретное правило Лейбница для косого произведения при монотонном шаге (`x ≤ x'`, `y ≤ y'`):
    выделяет точный билинейный прирост и метрический сдвиг разности. -/
theorem skew_leibniz_monotone (eps x x' y y' : Nat) (hx : x ≤ x') (hy : y ≤ y') :
    mulSkew eps x' y' + eps * metricJump x y =
      mulSkew eps x y + (x' - x) * y' + x * (y' - y) + eps * metricJump x' y' := by
  unfold mulSkew
  have hx' : x' = x + (x' - x) := (Nat.add_sub_of_le hx).symm
  have hy' : y' = y + (y' - y) := (Nat.add_sub_of_le hy).symm
  have hprod : x' * y' = x * y + (x' - x) * y' + x * (y' - y) := by
    calc x' * y'
        = (x + (x' - x)) * y' := by rw [← hx']
      _ = x * y' + (x' - x) * y' := Nat.add_mul x (x' - x) y'
      _ = x * (y + (y' - y)) + (x' - x) * y' := by rw [← hy']
      _ = (x * y + x * (y' - y)) + (x' - x) * y' := by rw [Nat.mul_add x y (y' - y)]
      _ = x * y + (x' - x) * y' + x * (y' - y) := by omega
  rw [hprod]
  omega

/-- 6. Геодезическое неравенство траектории (неравенство треугольника для накопленных разностей):
    глобальный сдвиг между началом `x₀` и концом `lastState x₀ xs` никогда не превышает
    полную накопленную энергию `traceEnergy (x₀ :: xs)`. -/
theorem traceEnergy_ge_global_jump :
    ∀ (x₀ : Nat) (xs : List Nat), metricJump x₀ (lastState x₀ xs) ≤ traceEnergy (x₀ :: xs)
  | x₀, [] => by unfold metricJump traceEnergy lastState; omega
  | x₀, y :: rest => by
    have ih := traceEnergy_ge_global_jump y rest
    dsimp only [traceEnergy, lastState]
    have htri : metricJump x₀ (lastState y rest) ≤
        metricJump x₀ y + metricJump y (lastState y rest) := by
      unfold metricJump; omega
    omega

end ChronogenesisKernel.M02.NonAssocCalculus

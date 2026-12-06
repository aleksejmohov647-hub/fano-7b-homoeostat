/-!
### 43. Квантовый сброс в вакууме, универсальная цепочка рождения единицы
    и отсутствие неподвижных точек на базе q = 13
    Полностью самодостаточный файл на чистом Lean 4 (`Init`), без `Mathlib` и `sorry`.
-/

namespace ChronogenesisShifts

/-! #### Базовые определения для автономной верификации -/

/-- Третий круговой многочлен `Φ₃(q) = q² + q + 1`. -/
def projMod (q : Nat) : Nat := q * q + q + 1

/-- Операция аффинной магмы наблюдателя `a ⊙_q b = a * b + q`. -/
def obsMul (q a b : Nat) : Nat := a * b + q

/-- Бинарное дерево Каталана на одном образующем. -/
inductive CatTree : Type
  | leaf : CatTree
  | node : CatTree → CatTree → CatTree
  deriving DecidableEq, Repr

/-- Натуральнозначное вычисление дерева Каталана. -/
def CatTree.eval (q : Nat) : CatTree → Nat
  | .leaf => q
  | .node l r => obsMul q (l.eval q) (r.eval q)

/-- Проективный след дерева в кольце `ℤ / Φ₃(q)ℤ`. -/
def CatTree.projTrace (q : Nat) (t : CatTree) : Nat :=
  t.eval q % projMod q

/-! #### 43.1. Закон аннигиляции истории в вакууме (Квантовый сброс) -/

/-- ТЕОРЕМА ОБ АННИГИЛЯЦИИ ИСТОРИИ В ВАКУУМЕ (`vacuum_absorbs_history`):
    Для ЛЮБОЙ базы `q ≥ 1` и ЛЮБОГО состояния `x : Nat` встреча с вакуумом (`0`)
    слева или справа в узле магмы `obsMul q` мгновенно стирает накопленную историю `x`
    и возвращает систему в базовый квант `q % projMod q`:
    • `(0 ⊙_q x) % N(q) = q % N(q)`
    • `(x ⊙_q 0) % N(q) = q % N(q)`. -/
theorem vacuum_absorbs_history (q x : Nat) :
    (obsMul q 0 x) % projMod q = q % projMod q ∧
    (obsMul q x 0) % projMod q = q % projMod q := by
  simp only [obsMul, Nat.zero_mul, Nat.mul_zero, Nat.zero_add]
  exact ⟨rfl, rfl⟩

/-- Следствие на уровне деревьев Каталана: если одно из поддеревьев `l` или `r`
    имеет нулевой проективный след (`projTrace q = 0`), то композиция `.node l r`
    независимо от сложности второго поддерева возвращается в состояние `q % projMod q`. -/
theorem tree_vacuum_reset (q : Nat) (l r : CatTree)
    (hvac : l.projTrace q = 0 ∨ r.projTrace q = 0) :
    (CatTree.node l r).projTrace q = q % projMod q := by
  unfold CatTree.projTrace CatTree.eval obsMul
  rw [Nat.add_mod, Nat.mul_mod]
  unfold CatTree.projTrace at hvac
  rcases hvac with hl | hr
  · rw [hl, Nat.zero_mul, Nat.zero_mod, Nat.zero_add, Nat.mod_mod]
  · rw [hr, Nat.mul_zero, Nat.zero_mod, Nat.zero_add, Nat.mod_mod]

/-! #### 43.2. Универсальная алгебраическая цепочка рождения единицы за 5 шагов (n = 6) -/

/-- ПЯТИШАГОВАЯ АЛГЕБРАИЧЕСКАЯ ЦЕПОЧКА РОЖДЕНИЯ ЕДИНИЦЫ (`universal_five_step_birth_of_one`):
    Для ЛЮБОЙ базы `q ≥ 2` мультипликативная единица `1` рождается из базового кванта `q`
    за 5 композиционных шагов (`n = 6` листьев) через последовательность:
    1. `step1 = (q ⊙_q q) % N = N - 1` (антипод `-1`)
    2. `step2 = ((N - 1) ⊙_q (N - 1)) % N = q + 1` (генератор Миди)
    3. `step3 = ((q + 1) ⊙_q q) % N = q - 1` (предшественник генератора)
    4. `step4 = ((N - 1) ⊙_q (q - 1)) % N = 1` (абсолютная мультипликативная единица). -/
theorem universal_five_step_birth_of_one (q : Nat) (hq : 2 ≤ q) :
    let N := projMod q
    let step1 := obsMul q q q % N
    let step2 := obsMul q step1 step1 % N
    let step3 := obsMul q step2 q % N
    let step4 := obsMul q step1 step3 % N
    step1 = N - 1 ∧
    step2 = q + 1 ∧
    step3 = q - 1 ∧
    step4 = 1 := by
  dsimp only
  let N := projMod q
  have hN : N = q * q + q + 1 := rfl
  have hqq : 4 ≤ q * q := Nat.mul_le_mul hq hq
  have hN_ge : 7 ≤ N := by omega
  have hq_lt : q + 1 < N := by omega
  have hstep1 : obsMul q q q % N = N - 1 := by
    simp only [obsMul]
    have heq : q * q + q = N - 1 := by omega
    rw [heq]
    exact Nat.mod_eq_of_lt (by omega)
  have hstep2 : obsMul q (N - 1) (N - 1) % N = q + 1 := by
    simp only [obsMul]
    have hid : (N - 1) * (N - 1) + q = (N - 2) * N + (q + 1) := by
      have hmul : (N - 1) * (N - 1) + 1 = (N - 2) * N + 2 := by
        cases N with
        | zero => omega
        | succ m =>
          cases m with
          | zero => omega
          | succ k =>
            simp only [Nat.add_sub_cancel]
            rw [Nat.succ_mul, Nat.mul_succ, Nat.mul_succ]
            omega
      omega
    rw [hid, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hq_lt
  have hstep3 : obsMul q (q + 1) q % N = q - 1 := by
    simp only [obsMul]
    have hid : (q + 1) * q + q = 1 * N + (q - 1) := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [hid, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have hstep4 : obsMul q (N - 1) (q - 1) % N = 1 := by
    simp only [obsMul]
    have hid : (N - 1) * (q - 1) + q = (q - 1) * N + 1 := by
      have hq1 : 1 ≤ q := by omega
      cases N with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel]
        rw [Nat.mul_succ]
        have hsub : (q - 1) + 1 = q := Nat.sub_add_cancel hq1
        omega
    rw [hid, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨hstep1, ?_, ?_, ?_⟩
  · rw [hstep1]; exact hstep2
  · rw [hstep1, hstep2]; exact hstep3
  · rw [hstep1, hstep2, hstep3]; exact hstep4

/-! #### 43.3. Спектр неподвижных точек наблюдателя (a ⊙_q a ≡ a mod N(q)) -/

/-- Список всех самореферентных идиомпотентов в кольце `ℤ / N(q)ℤ`,
    удовлетворяющих уравнению `obsMul q a a % N(q) = a`. -/
def selfFixedPoints (q : Nat) : List Nat :=
  (List.range (projMod q)).filter (fun a => obsMul q a a % projMod q == a)

/-- ТЕОРЕМА ОБ ОТСУТСТВИИ НЕПОДВИЖНЫХ ТОЧЕК НА БАЗЕ q = 13:
    • В пределе `𝔽₁` (`q = 1, N = 3`) неподвижная точка `a = 2`;
    • В плоскости Фано (`q = 2, N = 7`) единственный идиомпотент `a = 4`;
    • В простом кольце (`q = 12, N = 157`) два идиомпотента `a ∈ {31, 127}`;
    • В резонансном кольце (`q = 13, N = 183`) неподвижных точек НЕТ (`[]`) —
      ни одно состояние не способно оставаться неизменным при самоудвоении! -/
theorem selfFixedPoints_spectrum :
    selfFixedPoints 1 = [2] ∧
    selfFixedPoints 2 = [4] ∧
    selfFixedPoints 7 = [23, 35] ∧
    selfFixedPoints 12 = [31, 127] ∧
    selfFixedPoints 13 = [] := by
  decide

end ChronogenesisShifts

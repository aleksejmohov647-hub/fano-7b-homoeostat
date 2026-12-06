namespace Chronogenesis.Sec43

/-- Фундаментальный круговой модуль `N(q) = q² + q + 1`. -/
def projMod (q : Nat) : Nat :=
  q * q + q + 1

/-- Операция наблюдателя `a ⊙_q b = a * b + q`. -/
def obsMul (q a b : Nat) : Nat :=
  a * b + q

/-- Бинарное дерево Каталана. -/
inductive CatTree where
  | leaf : Nat → CatTree
  | node : CatTree → CatTree → CatTree
  deriving Repr, DecidableEq

/-- Вычисление значения дерева в магме `obsMul q`. -/
def CatTree.eval (q : Nat) : CatTree → Nat
  | .leaf x => x
  | .node l r => obsMul q (l.eval q) (r.eval q)

/-- Проективный след дерева по модулю `projMod q`. -/
def CatTree.projTrace (q : Nat) (t : CatTree) : Nat :=
  t.eval q % projMod q

/-!
### 43. Квантовый сброс в вакууме, универсальная цепочка рождения единицы
    и отсутствие неподвижных точек на базе q = 13
    Полностью самодостаточный блок на чистом Lean 4 (`Init`), без `Mathlib` и `sorry`.
-/

/-! #### 43.1. Закон аннигиляции истории в вакууме (Квантовый сброс) -/

/-- ТЕОРЕМА ОБ АННИГИЛЯЦИИ ИСТОРИИ В ВАКУУМЕ (`vacuum_absorbs_history`):
    Для ЛЮБОЙ базы `q ≥ 1` и ЛЮБОГО состояния `x : Nat` встреча с вакуумом (`0`)
    слева или справа в узле магмы `obsMul q` мгновенно стирает накопленную историю `x`
    и возвращает систему в базовый квант `q % projMod q`. -/
theorem vacuum_absorbs_history (q x : Nat) :
    (obsMul q 0 x) % projMod q = q % projMod q ∧
    (obsMul q x 0) % projMod q = q % projMod q := by
  simp only [obsMul, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, and_self]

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
    за 5 композиционных шагов (`n = 6` листьев). -/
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
  have hq_sq : 4 ≤ q * q := Nat.mul_le_mul hq hq
  have hN_def : projMod q = q * q + q + 1 := rfl
  have hN_ge : 7 ≤ projMod q := by omega
  have hq_lt : q + 1 < projMod q := by omega
  have hstep1 : obsMul q q q % projMod q = projMod q - 1 := by
    simp only [obsMul]
    have heq : q * q + q = projMod q - 1 := by omega
    rw [heq]
    exact Nat.mod_eq_of_lt (by omega)
  have hstep2 : obsMul q (projMod q - 1) (projMod q - 1) % projMod q = q + 1 := by
    simp only [obsMul]
    have hid : (projMod q - 1) * (projMod q - 1) + q = (q + 1) + projMod q * (projMod q - 2) := by
      have hmul : (projMod q - 1) * (projMod q - 1) + 1 = projMod q * (projMod q - 2) + 2 := by
        have hsub1 : (projMod q - 1) * (projMod q - 1) = projMod q * (projMod q - 1) - (projMod q - 1) := by
          rw [Nat.sub_mul, Nat.one_mul]
        have hsub2 : projMod q * (projMod q - 1) = projMod q * (projMod q - 2) + projMod q := by
          calc
            projMod q * (projMod q - 1)
                = projMod q * ((projMod q - 2) + 1) := by congr 1; omega
            _   = projMod q * (projMod q - 2) + projMod q := by rw [Nat.mul_add, Nat.mul_one]
        omega
      omega
    rw [hid, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hq_lt
  have hstep3 : obsMul q (q + 1) q % projMod q = q - 1 := by
    simp only [obsMul]
    have hid : (q + 1) * q + q = (q - 1) + projMod q * 1 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_one]
      omega
    rw [hid, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  have hstep4 : obsMul q (projMod q - 1) (q - 1) % projMod q = 1 := by
    simp only [obsMul]
    have hid : (projMod q - 1) * (q - 1) + q = 1 + projMod q * (q - 1) := by
      have hmul : (projMod q - 1) * (q - 1) + (q - 1) = projMod q * (q - 1) := by
        calc
          (projMod q - 1) * (q - 1) + (q - 1)
              = (projMod q - 1) * (q - 1) + 1 * (q - 1) := by rw [Nat.one_mul]
          _   = (projMod q - 1 + 1) * (q - 1) := (Nat.add_mul _ _ _).symm
          _   = projMod q * (q - 1) := by
                have : projMod q - 1 + 1 = projMod q := Nat.sub_add_cancel (by omega)
                rw [this]
      omega
    rw [hid, Nat.add_mul_mod_self_left]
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
    • В резонансном кольце (`q = 13, N = 183`) неподвижных точек НЕТ (`[]`). -/
theorem selfFixedPoints_spectrum :
    selfFixedPoints 1 = [2] ∧
    selfFixedPoints 2 = [4] ∧
    selfFixedPoints 7 = [23, 35] ∧
    selfFixedPoints 12 = [31, 127] ∧
    selfFixedPoints 13 = [] := by
  decide

end Chronogenesis.Sec43

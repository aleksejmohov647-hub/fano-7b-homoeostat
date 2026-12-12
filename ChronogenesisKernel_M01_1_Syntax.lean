namespace ChronogenesisKernel.M01.Syntax

/-- Свободная магма с одним образующим `zero` и бинарной операцией `dist`. -/
inductive ZeroForm
  | zero
  | dist (f g : ZeroForm)
  deriving DecidableEq, Repr

/-- Канонический k-й элемент, порождённый итеративным сдвигом на первичное различие `dist zero zero`. -/
def genZero : Nat → ZeroForm
  | 0 => .zero
  | 1 => .dist .zero .zero
  | k + 2 => .dist (.dist .zero .zero) (genZero (k + 1))

/-- Деформированное сложение на остатках `0 .. n - 1`:
    `0 ⊕ 0 = 1`, `0 ⊕ y = y` (для `y ≠ 0`), `x ⊕ y = (x + y) % n` (для `x ≠ 0`). -/
def opN (n x y : Nat) : Nat :=
  let x' := x % n
  let y' := y % n
  let v := if x' == 0 then (if y' == 0 then 1 else y') else x' + y'
  v % n

/-- Чисто синтаксическая нормализация терма в канонический индекс `0 .. n - 1`. -/
def ZeroForm.normN (n : Nat) : ZeroForm → Nat
  | .zero => 0
  | .dist f g => opN n (f.normN n) (g.normN n)

/-- Семантическая интерпретация в конечном типе `Fin n`. -/
def ZeroForm.evalN (n : Nat) [NeZero n] (f : ZeroForm) : Fin n :=
  ⟨f.normN n, by
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    cases f with
    | zero => exact hn
    | dist a b => exact Nat.mod_lt _ hn⟩

theorem opN_lt (n : Nat) [NeZero n] (x y : Nat) : opN n x y < n :=
  Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))

theorem opN_mod_left (n x y : Nat) : opN n (x % n) y = opN n x y := by
  simp only [opN, Nat.mod_mod]

theorem opN_mod_right (n x y : Nat) : opN n x (y % n) = opN n x y := by
  simp only [opN, Nat.mod_mod]

theorem opN_comm (n x y : Nat) : opN n x y = opN n y x := by
  simp only [opN, beq_iff_eq]
  by_cases hx : x % n = 0 <;> by_cases hy : y % n = 0
  · simp only [hx, hy, ↓reduceIte]
  · simp only [hx, hy, ↓reduceIte, Nat.zero_add, Nat.mod_mod]
  · simp only [hx, hy, ↓reduceIte, Nat.add_zero, Nat.mod_mod]
  · simp only [hx, hy, ↓reduceIte, Nat.add_comm]

theorem opN_zero_left_of_ne_zero (n y : Nat) (hy : y % n ≠ 0) : opN n 0 y = y % n := by
  simp only [opN, Nat.zero_mod, beq_iff_eq, hy, ↓reduceIte, Nat.mod_mod]

theorem opN_zero_right_of_ne_zero (n x : Nat) (hx : x % n ≠ 0) : opN n x 0 = x % n := by
  rw [opN_comm, opN_zero_left_of_ne_zero n x hx]

theorem opN_one_left_succ (n k : Nat) : opN n 1 (k + 1) = (k + 2) % n := by
  by_cases hn0 : n = 0
  · subst hn0
    simp only [opN, Nat.mod_zero]
    have h10 : (1 == 0) = false := rfl
    rw [h10]
    dsimp only
    omega
  · by_cases hn1 : n = 1
    · subst hn1
      simp only [opN, Nat.mod_one]
    · have h1n : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
      simp only [opN, beq_iff_eq, h1n]
      have h10 : (1 : Nat) ≠ 0 := by omega
      simp only [h10, ↓reduceIte]
      rw [Nat.add_mod 1 (k + 1) n, h1n, Nat.add_comm 1 (k + 1), ← Nat.add_assoc]

theorem normN_genZero (n k : Nat) :
    (genZero k).normN n = k % n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero =>
      simp only [genZero, ZeroForm.normN, opN, Nat.zero_mod, beq_iff_eq, ↓reduceIte]
    | succ k =>
      change opN n ((genZero 1).normN n) ((genZero (k + 1)).normN n) = (k + 2) % n
      have h1 : (genZero 1).normN n = 1 % n := by
        simp only [genZero, ZeroForm.normN, opN, Nat.zero_mod, beq_iff_eq, ↓reduceIte]
      rw [h1, ih, opN_mod_left, opN_mod_right, opN_one_left_succ]

end ChronogenesisKernel.M01.Syntax

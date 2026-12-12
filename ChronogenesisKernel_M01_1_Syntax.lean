namespace ChronogenesisKernel.M01.Syntax

/-- Свободная магма с одним образующим `zero` и бинарной операцией `dist`. -/
inductive ZeroForm
  | zero
  | dist (f g : ZeroForm)
  deriving DecidableEq, Repr

/-- Канонический k-й правый гребень (нормальная форма). -/
def genZero : Nat → ZeroForm
  | 0 => .zero
  | k + 1 => .dist (genZero k) .zero

/-- Деформированное сложение на остатках `0 .. n - 1`. -/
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
  simp [opN, Nat.mod_mod]

theorem opN_mod_right (n x y : Nat) : opN n x (y % n) = opN n x y := by
  simp [opN, Nat.mod_mod]

theorem opN_comm (n x y : Nat) : opN n x y = opN n y x := by
  simp only [opN, beq_iff_eq]
  by_cases hx : x % n = 0 <;> by_cases hy : y % n = 0
  · simp [hx, hy]
  · simp [hx, hy, Nat.mod_mod]
  · simp [hx, hy, Nat.mod_mod]
  · simp [hx, hy, Nat.add_comm]

theorem opN_zero_succ (n k : Nat) : opN n 0 (k + 1) = (k + 1) % n := by
  simp only [opN, Nat.zero_mod, beq_iff_eq, ↓reduceIte]
  by_cases hk : (k + 1) % n = 0
  · simp [hk]
  · simp [hk, Nat.mod_mod]

theorem opN_succ_zero (n k : Nat) : opN n (k + 1) 0 = (k + 1) % n := by
  rw [opN_comm, opN_zero_succ]

theorem opN_right_step (n : Nat) [NeZero n] (a b : Nat) :
    opN n a (b + 1) = opN n (opN n a b) 0 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  simp only [opN, Nat.zero_mod, beq_iff_eq, ↓reduceIte]
  by_cases ha : a % n = 0
  · simp only [ha, ↓reduceIte]
    by_cases hb : b % n = 0
    · have hb1 : (b + 1) % n = 1 % n := by rw [Nat.add_mod, hb, Nat.zero_add]
      by_cases hn1 : n = 1
      · subst hn1; simp
      · have h1n : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
        simp [hb, hb1, h1n, Nat.mod_mod]
    · have hb1 : (b + 1) % n = (b % n + 1) % n := by rw [Nat.add_mod]
      by_cases hb1_zero : (b + 1) % n = 0
      · simp [hb, hb1_zero, Nat.mod_mod]
      · simp [hb, hb1_zero, hb1, Nat.mod_mod]
  · simp only [ha, ↓reduceIte]
    by_cases hb : b % n = 0
    · have hb1 : (b + 1) % n = 1 % n := by rw [Nat.add_mod, hb, Nat.zero_add]
      by_cases hn1 : n = 1
      · subst hn1; simp
      · have h1n : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
        by_cases ha1 : (a % n + 1) % n = 0
        · simp [hb, hb1, h1n, ha1]
        · simp [hb, hb1, h1n, ha1, Nat.mod_mod]
    · have hsum : (a % n + (b + 1) % n) % n = ((a % n + b % n) % n + 1) % n := by
        rw [← Nat.add_mod, Nat.add_assoc]; simp [Nat.add_mod]
      by_cases hs0 : (a % n + b % n) % n = 0
      · have hs1 : ((a % n + b % n) % n + 1) % n = 1 % n := by rw [hs0, Nat.zero_add]
        simp [hb, hs0, hsum, hs1]
      · simp [hb, hs0, hsum, Nat.mod_mod]

theorem normN_genZero (n : Nat) [NeZero n] (k : Nat) :
    (genZero k).normN n = k % n := by
  induction k with
  | zero => simp [genZero, ZeroForm.normN]
  | succ k ih =>
    simp only [genZero, ZeroForm.normN, ih]
    rw [opN_mod_left, opN_succ_zero]

end ChronogenesisKernel.M01.Syntax

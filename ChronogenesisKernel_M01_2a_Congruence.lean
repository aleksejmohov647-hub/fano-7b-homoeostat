namespace ChronogenesisKernel.M01.Congruence

inductive ZeroForm
  | zero
  | dist (f g : ZeroForm)
  deriving DecidableEq, Repr

def genZero : Nat → ZeroForm
  | 0 => .zero
  | 1 => .dist .zero .zero
  | k + 2 => .dist (.dist .zero .zero) (genZero (k + 1))

def opN (n x y : Nat) : Nat :=
  let x' := x % n
  let y' := y % n
  let v := if x' == 0 then (if y' == 0 then 1 else y') else x' + y'
  v % n

def ZeroForm.normN (n : Nat) : ZeroForm → Nat
  | .zero => 0
  | .dist f g => opN n (f.normN n) (g.normN n)

def ZeroForm.evalN (n : Nat) [NeZero n] (f : ZeroForm) : Fin n :=
  ⟨f.normN n, by
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    cases f with
    | zero => exact hn
    | dist a b => exact Nat.mod_lt _ hn⟩

theorem opN_mod_left (n x y : Nat) : opN n (x % n) y = opN n x y := by
  simp only [opN, Nat.mod_mod]

theorem opN_mod_right (n x y : Nat) : opN n x (y % n) = opN n x y := by
  simp only [opN, Nat.mod_mod]

theorem opN_comm (n x y : Nat) : opN n x y = opN n y x := by
  simp only [opN, beq_iff_eq]
  by_cases hx : x % n = 0 <;> by_cases hy : y % n = 0
  · simp only [hx, hy, ↓reduceIte]
  · simp only [hx, hy, ↓reduceIte, Nat.add_zero, Nat.mod_mod]
  · simp only [hx, hy, ↓reduceIte, Nat.add_zero, Nat.mod_mod]
  · simp only [hx, hy, ↓reduceIte, Nat.add_comm]

theorem opN_zero_left_of_ne_zero (n y : Nat) (hy : y % n ≠ 0) : opN n 0 y = y % n := by
  simp only [opN, Nat.zero_mod, beq_iff_eq, hy, ↓reduceIte, Nat.mod_mod]

theorem opN_zero_right_of_ne_zero (n x : Nat) (hx : x % n ≠ 0) : opN n x 0 = x % n := by
  rw [opN_comm, opN_zero_left_of_ne_zero n x hx]

theorem opN_one_left_succ (n k : Nat) : opN n 1 (k + 1) = (k + 2) % n := by
  by_cases hn0 : n = 0
  · subst hn0
    have h10 : (1 : Nat) ≠ 0 := by omega
    simp only [opN, Nat.mod_zero, beq_iff_eq, h10, ↓reduceIte]
    omega
  · by_cases hn1 : n = 1
    · subst hn1
      simp only [opN, Nat.mod_one]
    · have h1n : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
      have h10 : (1 : Nat) ≠ 0 := by omega
      simp only [opN, beq_iff_eq, h1n, h10, ↓reduceIte]
      rw [Nat.add_mod_mod, Nat.add_comm 1 (k + 1)]

theorem opN_of_lt (n a b : Nat) (ha0 : 0 < a) (han : a < n) (_hb0 : 0 < b) (hbn : b < n) :
    opN n a b = (a + b) % n := by
  have ham : a % n = a := Nat.mod_eq_of_lt han
  have hbm : b % n = b := Nat.mod_eq_of_lt hbn
  have ha_ne : a ≠ 0 := by omega
  simp only [opN, beq_iff_eq, ham, hbm, ha_ne, ↓reduceIte]

theorem normN_genZero (n k : Nat) : (genZero k).normN n = k % n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => simp only [genZero, ZeroForm.normN, opN, Nat.zero_mod, beq_iff_eq, ↓reduceIte]
    | succ k =>
      change opN n ((genZero 1).normN n) ((genZero (k + 1)).normN n) = (k + 2) % n
      have h1 : (genZero 1).normN n = 1 % n := by
        simp only [genZero, ZeroForm.normN, opN, Nat.zero_mod, beq_iff_eq, ↓reduceIte]
      rw [h1, ih, opN_mod_left, opN_mod_right, opN_one_left_succ]

inductive ZeroEqN (n : Nat) : ZeroForm → ZeroForm → Prop
  | refl (f) : ZeroEqN n f f
  | symm {f g} : ZeroEqN n f g → ZeroEqN n g f
  | trans {f g h} : ZeroEqN n f g → ZeroEqN n g h → ZeroEqN n f h
  | cycle : ZeroEqN n (genZero n) .zero
  | left_zero_of_lt {k : Nat} : 0 < k → k < n →
      ZeroEqN n (.dist .zero (genZero k)) (genZero k)
  | right_zero_of_lt {k : Nat} : 0 < k → k < n →
      ZeroEqN n (.dist (genZero k) .zero) (genZero k)
  | step_one_left {a b : Nat} : 0 < a → a < n → 0 < b → b < n →
      ZeroEqN n (.dist (genZero (a + 1)) (genZero b)) (.dist (genZero 1) (.dist (genZero a) (genZero b)))
  | dist_cong {f₁ f₂ g₁ g₂} :
      ZeroEqN n f₁ f₂ → ZeroEqN n g₁ g₂ → ZeroEqN n (.dist f₁ g₁) (.dist f₂ g₂)

theorem zeroEqN_norm_sound (n : Nat) [NeZero n] {f g : ZeroForm} (h : ZeroEqN n f g) :
    f.normN n = g.normN n := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cycle => simp only [ZeroForm.normN, normN_genZero, Nat.mod_self]
  | @left_zero_of_lt k hk0 hkn =>
    simp only [ZeroForm.normN, normN_genZero]
    rw [opN_mod_right]
    have hkne : k % n ≠ 0 := by rw [Nat.mod_eq_of_lt hkn]; omega
    rw [opN_zero_left_of_ne_zero n k hkne]
  | @right_zero_of_lt k hk0 hkn =>
    simp only [ZeroForm.normN, normN_genZero]
    rw [opN_mod_left]
    have hkne : k % n ≠ 0 := by rw [Nat.mod_eq_of_lt hkn]; omega
    rw [opN_zero_right_of_ne_zero n k hkne]
  | @step_one_left a b ha0 han hb0 hbn =>
    simp only [ZeroForm.normN, normN_genZero]
    rw [opN_mod_left n (a + 1), opN_mod_right n (a + 1),
        opN_mod_left n 1, opN_mod_left n a, opN_mod_right n a]
    rw [opN_of_lt n a b ha0 han hb0 hbn]
    have h1n : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
    have h10 : (1 : Nat) ≠ 0 := by omega
    by_cases ha1 : a + 1 = n
    · have ha1m : (a + 1) % n = 0 := by rw [ha1, Nat.mod_self]
      have hbne : b % n ≠ 0 := by rw [Nat.mod_eq_of_lt hbn]; omega
      have hab : (a + b) % n = b - 1 := by
        have heq : a + b = n + (b - 1) := by omega
        rw [heq, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hab]
      simp only [opN, beq_iff_eq, ha1m, hbne, h1n, h10, ↓reduceIte]
      rw [Nat.mod_eq_of_lt hbn, Nat.mod_eq_of_lt (show b - 1 < n by omega)]
      have h1b : 1 + (b - 1) = b := by omega
      rw [h1b]
    · rw [opN_of_lt n (a + 1) b (by omega) (by omega) hb0 hbn]
      simp only [opN, beq_iff_eq, h1n, h10, ↓reduceIte]
      have heq : a + 1 + b = 1 + (a + b) := by omega
      rw [heq, Nat.add_mod 1 (a + b) n]
      symm
      rw [Nat.mod_mod, Nat.add_mod 1 ((a + b) % n) n, Nat.mod_mod]
  | dist_cong _ _ ih1 ih2 => simp only [ZeroForm.normN, ih1, ih2]

theorem zeroEqN_sound (n : Nat) [NeZero n] {f g : ZeroForm} (h : ZeroEqN n f g) :
    f.evalN n = g.evalN n :=
  Fin.ext (zeroEqN_norm_sound n h)

end ChronogenesisKernel.M01.Congruence

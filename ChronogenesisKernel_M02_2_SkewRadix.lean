namespace ChronogenesisKernel.M02.SkewRadix

/-- Симметричная разность `|a - b|`. -/
def absDiff (a b : Nat) : Nat := (a - b) + (b - a)

/-- Косое сложение с генеративным нулём: `0 ⊕ 0 = 1`, `0 ⊕ y = y`, `x ⊕ y = x + y` (`x ≠ 0`). -/
def addSkew (x y : Nat) : Nat :=
  if x == 0 then (if y == 0 then 1 else y) else x + y

/-- Косое умножение с метрическим сдвигом: `a ∘_ε b = a * b + ε * |a - b|`. -/
def mulSkew (eps a b : Nat) : Nat :=
  a * b + eps * absDiff a b

theorem addSkew_pos_left {x : Nat} (hx : 0 < x) (y : Nat) :
    addSkew x y = x + y := by
  have hx0 : (x == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp only [addSkew, hx0, Bool.false_eq_true, ↓reduceIte]

theorem mulSkew_pos {eps a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    0 < mulSkew eps a b := by
  unfold mulSkew
  have hab : 0 < a * b := Nat.mul_pos ha hb
  omega

theorem absDiff_zero_left (y : Nat) : absDiff 0 y = y := by
  unfold absDiff; omega

theorem absDiff_self (x : Nat) : absDiff x x = 0 := by
  unfold absDiff; omega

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
/-- 1. Закон косой дистрибутивности в ненулевой области (`x, y, z > 0`):
    линейная часть `x * (y + z)` расщепляется точно, а весь дефект дистрибутивности
    сводится к балансу метрических разностей `|x - (y + z)|` и `|x - y| + |x - z|`. -/
theorem skew_distributivity_interior (eps x y z : Nat)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    mulSkew eps x (addSkew y z) + eps * (absDiff x y + absDiff x z) =
      addSkew (mulSkew eps x y) (mulSkew eps x z) + eps * absDiff x (y + z) := by
  have hyz : addSkew y z = y + z := addSkew_pos_left hy z
  have hxy_pos : 0 < mulSkew eps x y := mulSkew_pos hx hy
  have hadd_mul : addSkew (mulSkew eps x y) (mulSkew eps x z) =
      mulSkew eps x y + mulSkew eps x z := addSkew_pos_left hxy_pos _
  rw [hyz, hadd_mul]
  unfold mulSkew
  have hlin : x * (y + z) = x * y + x * z := Nat.mul_add x y z
  have hd1 : eps * (absDiff x y + absDiff x z) = eps * absDiff x y + eps * absDiff x z :=
    Nat.mul_add eps _ _
  rw [hlin, hd1]
  omega

/-- 2. Аномалия косого нуля при раскрытии скобок (`y = 0, z = 0`, `x ≥ 1`, `ε ≥ 1`):
    слева косой нуль рождает единицу `0 ⊕ 0 = 1`, давая `x ∘_ε 1 = x + ε(x - 1)`,
    а справа два масштабированных нуля складываются в `2 * (ε * x)`. -/
theorem skew_distributivity_zero_anomaly (eps x : Nat) (heps : 1 ≤ eps) (hx : 1 ≤ x) :
    mulSkew eps x (addSkew 0 0) = x + eps * (x - 1) ∧
    addSkew (mulSkew eps x 0) (mulSkew eps x 0) = 2 * (eps * x) := by
  have h00 : addSkew 0 0 = 1 := rfl
  have hx0 : mulSkew eps x 0 = eps * x := by
    unfold mulSkew absDiff
    simp only [Nat.mul_zero, Nat.zero_add, Nat.sub_zero, Nat.zero_sub, Nat.add_zero]
  have hpos : 0 < eps * x := Nat.mul_pos heps hx
  refine ⟨?_, ?_⟩
  · rw [h00]
    unfold mulSkew absDiff
    have hx1 : x - 1 + (1 - x) = x - 1 := by omega
    rw [Nat.mul_one, hx1]
  · rw [hx0, addSkew_pos_left hpos]
    omega

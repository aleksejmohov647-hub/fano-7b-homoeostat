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
/-- Возведение в косую степень `B ^ₖ ε` (слева направо). -/
def powSkew (eps B : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => mulSkew eps (powSkew eps B k) B

/-- 1. Сборка многозначного числа СВЕРХУ ВНИЗ по схеме Горнера:
    `((dₘ ∘_ε B) ⊕ dₘ₋₁) ∘_ε B ...`. -/
def evalHornerSkew (eps B : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => addSkew (mulSkew eps (evalHornerSkew eps B ds) B) d

/-- 2. Сборка многозначного числа ПО РАЗРЯДНЫМ СТЕПЕНЯМ (`dᵢ ∘_ε Bⁱ`):
    каждая цифра умножается на свою косую степень основания `powSkew eps B i`. -/
def evalPowerSkew (eps B : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds =>
    let rest := ds.zipIdx.foldl (fun acc (digit, idx) =>
      addSkew acc (mulSkew eps digit (powSkew eps B (idx + 1)))) d
    rest

/-- Классическая позиционная оценка (предел `ε = 0` и стандартное сложение `+`). -/
def evalClassical (B : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => d + evalClassical B ds * B

/-- Теорема 3 (Классический предел позиционной системы):
    при `ε = 0` схема Горнера на положительных разрядах точно совпадает с классическим
    полиномом `∑ dᵢ Bⁱ`. -/
theorem evalHornerSkew_zero_eps_eq_classical (B : Nat) (hB : 0 < B) :
    ∀ ds : List Nat, (∀ x ∈ ds, 0 < x) →
      evalHornerSkew 0 B ds = evalClassical B ds
  | [], _ => rfl
  | d :: ds, hpos => by
    have hd : 0 < d := hpos d (List.mem_cons_self ..)
    have hds : ∀ x ∈ ds, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem d hx)
    have ih := evalHornerSkew_zero_eps_eq_classical B hB ds hds
    dsimp only [evalHornerSkew, evalClassical, mulSkew]
    rw [ih, Nat.zero_mul, Nat.add_zero]
    by_cases hc : evalClassical B ds = 0
    · rw [hc, Nat.zero_mul]
      have hd0 : (d == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp only [addSkew, beq_iff_eq, ↓reduceIte, hd0, Bool.false_eq_true]
      omega
    · have hmul_pos : 0 < evalClassical B ds * B := Nat.mul_pos (by omega) hB
      rw [addSkew_pos_left hmul_pos, Nat.add_comm]

/-- Теорема 4 (Расщепление схемы Горнера и разрядных степеней при `ε ≥ 1`):
    при ненулевой деформации `ε ≥ 1` последовательная свёртка по схеме Горнера
    (`evalHornerSkew`) и прямое суммирование по разрядным степеням (`evalPowerSkew`)
    строго расходятся как на 12-ричной базе (`B = 12, ε = 2`), так и на 7-ричной базе Фано
    (`B = 7, ε = 1`) для числа `[1, 1, 2]` (`211`). -/
theorem skew_radix_direction_splitting :
    evalHornerSkew 2 12 [1, 1, 2] ≠ evalPowerSkew 2 12 [1, 1, 2] ∧
    evalHornerSkew 1 7 [1, 1, 2] ≠ evalPowerSkew 1 7 [1, 1, 2] := by
  constructor <;> decide

end ChronogenesisKernel.M02.SkewRadix

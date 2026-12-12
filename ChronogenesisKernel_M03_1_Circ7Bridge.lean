namespace ChronogenesisKernel.M03.Circ7Bridge

/-- Свободная магма различий из чистого нуля. -/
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

def evalSetoid (n : Nat) [NeZero n] : Setoid ZeroForm :=
  ⟨fun f g => f.evalN n = g.evalN n, ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩⟩

abbrev QuotientZeroN (n : Nat) [NeZero n] := Quotient (evalSetoid n)

def QuotientZeroN.toFin (n : Nat) [NeZero n] : QuotientZeroN n → Fin n :=
  Quotient.lift (ZeroForm.evalN n) (fun _ _ h => h)

def zElem (n : Nat) [NeZero n] (k : Nat) : QuotientZeroN n :=
  Quotient.mk (evalSetoid n) (genZero k)

def pureZero7 : QuotientZeroN 7 := zElem 7 0

def quotDist7 : QuotientZeroN 7 → QuotientZeroN 7 → QuotientZeroN 7 :=
  Quotient.lift₂
    (fun f g => Quotient.mk (evalSetoid 7) (.dist f g))
    (fun f₁ g₁ f₂ g₂ hf hg => by
      apply Quotient.sound
      apply Fin.ext
      have hfn : f₁.normN 7 = f₂.normN 7 := congrArg Fin.val hf
      have hgn : g₁.normN 7 = g₂.normN 7 := congrArg Fin.val hg
      change opN 7 (f₁.normN 7) (g₁.normN 7) = opN 7 (f₂.normN 7) (g₂.normN 7)
      rw [hfn, hgn])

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
      rw [h1, ih]
      by_cases hn0 : n = 0
      · subst hn0
        have h10 : (1 : Nat) ≠ 0 := by omega
        simp only [opN, Nat.mod_zero, beq_iff_eq, h10, ↓reduceIte]
        omega
      · by_cases hn1 : n = 1
        · subst hn1; simp only [opN, Nat.mod_one]
        · have h1n : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
          have h10 : (1 : Nat) ≠ 0 := by omega
          simp only [opN, Nat.mod_mod, beq_iff_eq, h1n, h10, ↓reduceIte]
          rw [Nat.add_mod_mod, Nat.add_comm 1 (k + 1)]

theorem toFin_zElem7 (x : QuotientZeroN 7) :
    zElem 7 (QuotientZeroN.toFin 7 x).val = x := by
  refine @Quotient.ind ZeroForm (evalSetoid 7)
    (fun q => zElem 7 (QuotientZeroN.toFin 7 q).val = q) (fun f => ?_) x
  apply Quotient.sound
  apply Fin.ext
  change (genZero (f.normN 7)).normN 7 = f.normN 7
  rw [normN_genZero]
  cases f with
  | zero => rfl
  | dist a b => exact Nat.mod_mod _ 7

/-- 7-компонентный циркулянт на горизонте Фано (`c₀ .. c₆`). -/
structure Circ7 where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat
  c6 : Nat
  deriving DecidableEq, Repr

/-- Проекция циркулянта на индекс `i : Fin 7`. -/
def Circ7.get (c : Circ7) (i : Fin 7) : Nat :=
  match i.val with
  | 0 => c.c0
  | 1 => c.c1
  | 2 => c.c2
  | 3 => c.c3
  | 4 => c.c4
  | 5 => c.c5
  | _ => c.c6

/-- Сборка циркулянта из функции `Fin 7 → Nat`. -/
def Circ7.ofFn (f : Fin 7 → Nat) : Circ7 :=
  { c0 := f 0, c1 := f 1, c2 := f 2, c3 := f 3, c4 := f 4, c5 := f 5, c6 := f 6 }

/-- Канонический базисный вектор циркулянта по индексу `i : Fin 7`. -/
def Circ7.basis (i : Fin 7) : Circ7 :=
  Circ7.ofFn (fun j => if j == i then 1 else 0)

/-- Покомпонентное сложение циркулянтов. -/
def Circ7.add (a b : Circ7) : Circ7 :=
  Circ7.ofFn (fun i => a.get i + b.get i)

/-- Скалярное произведение двух циркулянтных векторов. -/
def Circ7.dot (a b : Circ7) : Nat :=
  a.c0 * b.c0 + a.c1 * b.c1 + a.c2 * b.c2 + a.c3 * b.c3 +
  a.c4 * b.c4 + a.c5 * b.c5 + a.c6 * b.c6

/-- Транспонированный циркулянт `Cᵀ`: `(Cᵀ)ᵢ = C_{(-i) mod 7}`. -/
def Circ7.transpose (c : Circ7) : Circ7 :=
  { c0 := c.c0, c1 := c.c6, c2 := c.c5, c3 := c.c4, c4 := c.c3, c5 := c.c2, c6 := c.c1 }

/-- Циркулянтная свёртка (произведение в групповом кольце `ℕ[ℤ/7ℤ]`). -/
def Circ7.conv (a b : Circ7) : Circ7 :=
  Circ7.ofFn (fun k =>
    let idx (j : Nat) : Fin 7 := ⟨(k.val + 7 - j) % 7, Nat.mod_lt _ (by omega)⟩
    a.get 0 * b.get (idx 0) + a.get 1 * b.get (idx 1) + a.get 2 * b.get (idx 2) +
    a.get 3 * b.get (idx 3) + a.get 4 * b.get (idx 4) + a.get 5 * b.get (idx 5) +
    a.get 6 * b.get (idx 6))

/-- Каноническое базисное вложение: отображение классов фактор-магмы `QuotientZeroN 7`
    в ортонормированный базис 7-компонентных циркулянтов `Circ7`. -/
def quotient7ToCirc7 (x : QuotientZeroN 7) : Circ7 :=
  Circ7.basis (QuotientZeroN.toFin 7 x)

/-- Характеристический циркулянт плоскости Фано `PG(2, 2)` (разностное множество Зингера `{1, 2, 4}`). -/
def fanoSingersCirc7 : Circ7 :=
  { c0 := 0, c1 := 1, c2 := 1, c3 := 0, c4 := 1, c5 := 0, c6 := 0 }

/-- Единичный циркулянт `I` и всеединичный циркулянт `J`. -/
def idCirc7 : Circ7 := Circ7.basis 0
def allOnesCirc7 : Circ7 := { c0 := 1, c1 := 1, c2 := 1, c3 := 1, c4 := 1, c5 := 1, c6 := 1 }

/-- 1. Инъективность базисного вложения `Circ7.basis`. -/
theorem circ7_basis_injective : ∀ (i j : Fin 7), Circ7.basis i = Circ7.basis j → i = j := by
  decide

/-- 2. Теорема об инъективности канонического вложения `quotient7ToCirc7`:
    различные классы фактор-магмы не склеиваются при переходе в пространство циркулянтов. -/
theorem quotient7ToCirc7_injective (x y : QuotientZeroN 7)
    (h : quotient7ToCirc7 x = quotient7ToCirc7 y) : x = y := by
  have hfin : QuotientZeroN.toFin 7 x = QuotientZeroN.toFin 7 y :=
    circ7_basis_injective _ _ h
  have hval : (QuotientZeroN.toFin 7 x).val = (QuotientZeroN.toFin 7 y).val :=
    congrArg Fin.val hfin
  rw [← toFin_zElem7 x, ← toFin_zElem7 y, hval]

/-- 3. Ортогональность образов различных классов в `Circ7`. -/
theorem quotient7ToCirc7_orthogonal (x y : QuotientZeroN 7) (hne : x ≠ y) :
    Circ7.dot (quotient7ToCirc7 x) (quotient7ToCirc7 y) = 0 := by
  have hfin_ne : QuotientZeroN.toFin 7 x ≠ QuotientZeroN.toFin 7 y := by
    intro h
    apply hne
    rw [← toFin_zElem7 x, ← toFin_zElem7 y, congrArg Fin.val h]
  unfold quotient7ToCirc7
  generalize QuotientZeroN.toFin 7 x = i at hfin_ne ⊢
  generalize QuotientZeroN.toFin 7 y = j at hfin_ne ⊢
  revert i j hfin_ne
  decide

/-- 4. Комбинаторное тождество инцидентности плоскости Фано `PG(2, 2)`:
    `C ⋆ Cᵀ = 2I + J` для циркулянта Зингера `{1, 2, 4}`. -/
theorem fano_circulant_incidence_identity :
    Circ7.conv fanoSingersCirc7 (Circ7.transpose fanoSingersCirc7) =
      Circ7.add (Circ7.add idCirc7 idCirc7) allOnesCirc7 := by
  decide

/-- 5. Дефект линейного сдвига на нулевом классе:
    в линейном циркулянте сдвиг нулевого базисного вектора на `1` (`conv idCirc7 (basis 1)`)
    совпадает с генерацией из чистого нуля `quotDist7 pureZero7 pureZero7`,
    но для любого ненулевого класса `k ≠ 0` чистый нуль `pureZero7` действует как нейтральный
    элемент (`quotDist7 pureZero7 x = x`), нарушая линейность сдвига. -/
theorem circ7_zero_generator_vs_neutral :
    quotient7ToCirc7 (quotDist7 pureZero7 pureZero7) = Circ7.conv idCirc7 (Circ7.basis 1) ∧
    ∀ (k : Fin 7), k ≠ 0 →
      quotient7ToCirc7 (quotDist7 pureZero7 (zElem 7 k.val)) = quotient7ToCirc7 (zElem 7 k.val) := by
  constructor
  · have h00 : quotDist7 pureZero7 pureZero7 = zElem 7 1 := by
      apply Quotient.sound
      apply Fin.ext
      change opN 7 0 0 = (genZero 1).normN 7
      rw [normN_genZero]
      rfl
    rw [h00]
    decide
  · intro k hk
    have hneut : quotDist7 pureZero7 (zElem 7 k.val) = zElem 7 k.val := by
      apply Quotient.sound
      apply Fin.ext
      change opN 7 0 ((genZero k.val).normN 7) = (genZero k.val).normN 7
      rw [normN_genZero, Nat.mod_eq_of_lt k.isLt]
      have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
      simp only [opN, Nat.zero_mod, beq_iff_eq, Nat.mod_eq_of_lt k.isLt, hk0, ↓reduceIte]
    rw [hneut]

/-- Масштабирование циркулянта на натуральный множитель. -/
def Circ7.scale (s : Nat) (c : Circ7) : Circ7 :=
  Circ7.ofFn (fun i => s * c.get i)

/-- Сумма всех компонент (функционал аугментации `ε : ℕ[ℤ/7ℤ] → ℕ`). -/
def Circ7.mass (c : Circ7) : Nat :=
  c.c0 + c.c1 + c.c2 + c.c3 + c.c4 + c.c5 + c.c6

/-- Симметричная разность натуральных чисел `|x - y|`. -/
def absDiff (x y : Nat) : Nat := (x - y) + (y - x)

/-- Деформированная (косая) циркулянтная свёртка с метрическим дефектом `ε * |aⱼ - b_{k-j}|`. -/
def Circ7.skewConv (eps : Nat) (a b : Circ7) : Circ7 :=
  Circ7.ofFn (fun k =>
    let idx (j : Nat) : Fin 7 := ⟨(k.val + 7 - j) % 7, Nat.mod_lt _ (by omega)⟩
    let term (j : Fin 7) : Nat :=
      let aj := a.get j
      let bj := b.get (idx j.val)
      aj * bj + eps * absDiff aj bj
    term 0 + term 1 + term 2 + term 3 + term 4 + term 5 + term 6)

/-- Целочисленный калибровочный оператор Зингера `K̂₄₅ = 45 I + C` (`45 = C(10, 2)`). -/
def singerCalibOp (c : Circ7) : Circ7 :=
  Circ7.add (Circ7.scale 45 c) (Circ7.conv fanoSingersCirc7 c)

/-- 6. Общая теорема аугментации: `mass (a ⋆ b) = mass a * mass b`. -/
theorem circ7_mass_conv (a b : Circ7) :
    Circ7.mass (Circ7.conv a b) = Circ7.mass a * Circ7.mass b := by
  cases a with | mk a0 a1 a2 a3 a4 a5 a6 =>
  cases b with | mk b0 b1 b2 b3 b4 b5 b6 =>
  dsimp only [Circ7.mass, Circ7.conv, Circ7.ofFn, Circ7.get]
  simp only [Nat.add_mul, Nat.mul_add]
  omega

/-- 7. Точное квадратичное минимальное уравнение оператора Зингера на плоскости Фано:
    `K̂₄₅²(v) + 1982 v = 89 K̂₄₅(v) + 2 (J ⋆ v)`. -/
theorem singerCalibOp_quadratic_identity (v : Circ7) :
    Circ7.add (singerCalibOp (singerCalibOp v)) (Circ7.scale 1982 v) =
      Circ7.add (Circ7.scale 89 (singerCalibOp v))
        (Circ7.scale 2 (Circ7.conv allOnesCirc7 v)) := by
  cases v with | mk v0 v1 v2 v3 v4 v5 v6 =>
  dsimp only [singerCalibOp, fanoSingersCirc7, allOnesCirc7, Circ7.add, Circ7.scale,
    Circ7.conv, Circ7.ofFn, Circ7.get]
  congr 1 <;> (simp only [Nat.mul_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]; omega)

/-- 8. Теорема о сохранении массы и факторе асимметрии `χ = 48 / 45 = 16 / 15`. -/
theorem circ7_singer_time_asymmetry (k : Fin 7) :
    let v := quotient7ToCirc7 (zElem 7 k.val)
    Circ7.mass v = 1 ∧
    Circ7.mass (Circ7.scale 45 v) = 45 ∧
    Circ7.mass (singerCalibOp v) = 48 ∧
    Circ7.mass (singerCalibOp v) * 15 = Circ7.mass (Circ7.scale 45 v) * 16 := by
  have hval : (QuotientZeroN.toFin 7 (zElem 7 k.val)).val = k.val := by
    change (genZero k.val).normN 7 = k.val
    rw [normN_genZero, Nat.mod_eq_of_lt k.isLt]
  have hv : quotient7ToCirc7 (zElem 7 k.val) = Circ7.basis k := by
    unfold quotient7ToCirc7
    congr 1
    exact Fin.ext hval
  dsimp only
  rw [hv]
  revert k
  decide

/-- 9. Неассоциативность косой циркулянтной свёртки `skewConv` на горизонте Фано при `ε = 1`. -/
theorem circ7_skewConv_nonassociative :
    Circ7.skewConv 1 (Circ7.skewConv 1 fanoSingersCirc7 (Circ7.basis 1)) (Circ7.basis 2) ≠
    Circ7.skewConv 1 fanoSingersCirc7 (Circ7.skewConv 1 (Circ7.basis 1) (Circ7.basis 2)) := by
  decide

end ChronogenesisKernel.M03.Circ7Bridge



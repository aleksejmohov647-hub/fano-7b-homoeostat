namespace ChronogenesisKernel.M01.MagmaIso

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

/-- Деформированная бинарная операция на конечном носителе `Fin n`. -/
def opFin (n : Nat) [NeZero n] (x y : Fin n) : Fin n :=
  ⟨opN n x.val y.val, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

/-- Фактор-множество по ядерной эквивалентности `f.evalN n = g.evalN n`. -/
def evalSetoid (n : Nat) [NeZero n] : Setoid ZeroForm :=
  ⟨fun f g => f.evalN n = g.evalN n, ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩⟩

abbrev QuotientZeroN (n : Nat) [NeZero n] := Quotient (evalSetoid n)

def QuotientZeroN.toFin (n : Nat) [NeZero n] : QuotientZeroN n → Fin n :=
  Quotient.lift (ZeroForm.evalN n) (fun _ _ h => h)

def zElem (n : Nat) [NeZero n] (k : Nat) : QuotientZeroN n :=
  Quotient.mk (evalSetoid n) (genZero k)

def pureZero (n : Nat) [NeZero n] : QuotientZeroN n := zElem n 0

theorem opN_mod_left (n x y : Nat) : opN n (x % n) y = opN n x y := by
  simp only [opN, Nat.mod_mod]

theorem opN_mod_right (n x y : Nat) : opN n x (y % n) = opN n x y := by
  simp only [opN, Nat.mod_mod]

theorem opN_one_left_succ (n k : Nat) : opN n 1 (k + 1) = (k + 2) % n := by
  by_cases hn0 : n = 0
  · subst hn0
    have h10 : (1 : Nat) ≠ 0 := by omega
    simp only [opN, Nat.mod_zero, beq_iff_eq, h10, ↓reduceIte]
    omega
  · by_cases hn1 : n = 1
    · subst hn1; simp only [opN, Nat.mod_one]
    · have h1n : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
      have h10 : (1 : Nat) ≠ 0 := by omega
      simp only [opN, beq_iff_eq, h1n, h10, ↓reduceIte]
      rw [Nat.add_mod_mod, Nat.add_comm 1 (k + 1)]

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

theorem zElem_toFin (n : Nat) [NeZero n] (k : Fin n) :
    QuotientZeroN.toFin n (zElem n k.val) = k := by
  apply Fin.ext
  change (genZero k.val).normN n = k.val
  rw [normN_genZero, Nat.mod_eq_of_lt k.isLt]

theorem toFin_zElem (n : Nat) [NeZero n] (x : QuotientZeroN n) :
    zElem n (QuotientZeroN.toFin n x).val = x := by
  refine @Quotient.ind ZeroForm (evalSetoid n)
    (fun q => zElem n (QuotientZeroN.toFin n q).val = q) (fun f => ?_) x
  apply Quotient.sound
  apply Fin.ext
  change (genZero (f.normN n)).normN n = f.normN n
  rw [normN_genZero]
  cases f with
  | zero => exact Nat.zero_mod n
  | dist a b => exact Nat.mod_mod _ n

/-- Индуцированная операция различия на фактортипе `QuotientZeroN n`. -/
def quotDist (n : Nat) [NeZero n] : QuotientZeroN n → QuotientZeroN n → QuotientZeroN n :=
  Quotient.lift₂
    (fun f g => Quotient.mk (evalSetoid n) (.dist f g))
    (fun f₁ g₁ f₂ g₂ hf hg => by
      apply Quotient.sound
      apply Fin.ext
      have hfn : f₁.normN n = f₂.normN n := congrArg Fin.val hf
      have hgn : g₁.normN n = g₂.normN n := congrArg Fin.val hg
      change opN n (f₁.normN n) (g₁.normN n) = opN n (f₂.normN n) (g₂.normN n)
      rw [hfn, hgn])

/-- 1. Прямой гомоморфизм магм: `toFin n` переводит `quotDist n` в `opFin n`. -/
theorem toFin_quotDist (n : Nat) [NeZero n] (x y : QuotientZeroN n) :
    QuotientZeroN.toFin n (quotDist n x y) =
      opFin n (QuotientZeroN.toFin n x) (QuotientZeroN.toFin n y) := by
  refine @Quotient.ind₂ ZeroForm ZeroForm (evalSetoid n) (evalSetoid n)
    (fun a b => QuotientZeroN.toFin n (quotDist n a b) =
      opFin n (QuotientZeroN.toFin n a) (QuotientZeroN.toFin n b))
    (fun f g => ?_) x y
  apply Fin.ext
  change opN n (f.normN n) (g.normN n) = opN n (f.normN n) (g.normN n)
  rfl

/-- 2. Обратный гомоморфизм магм: вложение `Fin n → QuotientZeroN n` сохраняет `opFin n`. -/
theorem zElem_opFin (n : Nat) [NeZero n] (a b : Fin n) :
    zElem n (opFin n a b).val = quotDist n (zElem n a.val) (zElem n b.val) := by
  apply Quotient.sound
  apply Fin.ext
  change (genZero (opN n a.val b.val)).normN n =
    opN n ((genZero a.val).normN n) ((genZero b.val).normN n)
  rw [normN_genZero, normN_genZero, normN_genZero]
  rw [opN_mod_left, opN_mod_right]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n)))

/-- 3. Закон генерации из чистого нуля в фактор-магме: `0 ⋆ 0 = zElem n 1`. -/
theorem quotDist_pureZero_self (n : Nat) [NeZero n] :
    quotDist n (pureZero n) (pureZero n) = zElem n 1 := by
  apply Quotient.sound
  apply Fin.ext
  change opN n 0 0 = (genZero 1).normN n
  rw [normN_genZero]
  simp only [opN, Nat.zero_mod, beq_iff_eq, ↓reduceIte]

/-- 4. Закон нейтральности чистого нуля для любого ненулевого класса `k` (`0 < k < n`). -/
theorem quotDist_pureZero_left (n : Nat) [NeZero n] (k : Fin n) (hk : 0 < k.val) :
    quotDist n (pureZero n) (zElem n k.val) = zElem n k.val := by
  apply Quotient.sound
  apply Fin.ext
  change opN n 0 ((genZero k.val).normN n) = (genZero k.val).normN n
  rw [normN_genZero, Nat.mod_eq_of_lt k.isLt]
  have hk0 : k.val ≠ 0 := Nat.ne_of_gt hk
  simp only [opN, Nat.zero_mod, beq_iff_eq, Nat.mod_eq_of_lt k.isLt, hk0, ↓reduceIte]

/-- 5. Теорема 1-порождённости фактор-магмы:
    любая подалгебра `P : QuotientZeroN n → Prop`, содержащая `pureZero n`
    и замкнутая относительно `quotDist n`, покрывает весь `QuotientZeroN n`. -/
theorem quotientZeroN_one_generated (n : Nat) [NeZero n]
    (P : QuotientZeroN n → Prop)
    (hp0 : P (pureZero n))
    (hpdist : ∀ x y, P x → P y → P (quotDist n x y)) :
    ∀ x : QuotientZeroN n, P x := by
  have hgen : ∀ k : Nat, P (zElem n k) := by
    intro k
    induction k with
    | zero => exact hp0
    | succ k ih =>
      cases k with
      | zero =>
        rw [← quotDist_pureZero_self]
        exact hpdist _ _ hp0 hp0
      | succ k =>
        have hstep : zElem n (k + 2) = quotDist n (zElem n 1) (zElem n (k + 1)) := rfl
        rw [hstep]
        have h1 : P (zElem n 1) := by
          rw [← quotDist_pureZero_self]
          exact hpdist _ _ hp0 hp0
        exact hpdist _ _ h1 ih
  intro x
  rw [← toFin_zElem n x]
  exact hgen (QuotientZeroN.toFin n x).val

end ChronogenesisKernel.M01.MagmaIso

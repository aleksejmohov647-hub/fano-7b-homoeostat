namespace ChronogenesisKernel.M01.MultLaws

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

def pureZero (n : Nat) [NeZero n] : QuotientZeroN n := zElem n 0

theorem opN_one_left_succ (n k : Nat) : opN n 1 (k + 1) = (k + 2) % n := by
  by_cases hn0 : n = 0
  · subst hn0; have h10 : (1 : Nat) ≠ 0 := by omega
    simp only [opN, Nat.mod_zero, beq_iff_eq, h10, ↓reduceIte]; omega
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
      rw [h1, ih]; simp only [opN, Nat.mod_mod]; exact opN_one_left_succ n k

def natAbsDiff (a b : Nat) : Nat := (a - b) + (b - a)

theorem natAbsDiff_trans (a b c : Nat) : natAbsDiff (a + c) (b + c) = natAbsDiff a b := by
  unfold natAbsDiff; omega

def mulShiftN (n eps a b : Nat) : Nat :=
  (a * b + eps * natAbsDiff a b) % n

def quotMulShift (n : Nat) [NeZero n] (eps x y : QuotientZeroN n) : QuotientZeroN n :=
  let e := (QuotientZeroN.toFin n eps).val
  let a := (QuotientZeroN.toFin n x).val
  let b := (QuotientZeroN.toFin n y).val
  zElem n (mulShiftN n e a b)

/-- Закон 1: Редукция к классическому умножению кольца `ℤ/nℤ` при `ε = pureZero n`. -/
theorem quotMulShift_zero_eq_mul (n : Nat) [NeZero n] (x y : QuotientZeroN n) :
    quotMulShift n (pureZero n) x y =
      zElem n ((QuotientZeroN.toFin n x).val * (QuotientZeroN.toFin n y).val) := by
  apply Quotient.sound; apply Fin.ext
  have h0 : (QuotientZeroN.toFin n (pureZero n)).val = 0 := rfl
  change (genZero (mulShiftN n _ _ _)).normN n = (genZero (_ * _)).normN n
  rw [h0, normN_genZero, normN_genZero]
  dsimp only [mulShiftN]; simp only [Nat.zero_mul, Nat.add_zero, Nat.mod_mod]

/-- Закон 2: Трансляционная ковариантность (инвариантность метрического дефекта при сдвиге). -/
theorem mulShiftN_trans_cov (n eps a b c : Nat) :
    mulShiftN n eps (a + c) (b + c) =
      (mulShiftN n eps a b + c * (a + b + c)) % n := by
  dsimp only [mulShiftN]
  rw [natAbsDiff_trans]
  have hmul : (a + c) * (b + c) + eps * natAbsDiff a b =
              (a * b + eps * natAbsDiff a b) + c * (a + b + c) := by
    rw [Nat.mul_add (a + c) b c, Nat.add_mul a c b, Nat.add_mul a c c]
    rw [Nat.mul_add c (a + b) c, Nat.mul_add c a b, Nat.mul_comm a c]
    omega
  rw [hmul, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- Закон 3а: Калибровочная инвариантность по модулю `n` (`ε + k*n ~ ε`). -/
theorem mulShiftN_eps_gauge (n eps k a b : Nat) :
    mulShiftN n (eps + k * n) a b = mulShiftN n eps a b := by
  dsimp only [mulShiftN]
  have hlin : a * b + (eps + k * n) * natAbsDiff a b =
              (a * b + eps * natAbsDiff a b) + (k * natAbsDiff a b) * n := by
    rw [Nat.add_mul, Nat.mul_assoc k n (natAbsDiff a b), Nat.mul_comm n (natAbsDiff a b), ← Nat.mul_assoc]
    omega
  rw [hlin, Nat.add_mod, Nat.mul_mod_left, Nat.add_zero, Nat.mod_mod]

/-- Закон 3б: Линейное расщепление по кванту сдвига `ε₁ + ε₂`. -/
theorem mulShiftN_eps_linear (n eps₁ eps₂ a b : Nat) :
    mulShiftN n (eps₁ + eps₂) a b =
      (mulShiftN n eps₁ a b + eps₂ * natAbsDiff a b) % n := by
  dsimp only [mulShiftN]
  have hlin : a * b + (eps₁ + eps₂) * natAbsDiff a b =
              (a * b + eps₁ * natAbsDiff a b) + eps₂ * natAbsDiff a b := by
    rw [Nat.add_mul]; omega
  rw [hlin, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

end ChronogenesisKernel.M01.MultLaws

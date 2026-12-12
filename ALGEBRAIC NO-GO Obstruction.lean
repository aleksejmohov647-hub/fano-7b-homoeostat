/-!
================================================================================
MODULE 01_5: ALGEBRAIC NO-GO OBSTRUCTIONS ON QUOTIENT SHIFTED MAGMAS
File: ChronogenesisKernel_M01_5_NoGoObstructions.lean
Environment: Pure Lean 4 (`Init` only), zero external dependencies, zero `sorry`.
================================================================================
-/

namespace ChronogenesisKernel.M01.NoGo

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

def mulShiftN (n eps a b : Nat) : Nat :=
  (a * b + eps * natAbsDiff a b) % n

def quotMulShift (n : Nat) [NeZero n] (eps x y : QuotientZeroN n) : QuotientZeroN n :=
  let e := (QuotientZeroN.toFin n eps).val
  let a := (QuotientZeroN.toFin n x).val
  let b := (QuotientZeroN.toFin n y).val
  zElem n (mulShiftN n e a b)

theorem toFin_zElem_val (n : Nat) [NeZero n] (k : Nat) :
    (QuotientZeroN.toFin n (zElem n k)).val = k % n := by
  change (genZero k).normN n = k % n
  exact normN_genZero n k

def IsAssociative {α : Type u} (op : α → α → α) : Prop :=
  ∀ x y z : α, op (op x y) z = op x (op y z)

def IsCancellative {α : Type u} (star : α → α → α) : Prop :=
  (∀ x y z : α, star x y = star x z → y = z) ∧
  (∀ x y z : α, star y x = star z x → y = z)

def IsInjective {α : Type u} {β : Type v} (f : α → β) : Prop :=
  ∀ x y : α, f x = f y → x = y

/-- **Теорема 1 (Разрушение поглотителя и единицы при `n ≥ 5`, `ε = 2`)**. -/
theorem quotient_zero_and_unit_obstruction (n : Nat) [NeZero n] (hn : 5 ≤ n) :
    quotMulShift n (zElem n 2) (zElem n 1) (pureZero n) ≠ pureZero n ∧
    quotMulShift n (zElem n 2) (zElem n 2) (zElem n 1) ≠ zElem n 2 := by
  constructor
  · intro h
    have hv := congrArg (fun q => (QuotientZeroN.toFin n q).val) h
    dsimp only [quotMulShift, pureZero] at hv
    rw [toFin_zElem_val, toFin_zElem_val, toFin_zElem_val, toFin_zElem_val] at hv
    have h0 : (0 : Nat) % n = 0 := Nat.zero_mod n
    have h1 : (1 : Nat) % n = 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : (2 : Nat) % n = 2 := Nat.mod_eq_of_lt (by omega)
    rw [h0, h1, h2] at hv
    dsimp only [mulShiftN, natAbsDiff] at hv
    simp only [Nat.mul_zero, Nat.zero_add, Nat.sub_zero, Nat.mul_one, h2] at hv
    omega
  · intro h
    have hv := congrArg (fun q => (QuotientZeroN.toFin n q).val) h
    dsimp only [quotMulShift] at hv
    rw [toFin_zElem_val, toFin_zElem_val, toFin_zElem_val] at hv
    have h1 : (1 : Nat) % n = 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : (2 : Nat) % n = 2 := Nat.mod_eq_of_lt (by omega)
    have h4 : (4 : Nat) % n = 4 := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2] at hv
    dsimp only [mulShiftN, natAbsDiff] at hv
    have hcalc : 2 * 1 + 2 * ((2 - 1) + (1 - 2)) = 4 := rfl
    rw [hcalc, h4] at hv
    omega

/-- **Теорема 2 (Запрет глобальной изотопии в сократимую структуру при `n ≥ 5`, `ε = 2`)**. -/
theorem quotient_no_cancellative_isotopy (n : Nat) [NeZero n] (hn : 5 ≤ n) :
    ¬ ∃ (α : Type u) (star : α → α → α) (f g h : QuotientZeroN n → α),
        IsCancellative star ∧ IsInjective h ∧
        ∀ x y : QuotientZeroN n, h (quotMulShift n (zElem n 2) x y) = star (f x) (g y) := by
  rintro ⟨α, star, f, g, h, ⟨hcancelL, _⟩, hinj, hiso⟩
  have h20 : quotMulShift n (zElem n 2) (zElem n 2) (pureZero n) = zElem n 4 := by
    apply Quotient.sound; apply Fin.ext
    dsimp only [quotMulShift, pureZero]
    rw [toFin_zElem_val, toFin_zElem_val, normN_genZero, normN_genZero]
    have h0 : (0 : Nat) % n = 0 := Nat.zero_mod n
    have h2 : (2 : Nat) % n = 2 := Nat.mod_eq_of_lt (by omega)
    rw [h0, h2]; dsimp only [mulShiftN, natAbsDiff]; simp
  have h22 : quotMulShift n (zElem n 2) (zElem n 2) (zElem n 2) = zElem n 4 := by
    apply Quotient.sound; apply Fin.ext
    dsimp only [quotMulShift]
    rw [toFin_zElem_val, normN_genZero, normN_genZero]
    have h2 : (2 : Nat) % n = 2 := Nat.mod_eq_of_lt (by omega)
    rw [h2]; dsimp only [mulShiftN, natAbsDiff]; simp
  have eq_g : star (f (zElem n 2)) (g (pureZero n)) = star (f (zElem n 2)) (g (zElem n 2)) := by
    rw [← hiso (zElem n 2) (pureZero n), ← hiso (zElem n 2) (zElem n 2), h20, h22]
  have hg02 : g (pureZero n) = g (zElem n 2) :=
    hcancelL (f (zElem n 2)) (g (pureZero n)) (g (zElem n 2)) eq_g
  have h00 : quotMulShift n (zElem n 2) (pureZero n) (pureZero n) = pureZero n := by
    apply Quotient.sound; apply Fin.ext
    dsimp only [quotMulShift, pureZero]
    rw [toFin_zElem_val, normN_genZero, normN_genZero]
    have h0 : (0 : Nat) % n = 0 := Nat.zero_mod n
    rw [h0]; dsimp only [mulShiftN, natAbsDiff]; simp
  have h02 : quotMulShift n (zElem n 2) (pureZero n) (zElem n 2) = zElem n 4 := by
    apply Quotient.sound; apply Fin.ext
    dsimp only [quotMulShift, pureZero]
    rw [toFin_zElem_val, toFin_zElem_val, normN_genZero, normN_genZero]
    have h0 : (0 : Nat) % n = 0 := Nat.zero_mod n
    have h2 : (2 : Nat) % n = 2 := Nat.mod_eq_of_lt (by omega)
    rw [h0, h2]; dsimp only [mulShiftN, natAbsDiff]; simp
  have eq_h : h (pureZero n) = h (zElem n 4) := by
    rw [← h00, ← h02, hiso (pureZero n) (pureZero n), hiso (pureZero n) (zElem n 2), hg02]
  have h0_eq_4 : pureZero n = zElem n 4 := hinj _ _ eq_h
  have hv := congrArg (fun q => (QuotientZeroN.toFin n q).val) h0_eq_4
  dsimp only [pureZero] at hv
  rw [toFin_zElem_val, toFin_zElem_val] at hv
  have h0 : (0 : Nat) % n = 0 := Nat.zero_mod n
  have h4 : (4 : Nat) % n = 4 := Nat.mod_eq_of_lt (by omega)
  rw [h0, h4] at hv
  omega

/-- **Теорема 3 (Запрет инъективного вложения в полугруппу для Фано `n = 7` и цикла `n = 12`)**. -/
theorem fano7_and_phase12_no_semigroup_embedding :
    (¬ ∃ (α : Type u) (star : α → α → α) (iota : QuotientZeroN 7 → α),
        IsAssociative star ∧ IsInjective iota ∧
        ∀ x y : QuotientZeroN 7, iota (quotMulShift 7 (zElem 7 2) x y) = star (iota x) (iota y)) ∧
    (¬ ∃ (α : Type u) (star : α → α → α) (iota : QuotientZeroN 12 → α),
        IsAssociative star ∧ IsInjective iota ∧
        ∀ x y : QuotientZeroN 12, iota (quotMulShift 12 (zElem 12 2) x y) = star (iota x) (iota y)) := by
  constructor
  · rintro ⟨α, star, iota, hassoc, hinj, hhom⟩
    have heq : iota (quotMulShift 7 (zElem 7 2) (quotMulShift 7 (zElem 7 2) (zElem 7 2) (zElem 7 3)) (zElem 7 4)) =
               iota (quotMulShift 7 (zElem 7 2) (zElem 7 2) (quotMulShift 7 (zElem 7 2) (zElem 7 3) (zElem 7 4))) := by
      rw [hhom, hhom, hassoc, ← hhom, ← hhom]
    have hna := hinj _ _ heq
    have hv := congrArg (QuotientZeroN.toFin 7) hna
    revert hv; decide
  · rintro ⟨α, star, iota, hassoc, hinj, hhom⟩
    have heq : iota (quotMulShift 12 (zElem 12 2) (quotMulShift 12 (zElem 12 2) (zElem 12 1) (zElem 12 2)) (zElem 12 3)) =
               iota (quotMulShift 12 (zElem 12 2) (zElem 12 1) (quotMulShift 12 (zElem 12 2) (zElem 12 2) (zElem 12 3))) := by
      rw [hhom, hhom, hassoc, ← hhom, ← hhom]
    have hna := hinj _ _ heq
    have hv := congrArg (QuotientZeroN.toFin 12) hna
    revert hv; decide

/-- **Теорема 4 (Сводный No-Go сертификат для Фано `n = 7` и цикла `n = 12`)**. -/
theorem fano7_and_phase12_no_isotopy :
    (¬ ∃ (α : Type u) (star : α → α → α) (f g h : QuotientZeroN 7 → α),
        IsCancellative star ∧ IsInjective h ∧
        ∀ x y : QuotientZeroN 7, h (quotMulShift 7 (zElem 7 2) x y) = star (f x) (g y)) ∧
    (¬ ∃ (α : Type u) (star : α → α → α) (f g h : QuotientZeroN 12 → α),
        IsCancellative star ∧ IsInjective h ∧
        ∀ x y : QuotientZeroN 12, h (quotMulShift 12 (zElem 12 2) x y) = star (f x) (g y)) :=
  ⟨quotient_no_cancellative_isotopy 7 (by omega),
   quotient_no_cancellative_isotopy 12 (by omega)⟩

end ChronogenesisKernel.M01.NoGo

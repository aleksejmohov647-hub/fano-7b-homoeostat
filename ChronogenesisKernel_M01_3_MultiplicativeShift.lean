namespace ChronogenesisKernel.M01.MultShift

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

def natAbsDiff (a b : Nat) : Nat := (a - b) + (b - a)

theorem natAbsDiff_self (a : Nat) : natAbsDiff a a = 0 := by
  unfold natAbsDiff; omega

theorem natAbsDiff_comm (a b : Nat) : natAbsDiff a b = natAbsDiff b a := by
  unfold natAbsDiff; exact Nat.add_comm _ _

def mulShiftN (n eps a b : Nat) : Nat :=
  (a * b + eps * natAbsDiff a b) % n

def quotMulShift (n : Nat) [NeZero n] (eps x y : QuotientZeroN n) : QuotientZeroN n :=
  let e := (QuotientZeroN.toFin n eps).val
  let a := (QuotientZeroN.toFin n x).val
  let b := (QuotientZeroN.toFin n y).val
  zElem n (mulShiftN n e a b)

def quotSquare (n : Nat) [NeZero n] (x : QuotientZeroN n) : QuotientZeroN n :=
  quotMulShift n (pureZero n) x x

theorem toFin_quotMulShift (n : Nat) [NeZero n] (eps x y : QuotientZeroN n) :
    (QuotientZeroN.toFin n (quotMulShift n eps x y)).val =
      mulShiftN n (QuotientZeroN.toFin n eps).val
                  (QuotientZeroN.toFin n x).val
                  (QuotientZeroN.toFin n y).val := by
  dsimp only [quotMulShift]
  change (genZero (mulShiftN n _ _ _)).normN n = mulShiftN n _ _ _
  rw [normN_genZero]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n)))

theorem quotMulShift_comm (n : Nat) [NeZero n] (eps x y : QuotientZeroN n) :
    quotMulShift n eps x y = quotMulShift n eps y x := by
  dsimp only [quotMulShift, mulShiftN]
  rw [Nat.mul_comm (QuotientZeroN.toFin n x).val, natAbsDiff_comm]

theorem quotMulShift_diag_eq_square (n : Nat) [NeZero n] (eps x : QuotientZeroN n) :
    quotMulShift n eps x x = quotSquare n x := by
  dsimp only [quotSquare, quotMulShift, mulShiftN]
  simp only [natAbsDiff_self, Nat.mul_zero, Nat.add_zero]

theorem quotMulShift_pureZero_diag (n : Nat) [NeZero n] (eps : QuotientZeroN n) :
    quotMulShift n eps (pureZero n) (pureZero n) = pureZero n := by
  rw [quotMulShift_diag_eq_square]
  dsimp only [quotSquare, quotMulShift, mulShiftN, natAbsDiff, pureZero]
  have h0 : (QuotientZeroN.toFin n (zElem n 0)).val = 0 := rfl
  rw [h0]
  rfl

theorem quotMulShift_pureZero_left (n : Nat) [NeZero n] (eps x : QuotientZeroN n) :
    quotMulShift n eps (pureZero n) x =
      zElem n ((QuotientZeroN.toFin n eps).val * (QuotientZeroN.toFin n x).val) := by
  apply Quotient.sound
  apply Fin.ext
  have h0 : (QuotientZeroN.toFin n (pureZero n)).val = 0 := rfl
  change (genZero (mulShiftN n (QuotientZeroN.toFin n eps).val
    (QuotientZeroN.toFin n (pureZero n)).val (QuotientZeroN.toFin n x).val)).normN n =
    (genZero ((QuotientZeroN.toFin n eps).val * (QuotientZeroN.toFin n x).val)).normN n
  rw [h0, normN_genZero, normN_genZero]
  dsimp only [mulShiftN, natAbsDiff]
  simp only [Nat.zero_mul, Nat.zero_add, Nat.zero_sub, Nat.sub_zero, Nat.mod_mod]

theorem quotMulShift_one_affine (n : Nat) [NeZero n] (eps : QuotientZeroN n)
    (x : Fin n) (hx : 1 ≤ x.val) :
    quotMulShift n eps (zElem n 1) (zElem n x.val) =
      zElem n (((QuotientZeroN.toFin n eps).val + 1) * x.val -
               (QuotientZeroN.toFin n eps).val) := by
  apply Quotient.sound
  apply Fin.ext
  change (genZero (mulShiftN n (QuotientZeroN.toFin n eps).val
    (QuotientZeroN.toFin n (zElem n 1)).val (QuotientZeroN.toFin n (zElem n x.val)).val)).normN n =
    (genZero (((QuotientZeroN.toFin n eps).val + 1) * x.val - (QuotientZeroN.toFin n eps).val)).normN n
  have h1 : (QuotientZeroN.toFin n (zElem n 1)).val = 1 % n := by
    change (genZero 1).normN n = 1 % n; rw [normN_genZero]
  have hx' : (QuotientZeroN.toFin n (zElem n x.val)).val = x.val :=
    congrArg Fin.val (zElem_toFin n x)
  by_cases hn1 : n = 1
  · subst hn1; rw [normN_genZero, normN_genZero, Nat.mod_one, Nat.mod_one]
  · have h1m : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, h1m, hx', normN_genZero, normN_genZero]
    dsimp only [mulShiftN, natAbsDiff]
    have hdiff : (1 - x.val) + (x.val - 1) = x.val - 1 := by omega
    rw [hdiff, Nat.one_mul, Nat.mod_mod]
    congr 1
    generalize (QuotientZeroN.toFin n eps).val = e
    have hmul : (e + 1) * x.val = e * x.val + x.val := by rw [Nat.add_mul, Nat.one_mul]
    have he_le : e ≤ e * x.val := Nat.le_mul_of_pos_right e (by omega)
    rw [hmul, Nat.mul_sub]; omega

theorem nonassociativity_fano7 :
    quotMulShift 7 (zElem 7 2) (quotMulShift 7 (zElem 7 2) (zElem 7 2) (zElem 7 3)) (zElem 7 4) ≠
    quotMulShift 7 (zElem 7 2) (zElem 7 2) (quotMulShift 7 (zElem 7 2) (zElem 7 3) (zElem 7 4)) := by
  intro h; have hv := congrArg (QuotientZeroN.toFin 7) h; revert hv; decide

theorem nonassociativity_phase12 :
    quotMulShift 12 (zElem 12 2) (quotMulShift 12 (zElem 12 2) (zElem 12 1) (zElem 12 2)) (zElem 12 3) ≠
    quotMulShift 12 (zElem 12 2) (zElem 12 1) (quotMulShift 12 (zElem 12 2) (zElem 12 2) (zElem 12 3)) := by
  intro h; have hv := congrArg (QuotientZeroN.toFin 12) h; revert hv; decide

end ChronogenesisKernel.M01.MultShift

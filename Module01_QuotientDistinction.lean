namespace ChronogenesisKernel.M01

inductive FormN : Type
  | zero : FormN
  | step : FormN → FormN
  | add  : FormN → FormN → FormN
  deriving DecidableEq

def iterStep : Nat → FormN → FormN
  | 0, f => f
  | k + 1, f => .step (iterStep k f)

inductive FormEqN (n : Nat) : FormN → FormN → Prop
  | refl (f : FormN) : FormEqN n f f
  | symm {f g : FormN} : FormEqN n f g → FormEqN n g f
  | trans {f g h : FormN} : FormEqN n f g → FormEqN n g h → FormEqN n f h
  | cycle (f : FormN) : FormEqN n (iterStep n f) f
  | add_zero (f : FormN) : FormEqN n (.add f .zero) f
  | add_step (f g : FormN) : FormEqN n (.add f (.step g)) (.step (.add f g))
  | add_comm (f g : FormN) : FormEqN n (.add f g) (.add g f)
  | add_assoc (f g h : FormN) : FormEqN n (.add (.add f g) h) (.add f (.add g h))
  | step_cong {f g : FormN} : FormEqN n f g → FormEqN n (.step f) (.step g)
  | add_cong {f₁ f₂ g₁ g₂ : FormN} :
      FormEqN n f₁ f₂ → FormEqN n g₁ g₂ → FormEqN n (.add f₁ g₁) (.add f₂ g₂)

def formNSetoid (n : Nat) : Setoid FormN where
  r := FormEqN n
  iseqv := ⟨FormEqN.refl, FormEqN.symm, FormEqN.trans⟩

abbrev QuotientN (n : Nat) := Quotient (formNSetoid n)

def FormN.evalN (n : Nat) [NeZero n] : FormN → Fin n
  | .zero => ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  | .step f =>
      ⟨((f.evalN n).val + 1) % n,
        Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩
  | .add f g =>
      ⟨((f.evalN n).val + (g.evalN n).val) % n,
        Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

theorem evalN_iterStep (n : Nat) [NeZero n] (k : Nat) (f : FormN) :
    ((iterStep k f).evalN n).val = ((f.evalN n).val + k) % n := by
  induction k with
  | zero =>
    simp [iterStep]
    exact (Nat.mod_eq_of_lt (f.evalN n).isLt).symm
  | succ k ih =>
    simp [iterStep, FormN.evalN, ih, Nat.add_mod, Nat.add_assoc]

theorem formEqN_sound (n : Nat) [NeZero n] {f g : FormN} (h : FormEqN n f g) :
    f.evalN n = g.evalN n := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cycle f =>
    apply Fin.ext
    rw [evalN_iterStep]
    simp [Nat.add_mod, Nat.mod_self, Nat.mod_eq_of_lt (f.evalN n).isLt]
  | add_zero f =>
    apply Fin.ext
    simp [FormN.evalN, Nat.mod_eq_of_lt (f.evalN n).isLt]
  | add_step f g =>
    apply Fin.ext
    simp [FormN.evalN, Nat.add_mod, Nat.add_assoc]
  | add_comm f g =>
    apply Fin.ext
    simp [FormN.evalN, Nat.add_comm]
  | add_assoc f g h =>
    apply Fin.ext
    simp [FormN.evalN, Nat.add_mod, Nat.add_assoc]
  | step_cong _ ih =>
    apply Fin.ext
    simp [FormN.evalN, ih]
  | add_cong _ _ ih1 ih2 =>
    apply Fin.ext
    simp [FormN.evalN, ih1, ih2]

def QuotientN.toFin (n : Nat) [NeZero n] : QuotientN n → Fin n :=
  Quotient.lift (FormN.evalN n) (fun _ _ h => formEqN_sound n h)

def FormN.nf (n : Nat) [NeZero n] (f : FormN) : FormN :=
  iterStep (f.evalN n).val .zero

theorem iterStep_add_zero (n : Nat) (k : Nat) (f : FormN) :
    FormEqN n (.add f (iterStep k .zero)) (iterStep k f) := by
  induction k with
  | zero => exact FormEqN.add_zero f
  | succ k ih =>
    exact FormEqN.trans (FormEqN.add_step f (iterStep k .zero)) (FormEqN.step_cong ih)

theorem iterStep_iterStep (a b : Nat) (f : FormN) :
    iterStep a (iterStep b f) = iterStep (a + b) f := by
  induction a with
  | zero => simp [iterStep]
  | succ a ih =>
    simp [iterStep, ih, Nat.succ_add]

theorem iterStep_mod (n : Nat) [NeZero n] (k : Nat) (f : FormN) :
    FormEqN n (iterStep k f) (iterStep (k % n) f) := by
  have hdiv : k = n * (k / n) + k % n := (Nat.div_add_mod k n).symm
  rw [hdiv]
  generalize k / n = q
  generalize k % n = r
  induction q with
  | zero => simp; exact FormEqN.refl _
  | succ q ih =>
    have hstep : n * (q + 1) + r = n + (n * q + r) := by omega
    rw [hstep, ← iterStep_iterStep, Nat.add_mod_left]
    exact FormEqN.trans (FormEqN.cycle (iterStep (n * q + r) f)) ih

theorem formN_nf_sound (n : Nat) [NeZero n] : ∀ f : FormN, FormEqN n f (FormN.nf n f)
  | .zero => FormEqN.refl .zero
  | .step f => by
    have ih := formN_nf_sound n f
    have h1 : FormEqN n (.step f) (.step (iterStep (f.evalN n).val .zero)) :=
      FormEqN.step_cong ih
    have h2 : iterStep ((f.evalN n).val + 1) .zero = .step (iterStep (f.evalN n).val .zero) := rfl
    dsimp [FormN.nf, FormN.evalN]
    rw [← h2] at h1
    exact FormEqN.trans h1 (iterStep_mod n ((f.evalN n).val + 1) .zero)
  | .add f g => by
    have ihf := formN_nf_sound n f
    have ihg := formN_nf_sound n g
    have h1 : FormEqN n (.add f g) (.add (iterStep (f.evalN n).val .zero) (iterStep (g.evalN n).val .zero)) :=
      FormEqN.add_cong ihf ihg
    have h2 : FormEqN n
        (.add (iterStep (f.evalN n).val .zero) (iterStep (g.evalN n).val .zero))
        (iterStep (g.evalN n).val (iterStep (f.evalN n).val .zero)) :=
      iterStep_add_zero n (g.evalN n).val (iterStep (f.evalN n).val .zero)
    rw [iterStep_iterStep, Nat.add_comm] at h2
    dsimp [FormN.nf, FormN.evalN]
    exact FormEqN.trans (FormEqN.trans h1 h2) (iterStep_mod n ((f.evalN n).val + (g.evalN n).val) .zero)

def qElem (n : Nat) (k : Nat) : QuotientN n :=
  Quotient.mk (formNSetoid n) (iterStep k .zero)

theorem qElem_toFin (n : Nat) [NeZero n] (k : Fin n) :
    (qElem n k.val).toFin n = k := by
  apply Fin.ext
  change ((iterStep k.val .zero).evalN n).val = k.val
  rw [evalN_iterStep]
  simp [FormN.evalN, Nat.mod_eq_of_lt k.isLt]

theorem quotientN_classification (n : Nat) [NeZero n] :
    (∀ i j : Fin n, qElem n i.val = qElem n j.val → i = j) ∧
    (∀ x : QuotientN n, ∃ k : Fin n, x = qElem n k.val) := by
  refine ⟨?_, ?_⟩
  · intro i j h
    have hf := congrArg (QuotientN.toFin n) h
    rw [qElem_toFin, qElem_toFin] at hf
    exact hf
  · refine @Quotient.ind FormN (formNSetoid n) (fun x => ∃ k : Fin n, x = qElem n k.val) ?_
    intro f
    refine ⟨f.evalN n, ?_⟩
    exact @Quotient.sound FormN (formNSetoid n) f (FormN.nf n f) (formN_nf_sound n f)

theorem quotientN_eq_iff (n : Nat) [NeZero n] (x y : QuotientN n) :
    x = y ↔ x.toFin n = y.toFin n := by
  constructor
  · intro h; rw [h]
  · intro hf
    rcases (quotientN_classification n).2 x with ⟨kx, rfl⟩
    rcases (quotientN_classification n).2 y with ⟨ky, rfl⟩
    rw [qElem_toFin, qElem_toFin] at hf
    rw [hf]

instance (n : Nat) [NeZero n] : DecidableEq (QuotientN n) := fun x y =>
  if h : x.toFin n = y.toFin n then
    isTrue ((quotientN_eq_iff n x y).mpr h)
  else
    isFalse (fun heq => h ((quotientN_eq_iff n x y).mp heq))

theorem block01_master (n : Nat) [NeZero n] :
    (∀ i j : Fin n, qElem n i.val = qElem n j.val → i = j) ∧
    (∀ x : QuotientN n, ∃ k : Fin n, x = qElem n k.val) ∧
    (∀ f g : FormN, FormEqN n f g ↔ f.evalN n = g.evalN n) := by
  refine ⟨(quotientN_classification n).1, (quotientN_classification n).2, fun f g => ⟨formEqN_sound n, fun heval => ?_⟩⟩
  have hq : (Quotient.mk (formNSetoid n) f : QuotientN n) = Quotient.mk (formNSetoid n) g :=
    (quotientN_eq_iff n _ _).mpr heval
  exact @Quotient.exact FormN (formNSetoid n) f g hq

def quotient2ToBool (x : QuotientN 2) : Bool :=
  (x.toFin 2).val == 1

def boolToQuotient2 : Bool → QuotientN 2
  | false => qElem 2 0
  | true  => qElem 2 1

theorem bool_limit_equiv :
    (∀ b : Bool, quotient2ToBool (boolToQuotient2 b) = b) ∧
    (∀ x : QuotientN 2, boolToQuotient2 (quotient2ToBool x) = x) := by
  refine ⟨?_, ?_⟩
  · intro b
    cases b
    · have h0 : (qElem 2 0).toFin 2 = ⟨0, by decide⟩ := qElem_toFin 2 ⟨0, by decide⟩
      simp [boolToQuotient2, quotient2ToBool, h0]
    · have h1 : (qElem 2 1).toFin 2 = ⟨1, by decide⟩ := qElem_toFin 2 ⟨1, by decide⟩
      simp [boolToQuotient2, quotient2ToBool, h1]
  · intro x
    rcases (quotientN_classification 2).2 x with ⟨⟨k, hk⟩, rfl⟩
    match k, hk with
    | 0, _ =>
      have h0 : (qElem 2 0).toFin 2 = ⟨0, by decide⟩ := qElem_toFin 2 ⟨0, by decide⟩
      simp [quotient2ToBool, boolToQuotient2, h0]
    | 1, _ =>
      have h1 : (qElem 2 1).toFin 2 = ⟨1, by decide⟩ := qElem_toFin 2 ⟨1, by decide⟩
      simp [quotient2ToBool, boolToQuotient2, h1]

def isMarked (n : Nat) [NeZero n] (x : QuotientN n) : Bool :=
  (x.toFin n).val != 0

theorem isMarked_vacuum_dichotomy (n : Nat) [NeZero n] (x : QuotientN n) :
    isMarked n x = false ↔ x = qElem n 0 := by
  constructor
  · intro h
    have hv : (x.toFin n).val = 0 := by
      simpa [isMarked] using h
    apply (quotientN_eq_iff n x (qElem n 0)).mpr
    apply Fin.ext
    rw [hv]
    have h0 : (qElem n 0).toFin n = ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ :=
      qElem_toFin n ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    exact congrArg Fin.val h0.symm
  · intro hx
    rw [hx]
    have h0 : (qElem n 0).toFin n = ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ :=
      qElem_toFin n ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    simp [isMarked, h0]

end ChronogenesisKernel.M01

namespace ChronogenesisKernel.M01

inductive ZeroForm | zero | dist (f g : ZeroForm) deriving DecidableEq

def genZero : Nat → ZeroForm
  | 0 => .zero
  | k + 1 => .dist (genZero k) .zero

inductive ZeroEqN (n : Nat) : ZeroForm → ZeroForm → Prop
  | refl (f) : ZeroEqN n f f
  | symm {f g} : ZeroEqN n f g → ZeroEqN n g f
  | trans {f g h} : ZeroEqN n f g → ZeroEqN n g h → ZeroEqN n f h
  | cycle : ZeroEqN n (genZero n) .zero
  | left_zero_succ (k : Nat) : ZeroEqN n (.dist .zero (genZero (k + 1))) (genZero (k + 1))
  | right_step (a b : Nat) :
      ZeroEqN n (.dist (genZero a) (genZero (b + 1))) (.dist (.dist (genZero a) (genZero b)) .zero)
  | dist_cong {f₁ f₂ g₁ g₂} :
      ZeroEqN n f₁ f₂ → ZeroEqN n g₁ g₂ → ZeroEqN n (.dist f₁ g₁) (.dist f₂ g₂)

def zeroSetoid (n : Nat) : Setoid ZeroForm := ⟨ZeroEqN n, ⟨ZeroEqN.refl, ZeroEqN.symm, ZeroEqN.trans⟩⟩
abbrev QuotientZeroN (n : Nat) := Quotient (zeroSetoid n)

def ZeroForm.evalN (n : Nat) [NeZero n] : ZeroForm → Fin n
  | .zero => ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  | .dist f g =>
      let x := (f.evalN n).val
      let y := (g.evalN n).val
      let v := if x == 0 then (if y == 0 then 1 else y) else (x + y) % n
      ⟨v % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

theorem evalN_genZero (n : Nat) [NeZero n] (k : Nat) :
    ((genZero k).evalN n).val = k % n := by
  induction k with
  | zero => simp [genZero, ZeroForm.evalN]
  | succ k ih =>
    simp [genZero, ZeroForm.evalN, ih]
    by_cases hk : k % n = 0 <;> simp [hk, Nat.add_mod]
theorem zeroEqN_sound (n : Nat) [NeZero n] {f g : ZeroForm} (h : ZeroEqN n f g) :
    f.evalN n = g.evalN n := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cycle => apply Fin.ext; rw [evalN_genZero]; simp [ZeroForm.evalN]
  | left_zero_succ k =>
    apply Fin.ext; simp [ZeroForm.evalN, evalN_genZero]
    by_cases hk : (k + 1) % n = 0 <;> simp [hk, Nat.mod_mod]
  | right_step a b =>
    apply Fin.ext; simp [ZeroForm.evalN, evalN_genZero]
    by_cases ha : a % n = 0
    · simp [ha]
      by_cases hb : b % n = 0
      · have h1 : (b + 1) % n = 1 % n := by rw [Nat.add_mod, hb, Nat.zero_add]
        simp [hb, h1, Nat.add_mod]
      · have h1 : (b + 1) % n = (b % n + 1) % n := by rw [Nat.add_mod]
        by_cases hb1 : (b + 1) % n = 0
        · simp [hb, hb1] at h1 ⊢; omega
        · simp [hb, hb1, h1, Nat.mod_mod]
    · simp [ha]
      by_cases hb : b % n = 0
      · have h1 : (b + 1) % n = 1 % n := by rw [Nat.add_mod, hb, Nat.zero_add]
        by_cases hb1 : (b + 1) % n = 0
        · simp [hb, hb1] at h1 ⊢
          have hn1 : n = 1 := by
            by_cases hn : n = 1
            · exact hn
            · have : 1 % n = 1 := Nat.mod_eq_of_lt (by have := Nat.pos_of_ne_zero (NeZero.ne n); omega)
              omega
          subst hn1; simp
        · simp [hb, hb1, h1, Nat.add_mod]
      · by_cases hb1 : (b + 1) % n = 0
        · simp [hb, hb1]
          have : (a % n + (b + 1) % n) % n = ((a % n + b % n) % n + 1) % n := by
            rw [← Nat.add_mod, Nat.add_assoc]; simp [Nat.add_mod]
          rw [hb1] at this; exact this
        · simp [hb, hb1]; rw [← Nat.add_mod, Nat.add_assoc]; simp [Nat.add_mod]
  | dist_cong _ _ ih1 ih2 => apply Fin.ext; simp [ZeroForm.evalN, ih1, ih2]

def QuotientZeroN.toFin (n : Nat) [NeZero n] : QuotientZeroN n → Fin n :=
  Quotient.lift (ZeroForm.evalN n) (fun _ _ h => zeroEqN_sound n h)

theorem genZero_add_n (n m : Nat) : ZeroEqN n (genZero (m + n)) (genZero m) := by
  induction m with
  | zero => simpa [genZero] using (ZeroEqN.cycle : ZeroEqN n (genZero n) .zero)
  | succ m ih =>
    have heq : m + 1 + n = (m + n) + 1 := by omega
    rw [heq]; exact ZeroEqN.dist_cong ih (ZeroEqN.refl .zero)

theorem genZero_mod (n : Nat) [NeZero n] (k : Nat) : ZeroEqN n (genZero k) (genZero (k % n)) := by
  have hdiv : k = n * (k / n) + k % n := (Nat.div_add_mod k n).symm
  rw [hdiv]; generalize k / n = q; generalize k % n = r
  induction q with
  | zero => simp; exact ZeroEqN.refl _
  | succ q ih =>
    have h1 : n * (q + 1) + r = (n * q + r) + n := by omega
    rw [h1, Nat.add_mod_right]; exact ZeroEqN.trans (genZero_add_n n (n * q + r)) ih

theorem dist_genZero_genZero (n : Nat) [NeZero n] (a b : Nat) :
    ZeroEqN n (.dist (genZero a) (genZero b)) (genZero (((ZeroForm.dist (genZero a) (genZero b)).evalN n).val)) := by
  have hcongr := ZeroEqN.dist_cong (genZero_mod n a) (genZero_mod n b)
  rw [congrArg Fin.val (zeroEqN_sound n hcongr)]
  refine ZeroEqN.trans hcongr ?_
  have ha_lt : a % n < n := Nat.mod_lt a (Nat.pos_of_ne_zero (NeZero.ne n))
  have hb_lt : b % n < n := Nat.mod_lt b (Nat.pos_of_ne_zero (NeZero.ne n))
  generalize a % n = ra at ha_lt ⊢
  generalize b % n = rb at hb_lt ⊢
  cases ra with
  | zero =>
    cases rb with
    | zero =>
      have hval : ((ZeroForm.dist (genZero 0) (genZero 0)).evalN n).val = 1 % n := by
        simp [genZero, ZeroForm.evalN]
      rw [hval]
      exact ZeroEqN.symm (genZero_mod n 1)
    | succ rb =>
      have hrb : (rb + 1) % n = rb + 1 := Nat.mod_eq_of_lt hb_lt
      have h0 : rb + 1 ≠ 0 := by omega
      have hval : ((ZeroForm.dist (genZero 0) (genZero (rb + 1))).evalN n).val = rb + 1 := by
        dsimp [ZeroForm.evalN]
        rw [evalN_genZero, evalN_genZero]
        simp [hrb, h0]
      rw [hval]
      exact ZeroEqN.left_zero_succ rb
  | succ ra =>
    induction rb with
    | zero =>
      have hra : (ra + 1) % n = ra + 1 := Nat.mod_eq_of_lt ha_lt
      have h0 : ra + 1 ≠ 0 := by omega
      have hval : ((ZeroForm.dist (genZero (ra + 1)) (genZero 0)).evalN n).val = ra + 1 := by
        dsimp [ZeroForm.evalN]
        rw [evalN_genZero, evalN_genZero]
        simp [hra, h0]
      rw [hval]
      exact ZeroEqN.refl _
    | succ rb ihb =>
      have hb_lt' : rb < n := by omega
      have hstep := ZeroEqN.right_step (ra + 1) rb
      have hval : ((ZeroForm.dist (genZero (ra + 1)) (genZero (rb + 1))).evalN n).val =
                  (((ZeroForm.dist (genZero (ra + 1)) (genZero rb)).evalN n).val + 1) % n := by
        have hs := congrArg Fin.val (zeroEqN_sound n hstep)
        dsimp [ZeroForm.evalN] at hs
        by_cases hz : ((ZeroForm.dist (genZero (ra + 1)) (genZero rb)).evalN n).val = 0
        · simp [hz] at hs ⊢; exact hs
        · simp [hz] at hs ⊢; exact hs
      rw [hval]; refine ZeroEqN.trans hstep ?_
      refine ZeroEqN.trans (ZeroEqN.dist_cong (ihb hb_lt') (ZeroEqN.refl .zero)) ?_
      exact genZero_mod n (((ZeroForm.dist (genZero (ra + 1)) (genZero rb)).evalN n).val + 1)

theorem zeroForm_nf_sound (n : Nat) [NeZero n] : ∀ f : ZeroForm, ZeroEqN n f (genZero (f.evalN n).val)
  | .zero => ZeroEqN.refl .zero
  | .dist f g => by
    have h1 := ZeroEqN.dist_cong (zeroForm_nf_sound n f) (zeroForm_nf_sound n g)
    rw [congrArg Fin.val (zeroEqN_sound n h1)]
    exact ZeroEqN.trans h1 (dist_genZero_genZero n (f.evalN n).val (g.evalN n).val)

def zElem (n k : Nat) : QuotientZeroN n := Quotient.mk (zeroSetoid n) (genZero k)
def pureZero (n : Nat) : QuotientZeroN n := zElem n 0

theorem zElem_toFin (n : Nat) [NeZero n] (k : Fin n) : (zElem n k.val).toFin n = k := by
  apply Fin.ext; change ((genZero k.val).evalN n).val = k.val
  rw [evalN_genZero, Nat.mod_eq_of_lt k.isLt]

theorem quotientZeroN_classification (n : Nat) [NeZero n] :
    (∀ i j : Fin n, zElem n i.val = zElem n j.val → i = j) ∧
    (∀ x : QuotientZeroN n, ∃ k : Fin n, x = zElem n k.val) := by
  refine ⟨fun i j h => ?_, @Quotient.ind ZeroForm (zeroSetoid n) _ fun f => ⟨f.evalN n, @Quotient.sound ZeroForm (zeroSetoid n) f _ (zeroForm_nf_sound n f)⟩⟩
  have hf := congrArg (QuotientZeroN.toFin n) h; rwa [zElem_toFin, zElem_toFin] at hf

theorem quotientZeroN_eq_iff (n : Nat) [NeZero n] (x y : QuotientZeroN n) : x = y ↔ x.toFin n = y.toFin n := by
  refine ⟨fun h => h ▸ rfl, fun hf => ?_⟩
  rcases (quotientZeroN_classification n).2 x with ⟨kx, rfl⟩
  rcases (quotientZeroN_classification n).2 y with ⟨ky, rfl⟩
  rw [zElem_toFin, zElem_toFin] at hf; rw [hf]

instance (n : Nat) [NeZero n] : DecidableEq (QuotientZeroN n) := fun x y =>
  if h : x.toFin n = y.toFin n then isTrue ((quotientZeroN_eq_iff n x y).mpr h) else isFalse (fun heq => h ((quotientZeroN_eq_iff n x y).mp heq))

def qDist (n : Nat) : QuotientZeroN n → QuotientZeroN n → QuotientZeroN n :=
  Quotient.lift₂ (fun f g => Quotient.mk (zeroSetoid n) (.dist f g))
    (fun _ _ _ _ h1 h2 => @Quotient.sound ZeroForm (zeroSetoid n) _ _ (ZeroEqN.dist_cong h1 h2))

theorem zero_generation_completeness (n : Nat) [NeZero n] :
    (∀ x : QuotientZeroN n, ∃ k : Fin n, x = Quotient.mk (zeroSetoid n) (genZero k.val)) ∧
    (∀ f g : ZeroForm, ZeroEqN n f g ↔ f.evalN n = g.evalN n) := by
  refine ⟨(quotientZeroN_classification n).2, fun f g => ⟨zeroEqN_sound n, fun heval => ?_⟩⟩
  have hq : (Quotient.mk (zeroSetoid n) f : QuotientZeroN n) = Quotient.mk (zeroSetoid n) g :=
    (quotientZeroN_eq_iff n _ _).mpr heval
  exact @Quotient.exact ZeroForm (zeroSetoid n) f g hq

theorem zero_tower_nonassociative (n : Nat) (hn : 3 ≤ n) :
    qDist n (qDist n (qDist n (pureZero n) (pureZero n)) (pureZero n)) (pureZero n) ≠
    qDist n (qDist n (pureZero n) (pureZero n)) (qDist n (pureZero n) (pureZero n)) := by
  haveI : NeZero n := ⟨by omega⟩
  intro heq
  have hval := congrArg (fun (x : QuotientZeroN n) => (x.toFin n).val) heq
  change ((ZeroForm.dist (.dist (.dist .zero .zero) .zero) .zero).evalN n).val =
         ((ZeroForm.dist (.dist .zero .zero) (.dist .zero .zero)).evalN n).val at hval
  have h1 : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
  have h2 : 2 % n = 2 := Nat.mod_eq_of_lt (by omega)
  simp only [ZeroForm.evalN] at hval
  simp [h1, h2] at hval

end ChronogenesisKernel.M01


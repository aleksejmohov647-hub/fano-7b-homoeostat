namespace ChronogenesisKernel.M01

/-- Свободная магма с одним образующим `zero` и бинарной операцией `dist`. -/
inductive ZeroForm
  | zero
  | dist (f g : ZeroForm)
  deriving DecidableEq, Repr

/-- Канонический k-й правый гребень (нормальная форма). -/
def genZero : Nat → ZeroForm
  | 0 => .zero
  | k + 1 => .dist (genZero k) .zero

/-- Деформированное сложение на остатках `0 .. n - 1`. -/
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

/-! ### Свойства операции `opN` -/

theorem opN_lt (n : Nat) [NeZero n] (x y : Nat) : opN n x y < n :=
  Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))

theorem opN_mod_left (n x y : Nat) : opN n (x % n) y = opN n x y := by
  simp [opN, Nat.mod_mod]

theorem opN_mod_right (n x y : Nat) : opN n x (y % n) = opN n x y := by
  simp [opN, Nat.mod_mod]

theorem opN_comm (n x y : Nat) : opN n x y = opN n y x := by
  simp only [opN, beq_iff_eq]
  by_cases hx : x % n = 0 <;> by_cases hy : y % n = 0
  · simp [hx, hy]
  · simp [hx, hy, Nat.mod_mod]
  · simp [hx, hy, Nat.mod_mod]
  · simp [hx, hy, Nat.add_comm]

theorem opN_zero_succ (n k : Nat) : opN n 0 (k + 1) = (k + 1) % n := by
  simp only [opN, Nat.zero_mod, beq_iff_eq, ↓reduceIte]
  by_cases hk : (k + 1) % n = 0
  · simp [hk]
  · simp [hk, Nat.mod_mod]

theorem opN_succ_zero (n k : Nat) : opN n (k + 1) 0 = (k + 1) % n := by
  rw [opN_comm, opN_zero_succ]

theorem opN_right_step (n : Nat) [NeZero n] (a b : Nat) :
    opN n a (b + 1) = opN n (opN n a b) 0 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  simp only [opN, Nat.zero_mod, beq_iff_eq, ↓reduceIte]
  by_cases ha : a % n = 0
  · simp only [ha, ↓reduceIte]
    by_cases hb : b % n = 0
    · have hb1 : (b + 1) % n = 1 % n := by rw [Nat.add_mod, hb, Nat.zero_add]
      by_cases hn1 : n = 1
      · subst hn1; simp
      · have h1n : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
        simp [hb, hb1, h1n, Nat.mod_mod]
    · have hb1 : (b + 1) % n = (b % n + 1) % n := by rw [Nat.add_mod]
      by_cases hb1_zero : (b + 1) % n = 0
      · simp [hb, hb1_zero, Nat.mod_mod]
      · simp [hb, hb1_zero, hb1, Nat.mod_mod]
  · simp only [ha, ↓reduceIte]
    by_cases hb : b % n = 0
    · have hb1 : (b + 1) % n = 1 % n := by rw [Nat.add_mod, hb, Nat.zero_add]
      by_cases hn1 : n = 1
      · subst hn1; simp
      · have h1n : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
        by_cases ha1 : (a % n + 1) % n = 0
        · simp [hb, hb1, h1n, ha1]
        · simp [hb, hb1, h1n, ha1, Nat.mod_mod]
    · have hsum : (a % n + (b + 1) % n) % n = ((a % n + b % n) % n + 1) % n := by
        rw [← Nat.add_mod, Nat.add_assoc]; simp [Nat.add_mod]
      by_cases hs0 : (a % n + b % n) % n = 0
      · have hs1 : ((a % n + b % n) % n + 1) % n = 1 % n := by rw [hs0, Nat.zero_add]
        simp [hb, hs0, hsum, hs1]
      · simp [hb, hs0, hsum, Nat.mod_mod]

theorem normN_genZero (n : Nat) [NeZero n] (k : Nat) :
    (genZero k).normN n = k % n := by
  induction k with
  | zero => simp [genZero, ZeroForm.normN]
  | succ k ih =>
    simp only [genZero, ZeroForm.normN, ih]
    rw [opN_mod_left, opN_succ_zero]

/-! ### Аксиоматика конгруэнции на свободной магме -/

inductive ZeroEqN (n : Nat) : ZeroForm → ZeroForm → Prop
  | refl (f) : ZeroEqN n f f
  | symm {f g} : ZeroEqN n f g → ZeroEqN n g f
  | trans {f g h} : ZeroEqN n f g → ZeroEqN n g h → ZeroEqN n f h
  | cycle : ZeroEqN n (genZero n) .zero
  | left_zero_succ (k : Nat) :
      ZeroEqN n (.dist .zero (genZero (k + 1))) (genZero (k + 1))
  | right_step (a b : Nat) :
      ZeroEqN n (.dist (genZero a) (genZero (b + 1))) (.dist (.dist (genZero a) (genZero b)) .zero)
  | dist_cong {f₁ f₂ g₁ g₂} :
      ZeroEqN n f₁ f₂ → ZeroEqN n g₁ g₂ → ZeroEqN n (.dist f₁ g₁) (.dist f₂ g₂)

def zeroSetoid (n : Nat) : Setoid ZeroForm :=
  ⟨ZeroEqN n, ⟨ZeroEqN.refl, ZeroEqN.symm, ZeroEqN.trans⟩⟩

abbrev QuotientZeroN (n : Nat) := Quotient (zeroSetoid n)

/-! ### Непротиворечивость (Soundness) -/

theorem zeroEqN_norm_sound (n : Nat) [NeZero n] {f g : ZeroForm} (h : ZeroEqN n f g) :
    f.normN n = g.normN n := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cycle => simp [ZeroForm.normN, normN_genZero]
  | left_zero_succ k =>
    simp only [ZeroForm.normN, normN_genZero]
    rw [opN_mod_right, opN_zero_succ]
  | right_step a b =>
    simp only [ZeroForm.normN, normN_genZero]
    rw [opN_mod_left, opN_mod_right, opN_mod_left, opN_mod_right, opN_right_step]
  | dist_cong _ _ ih1 ih2 => simp [ZeroForm.normN, ih1, ih2]

theorem zeroEqN_sound (n : Nat) [NeZero n] {f g : ZeroForm} (h : ZeroEqN n f g) :
    f.evalN n = g.evalN n :=
  Fin.ext (zeroEqN_norm_sound n h)

/-! ### Синтаксическая нормализация и полнота (Completeness) -/

theorem genZero_add_n (n m : Nat) : ZeroEqN n (genZero (m + n)) (genZero m) := by
  induction m with
  | zero => simpa [genZero] using (ZeroEqN.cycle : ZeroEqN n (genZero n) .zero)
  | succ m ih =>
    have heq : m + 1 + n = (m + n) + 1 := by omega
    rw [heq]
    exact ZeroEqN.dist_cong ih (ZeroEqN.refl .zero)

theorem genZero_mod (n : Nat) [NeZero n] (k : Nat) :
    ZeroEqN n (genZero k) (genZero (k % n)) := by
  have hdiv : k = n * (k / n) + k % n := (Nat.div_add_mod k n).symm
  rw [hdiv]
  generalize k / n = q
  generalize k % n = r
  induction q with
  | zero => simp; exact ZeroEqN.refl _
  | succ q ih =>
    have h1 : n * (q + 1) + r = (n * q + r) + n := by omega
    rw [h1, Nat.add_mod_right]
    exact ZeroEqN.trans (genZero_add_n n (n * q + r)) ih

theorem dist_genZero_genZero (n : Nat) [NeZero n] (a b : Nat) :
    ZeroEqN n (.dist (genZero a) (genZero b)) (genZero (opN n a b)) := by
  have hcongr := ZeroEqN.dist_cong (genZero_mod n a) (genZero_mod n b)
  refine ZeroEqN.trans hcongr ?_
  rw [← opN_mod_left n a b, ← opN_mod_right n (a % n) b]
  have ha_lt : a % n < n := Nat.mod_lt a (Nat.pos_of_ne_zero (NeZero.ne n))
  have hb_lt : b % n < n := Nat.mod_lt b (Nat.pos_of_ne_zero (NeZero.ne n))
  generalize a % n = ra at ha_lt ⊢
  generalize b % n = rb at hb_lt ⊢
  cases ra with
  | zero =>
    cases rb with
    | zero =>
      have hop : opN n 0 0 = 1 % n := by simp [opN]
      rw [hop]
      exact ZeroEqN.symm (genZero_mod n 1)
    | succ rb =>
      rw [opN_zero_succ, Nat.mod_eq_of_lt hb_lt]
      exact ZeroEqN.left_zero_succ rb
  | succ ra =>
    induction rb with
    | zero =>
      rw [opN_succ_zero, Nat.mod_eq_of_lt ha_lt]
      exact ZeroEqN.refl _
    | succ rb ihb =>
      have hb_lt' : rb < n := by omega
      have hstep := ZeroEqN.right_step (ra + 1) rb
      have hop : opN n (ra + 1) (rb + 1) = opN n (opN n (ra + 1) rb) 0 :=
        opN_right_step n (ra + 1) rb
      rw [hop]
      refine ZeroEqN.trans hstep ?_
      refine ZeroEqN.trans (ZeroEqN.dist_cong (ihb hb_lt') (ZeroEqN.refl .zero)) ?_
      have hlt : opN n (ra + 1) rb < n := opN_lt n (ra + 1) rb
      cases hval : opN n (ra + 1) rb with
      | zero =>
        have h0 : opN n 0 0 = 1 % n := by simp [opN]
        rw [h0]
        exact ZeroEqN.symm (genZero_mod n 1)
      | succ m =>
        rw [hval] at hlt
        rw [opN_succ_zero, Nat.mod_eq_of_lt hlt]
        exact ZeroEqN.refl _

theorem zeroForm_nf_sound (n : Nat) [NeZero n] :
    ∀ f : ZeroForm, ZeroEqN n f (genZero (f.normN n))
  | .zero => ZeroEqN.refl .zero
  | .dist f g => by
    have h1 := ZeroEqN.dist_cong (zeroForm_nf_sound n f) (zeroForm_nf_sound n g)
    exact ZeroEqN.trans h1 (dist_genZero_genZero n (f.normN n) (g.normN n))

/-! ### Классификация фактор-алгебры `QuotientZeroN n` -/

def QuotientZeroN.toFin (n : Nat) [NeZero n] : QuotientZeroN n → Fin n :=
  Quotient.lift (ZeroForm.evalN n) (fun _ _ h => zeroEqN_sound n h)

def zElem (n k : Nat) : QuotientZeroN n :=
  Quotient.mk (zeroSetoid n) (genZero k)

def pureZero (n : Nat) : QuotientZeroN n := zElem n 0

theorem zElem_toFin (n : Nat) [NeZero n] (k : Fin n) : (zElem n k.val).toFin n = k := by
  apply Fin.ext
  change (genZero k.val).normN n = k.val
  rw [normN_genZero, Nat.mod_eq_of_lt k.isLt]

theorem quotientZeroN_classification (n : Nat) [NeZero n] :
    (∀ i j : Fin n, zElem n i.val = zElem n j.val → i = j) ∧
    (∀ x : QuotientZeroN n, ∃ k : Fin n, x = zElem n k.val) := by
  refine ⟨fun i j h => ?_, ?_⟩
  · have hf := congrArg (QuotientZeroN.toFin n) h
    rwa [zElem_toFin, zElem_toFin] at hf
  · refine @Quotient.ind ZeroForm (zeroSetoid n) _ fun f => ?_
    exact ⟨f.evalN n, @Quotient.sound ZeroForm (zeroSetoid n) f _ (zeroForm_nf_sound n f)⟩

theorem quotientZeroN_eq_iff (n : Nat) [NeZero n] (x y : QuotientZeroN n) :
    x = y ↔ x.toFin n = y.toFin n := by
  refine ⟨fun h => h ▸ rfl, fun hf => ?_⟩
  rcases (quotientZeroN_classification n).2 x with ⟨kx, rfl⟩
  rcases (quotientZeroN_classification n).2 y with ⟨ky, rfl⟩
  rw [zElem_toFin, zElem_toFin] at hf
  rw [hf]

instance (n : Nat) [NeZero n] : DecidableEq (QuotientZeroN n) := fun x y =>
  if h : x.toFin n = y.toFin n then
    isTrue ((quotientZeroN_eq_iff n x y).mpr h)
  else
    isFalse (fun heq => h ((quotientZeroN_eq_iff n x y).mp heq))

/-! ### Алгебраические свойства фактор-операции и универсальное свойство -/

def QuotientZeroN.dist {n : Nat} : QuotientZeroN n → QuotientZeroN n → QuotientZeroN n :=
  Quotient.lift₂
    (fun f g => Quotient.mk (zeroSetoid n) (.dist f g))
    (fun _ _ _ _ h1 h2 => Quotient.sound (ZeroEqN.dist_cong h1 h2))

theorem QuotientZeroN.dist_comm (n : Nat) [NeZero n] (x y : QuotientZeroN n) :
    QuotientZeroN.dist x y = QuotientZeroN.dist y x := by
  rw [quotientZeroN_eq_iff]
  refine @Quotient.ind₂ ZeroForm ZeroForm (zeroSetoid n) (zeroSetoid n) _
    (fun f g => Fin.ext (opN_comm n (f.normN n) (g.normN n))) x y

/-- При `n ≥ 3` фактор-магма неассоциативна: `(0 ⋆ 0) ⋆ 2 ≠ 0 ⋆ (0 ⋆ 2)`. -/
theorem QuotientZeroN.not_assoc_of_ge_three (n : Nat) [NeZero n] (hn : 3 ≤ n) :
    ∃ x y z : QuotientZeroN n,
      QuotientZeroN.dist (QuotientZeroN.dist x y) z ≠
      QuotientZeroN.dist x (QuotientZeroN.dist y z) := by
  refine ⟨zElem n 0, zElem n 0, zElem n 2, fun h => ?_⟩
  have hf := congrArg (fun q => (q.toFin n).val) h
  change opN n (opN n ((genZero 0).normN n) ((genZero 0).normN n)) ((genZero 2).normN n) =
         opN n ((genZero 0).normN n) (opN n ((genZero 0).normN n) ((genZero 2).normN n)) at hf
  simp only [normN_genZero] at hf
  have h1 : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
  have h2 : 2 % n = 2 := Nat.mod_eq_of_lt (by omega)
  have h3 : 3 % n = 3 := Nat.mod_eq_of_lt (by omega)
  simp [opN, h1, h2, h3] at hf
  omega

/-- Универсальное свойство фактор-магмы `QuotientZeroN n` (начальный объект среди моделей). -/
section UniversalProperty

def genInMagma {M : Type u} (e : M) (op : M → M → M) : Nat → M
  | 0 => e
  | k + 1 => op (genInMagma e op k) e

def evalInMagma {M : Type u} (e : M) (op : M → M → M) : ZeroForm → M
  | .zero => e
  | .dist f g => op (evalInMagma e op f) (evalInMagma e op g)

theorem evalInMagma_genZero {M : Type u} (e : M) (op : M → M → M) (k : Nat) :
    evalInMagma e op (genZero k) = genInMagma e op k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [genZero, genInMagma, evalInMagma, ih]

theorem evalInMagma_respects {M : Type u} (n : Nat) (e : M) (op : M → M → M)
    (h_cycle : genInMagma e op n = e)
    (h_left : ∀ k : Nat, op e (genInMagma e op (k + 1)) = genInMagma e op (k + 1))
    (h_right : ∀ a b : Nat,
      op (genInMagma e op a) (genInMagma e op (b + 1)) =
      op (op (genInMagma e op a) (genInMagma e op b)) e)
    {f g : ZeroForm} (h : ZeroEqN n f g) :
    evalInMagma e op f = evalInMagma e op g := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cycle => rw [evalInMagma_genZero]; exact h_cycle
  | left_zero_succ k =>
    simp only [evalInMagma, evalInMagma_genZero]
    exact h_left k
  | right_step a b =>
    simp only [evalInMagma, evalInMagma_genZero]
    exact h_right a b
  | dist_cong _ _ ih1 ih2 => simp [evalInMagma, ih1, ih2]

/-- Канонический гомоморфизм из `QuotientZeroN n` в произвольную магму `M`,
удовлетворяющую определяющим соотношениям. -/
def QuotientZeroN.recMagma {M : Type u} (n : Nat) (e : M) (op : M → M → M)
    (h_cycle : genInMagma e op n = e)
    (h_left : ∀ k : Nat, op e (genInMagma e op (k + 1)) = genInMagma e op (k + 1))
    (h_right : ∀ a b : Nat,
      op (genInMagma e op a) (genInMagma e op (b + 1)) =
      op (op (genInMagma e op a) (genInMagma e op b)) e) :
    QuotientZeroN n → M :=
  Quotient.lift (evalInMagma e op) (fun _ _ h => evalInMagma_respects n e op h_cycle h_left h_right h)

theorem QuotientZeroN.recMagma_hom {M : Type u} (n : Nat) (e : M) (op : M → M → M)
    (h_cycle : genInMagma e op n = e)
    (h_left : ∀ k : Nat, op e (genInMagma e op (k + 1)) = genInMagma e op (k + 1))
    (h_right : ∀ a b : Nat,
      op (genInMagma e op a) (genInMagma e op (b + 1)) =
      op (op (genInMagma e op a) (genInMagma e op b)) e)
    (x y : QuotientZeroN n) :
    QuotientZeroN.recMagma n e op h_cycle h_left h_right (QuotientZeroN.dist x y) =
    op (QuotientZeroN.recMagma n e op h_cycle h_left h_right x)
       (QuotientZeroN.recMagma n e op h_cycle h_left h_right y) := by
  refine @Quotient.ind₂ ZeroForm ZeroForm (zeroSetoid n) (zeroSetoid n) _
    (fun _ _ => rfl) x y

theorem QuotientZeroN.recMagma_unique {M : Type u} (n : Nat) (e : M) (op : M → M → M)
    (h_cycle : genInMagma e op n = e)
    (h_left : ∀ k : Nat, op e (genInMagma e op (k + 1)) = genInMagma e op (k + 1))
    (h_right : ∀ a b : Nat,
      op (genInMagma e op a) (genInMagma e op (b + 1)) =
      op (op (genInMagma e op a) (genInMagma e op b)) e)
    (φ : QuotientZeroN n → M)
    (hφ_zero : φ (pureZero n) = e)
    (hφ_hom : ∀ x y, φ (QuotientZeroN.dist x y) = op (φ x) (φ y)) :
    ∀ x : QuotientZeroN n, φ x = QuotientZeroN.recMagma n e op h_cycle h_left h_right x := by
  refine @Quotient.ind ZeroForm (zeroSetoid n) _ fun f => ?_
  induction f with
  | zero => exact hφ_zero
  | dist f g ihf ihg =>
    change φ (QuotientZeroN.dist (Quotient.mk _ f) (Quotient.mk _ g)) =
           op (evalInMagma e op f) (evalInMagma e op g)
    rw [hφ_hom, ihf, ihg]
    rfl

end UniversalProperty

/-- Итоговая теорема полной классификации и эквивалентности синтаксиса и семантики. -/
theorem block01_zero_master (n : Nat) [NeZero n] :
    (∀ i j : Fin n, zElem n i.val = zElem n j.val → i = j) ∧
    (∀ x : QuotientZeroN n, ∃ k : Fin n, x = zElem n k.val) ∧
    (∀ f g : ZeroForm, ZeroEqN n f g ↔ f.evalN n = g.evalN n) := by
  refine ⟨(quotientZeroN_classification n).1, (quotientZeroN_classification n).2, fun f g => ?_⟩
  refine ⟨zeroEqN_sound n, fun heval => ?_⟩
  have hq : (Quotient.mk (zeroSetoid n) f : QuotientZeroN n) = Quotient.mk (zeroSetoid n) g :=
    (quotientZeroN_eq_iff n _ _).mpr heval
  exact @Quotient.exact ZeroForm (zeroSetoid n) f g hq

end ChronogenesisKernel.M01

namespace ChronogenesisKernel.M03.AdelicTower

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

/-- Каноническая проекция по делимости `d ∣ m`: сворачивает уровень `m` на уровень `d`. -/
def projDvd (d m : Nat) [NeZero d] [NeZero m] (x : QuotientZeroN m) : QuotientZeroN d :=
  zElem d (QuotientZeroN.toFin m x).val

/-- 1. Функториальность башни проекций (`d₁ ∣ d₂` и `d₂ ∣ d₃`). -/
theorem projDvd_trans (d₁ d₂ d₃ : Nat) [NeZero d₁] [NeZero d₂] [NeZero d₃]
    (h12 : d₁ ∣ d₂) (_h23 : d₂ ∣ d₃) (x : QuotientZeroN d₃) :
    projDvd d₁ d₂ (projDvd d₂ d₃ x) = projDvd d₁ d₃ x := by
  apply Quotient.sound
  apply Fin.ext
  dsimp only [projDvd]
  change (genZero (QuotientZeroN.toFin d₂ (zElem d₂ (QuotientZeroN.toFin d₃ x).val)).val).normN d₁ =
         (genZero (QuotientZeroN.toFin d₃ x).val).normN d₁
  have hmid : (QuotientZeroN.toFin d₂ (zElem d₂ (QuotientZeroN.toFin d₃ x).val)).val =
              (QuotientZeroN.toFin d₃ x).val % d₂ := by
    change (genZero _).normN d₂ = _ % d₂
    exact normN_genZero d₂ _
  rw [hmid, normN_genZero, normN_genZero]
  exact Nat.mod_mod_of_dvd _ h12

instance instNeZeroPow (B m : Nat) [NeZero B] : NeZero (B ^ m) :=
  ⟨Nat.pow_ne_zero (NeZero.ne B)⟩

theorem pow_succ_dvd_pow_succ_succ (B k : Nat) : B ^ (k + 1) ∣ B ^ (k + 2) :=
  ⟨B, by rw [Nat.pow_succ]⟩

structure SkewPAdic (B : Nat) [NeZero B] where
  level : ∀ k : Nat, QuotientZeroN (B ^ (k + 1))
  coherent : ∀ k : Nat, projDvd (B ^ (k + 1)) (B ^ (k + 2)) (level (k + 1)) = level k

def SkewPAdic.ofNat (B : Nat) [NeZero B] (n : Nat) : SkewPAdic B where
  level k := zElem (B ^ (k + 1)) n
  coherent k := by
    apply Quotient.sound
    apply Fin.ext
    dsimp only [projDvd]
    change (genZero (QuotientZeroN.toFin (B ^ (k + 2)) (zElem (B ^ (k + 2)) n)).val).normN (B ^ (k + 1)) =
           (genZero n).normN (B ^ (k + 1))
    have htop : (QuotientZeroN.toFin (B ^ (k + 2)) (zElem (B ^ (k + 2)) n)).val = n % (B ^ (k + 2)) := by
      change (genZero n).normN (B ^ (k + 2)) = n % (B ^ (k + 2))
      exact normN_genZero (B ^ (k + 2)) n
    rw [htop, normN_genZero, normN_genZero]
    exact Nat.mod_mod_of_dvd n (pow_succ_dvd_pow_succ_succ B k)

def SkewPAdic.zero (B : Nat) [NeZero B] : SkewPAdic B := SkewPAdic.ofNat B 0
def SkewPAdic.one (B : Nat) [NeZero B] : SkewPAdic B := SkewPAdic.ofNat B 1

def quotDistLevel (m : Nat) [NeZero m] (x y : QuotientZeroN m) : QuotientZeroN m :=
  Quotient.lift₂
    (fun f g => Quotient.mk (evalSetoid m) (.dist f g))
    (fun f₁ g₁ f₂ g₂ hf hg => by
      apply Quotient.sound
      apply Fin.ext
      have hfn : f₁.normN m = f₂.normN m := congrArg Fin.val hf
      have hgn : g₁.normN m = g₂.normN m := congrArg Fin.val hg
      change opN m (f₁.normN m) (g₁.normN m) = opN m (f₂.normN m) (g₂.normN m)
      rw [hfn, hgn])
    x y
/-- 2. Распространение генеративного импульса по всей `B`-адической башне. -/
theorem skewPAdic_zero_impulse (B : Nat) [NeZero B] (hB : 2 ≤ B) (k : Nat) :
    quotDistLevel (B ^ (k + 1)) ((SkewPAdic.zero B).level k) ((SkewPAdic.zero B).level k) =
      (SkewPAdic.one B).level k ∧
    (SkewPAdic.one B).level k ≠ (SkewPAdic.zero B).level k := by
  refine ⟨?_, ?_⟩
  · apply Quotient.sound
    apply Fin.ext
    dsimp only [SkewPAdic.zero, SkewPAdic.one, SkewPAdic.ofNat]
    change opN (B ^ (k + 1)) ((genZero 0).normN (B ^ (k + 1))) ((genZero 0).normN (B ^ (k + 1))) =
           (genZero 1).normN (B ^ (k + 1))
    rw [normN_genZero]
    simp only [ZeroForm.normN, opN, Nat.zero_mod, beq_iff_eq, ↓reduceIte]
  · intro heq
    have hv := congrArg (fun q => (QuotientZeroN.toFin (B ^ (k + 1)) q).val) heq
    dsimp only [SkewPAdic.zero, SkewPAdic.one, SkewPAdic.ofNat] at hv
    change (genZero 1).normN (B ^ (k + 1)) = (genZero 0).normN (B ^ (k + 1)) at hv
    rw [normN_genZero, normN_genZero] at hv
    have hpow_ge : 2 ≤ B ^ (k + 1) := by
      have h1 : 1 ≤ B ^ k := Nat.one_le_pow k B (by omega)
      rw [Nat.pow_succ]
      omega
    have h1m : 1 % (B ^ (k + 1)) = 1 := Nat.mod_eq_of_lt (by omega)
    have h0m : 0 % (B ^ (k + 1)) = 0 := Nat.zero_mod _
    rw [h1m, h0m] at hv
    omega

/-- 3. Препятствие к поуровневой когерентности (`B = 2`). -/
theorem skewPAdic_coherence_obstruction :
    let x := SkewPAdic.ofNat 2 2
    projDvd 2 4 (quotDistLevel 4 (x.level 1) (x.level 1)) ≠
      quotDistLevel 2 (x.level 0) (x.level 0) := by
  intro x h
  have hv := congrArg (fun q => (QuotientZeroN.toFin 2 q).val) h
  dsimp only [x, SkewPAdic.ofNat, projDvd, quotDistLevel] at hv
  change (genZero (opN 4 ((genZero 2).normN 4) ((genZero 2).normN 4))).normN 2 =
         opN 2 ((genZero 2).normN 2) ((genZero 2).normN 2) at hv
  rw [normN_genZero 4 2, normN_genZero 2 2] at hv
  revert hv
  decide

/-- 4. Топологическая сингулярность (разрывность) генеративного нуля в `B`-адической метрике. -/
theorem skewPAdic_topological_discontinuity (B : Nat) [NeZero B] (hB : 2 ≤ B) (m k : Nat)
    (hkm : k ≤ m) :
    let xm := SkewPAdic.ofNat B (B ^ (m + 1))
    xm.level k = (SkewPAdic.zero B).level k ∧
    quotDistLevel (B ^ (k + 1)) (xm.level k) (xm.level k) =
      quotDistLevel (B ^ (k + 1)) ((SkewPAdic.zero B).level k) ((SkewPAdic.zero B).level k) ∧
    (SkewPAdic.one B).level k ≠ (SkewPAdic.zero B).level k := by
  have hdvd : B ^ (k + 1) ∣ B ^ (m + 1) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkm
    refine ⟨B ^ d, ?_⟩
    have hexp : m + 1 = (k + 1) + d := by omega
    rw [hexp, Nat.pow_add]
  have hmod0 : (B ^ (m + 1)) % (B ^ (k + 1)) = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hlvl : (SkewPAdic.ofNat B (B ^ (m + 1))).level k = (SkewPAdic.zero B).level k := by
    apply Quotient.sound
    apply Fin.ext
    dsimp only [SkewPAdic.ofNat, SkewPAdic.zero]
    change (genZero (B ^ (m + 1))).normN (B ^ (k + 1)) = (genZero 0).normN (B ^ (k + 1))
    rw [normN_genZero, normN_genZero, hmod0, Nat.zero_mod]
  refine ⟨hlvl, ?_, (skewPAdic_zero_impulse B hB k).2⟩
  rw [hlvl]

/-- 5. Адельное расслоение Фано-Фаза `(7, 12)` из общего уровня `84 = lcm(7, 12)`:
    асимметричное расщепление частичного нуля `zElem 84 7` (равного `0` на горизонте Фано `7`,
    но ненулевого на фазовом цикле `12`). -/
theorem adelic_fano12_partial_zero_splitting :
    let zPart := zElem 84 7
    projDvd 7 84 zPart = zElem 7 0 ∧
    projDvd 12 84 zPart ≠ zElem 12 0 ∧
    projDvd 7 84 (quotDistLevel 84 zPart zPart) ≠
      quotDistLevel 7 (projDvd 7 84 zPart) (projDvd 7 84 zPart) := by
  refine ⟨?_, ?_, ?_⟩
  · apply Quotient.sound; apply Fin.ext
    change (genZero (QuotientZeroN.toFin 84 (zElem 84 7)).val).normN 7 = (genZero 0).normN 7
    have h84 : (QuotientZeroN.toFin 84 (zElem 84 7)).val = 7 := by
      change (genZero 7).normN 84 = 7; rw [normN_genZero]; rfl
    rw [h84, normN_genZero, normN_genZero]; rfl
  · intro heq
    have hv := congrArg (fun q => (QuotientZeroN.toFin 12 q).val) heq
    change (genZero (QuotientZeroN.toFin 84 (zElem 84 7)).val).normN 12 = (genZero 0).normN 12 at hv
    have h84 : (QuotientZeroN.toFin 84 (zElem 84 7)).val = 7 := by
      change (genZero 7).normN 84 = 7; rw [normN_genZero]; rfl
    rw [h84, normN_genZero, normN_genZero] at hv
    revert hv; decide
  · intro heq
    have hv := congrArg (fun q => (QuotientZeroN.toFin 7 q).val) heq
    dsimp only [projDvd, quotDistLevel] at hv
    have h84 : (QuotientZeroN.toFin 84 (zElem 84 7)).val = 7 := by
      change (genZero 7).normN 84 = 7; rw [normN_genZero]; rfl
    change (genZero (opN 84 ((genZero 7).normN 84) ((genZero 7).normN 84))).normN 7 =
           opN 7 ((genZero 7).normN 7) ((genZero 7).normN 7) at hv
    rw [normN_genZero 84 7, normN_genZero 7 7] at hv
    revert hv; decide

end ChronogenesisKernel.M03.AdelicTower

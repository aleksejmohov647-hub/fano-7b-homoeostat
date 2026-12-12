/-- 3. Теорема о препятствии к поуровневой когерентности (`B = 2`):
    покомпонентное применение `quotDistLevel` не коммутирует с проекциями башни `projDvd`.
    Для элемента `x = SkewPAdic.ofNat 2 2` (который равен `0` на уровне `k = 0`, но не равен `0`
    на уровне `k = 1`) проекция суммы с уровня `1` (`mod 4`) даёт `0`, тогда как сумма
    проекций на уровне `0` (`mod 2`) порождает генеративный импульс `1 ≠ 0`. -/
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

/-- 4. Теорема о топологической сингулярности (разрывности) генеративного нуля в `B`-адической метрике:
    последовательность `x_m = SkewPAdic.ofNat B (B ^ (m + 1))` сходится к `SkewPAdic.zero B`
    (совпадает с нулём на первых `m + 1` уровнях `k ≤ m`), и их косые суммы
    `quotDistLevel (B ^ (k + 1)) (x_m.level k) (x_m.level k)` также равны `0` на всех уровнях `k ≤ m`.
    Однако в точном пределе `SkewPAdic.zero B` на каждом уровне `k` возникает скачок `1 ≠ 0`
    (операция `⊕` разрывна в `B`-адической топологии строго в точке `(0, 0)`). -/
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

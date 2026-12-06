/-!
### 44-кватер. Теорема соответствия «Деревья Каталана → cnt» и сертификаты n = 15..18
    Самодостаточный модуль на чистом Lean 4 (`Init`), без `Mathlib` и без `sorry`.
    Отдельный файл `chronogenesis_sec44quater-v21.lean` в корень репозитория.

    Включает:
    • Конструктивное порождение всех плоских бинарных деревьев `allTrees n`
      с доказательством инварианта числа листьев (`allTrees_leafCount_invariant`)
      и комбинаторной полноты (`mem_allTrees_of_leafCount`);
    • Билинейность оператора `step` и дистрибутивность по сложению;
    • Главную теорему соответствия `countTreeCharges_eq_cnt`: вектор счётчиков
      зарядов всех деревьев уровня n совпадает с `cnt n` для любого n ∈ ℕ;
    • Следствие `cntSum_eq_allTrees_length`: сумма счётчиков равна числу деревьев C_{n-1};
    • Расширенные точные сертификаты уровней n = 15..18 (вплоть до C₁₇ = 129 644 790).
-/

namespace Chronogenesis.Sec44Quater

/-! #### Базовые структуры и троичная магма -/

structure Cnt where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  deriving DecidableEq, Repr

def zeroCnt : Cnt := ⟨0, 0, 0⟩

def addCnt (A B : Cnt) : Cnt := ⟨A.c0 + B.c0, A.c1 + B.c1, A.c2 + B.c2⟩

def cntSum (A : Cnt) : Nat := A.c0 + A.c1 + A.c2

def op3 (a b : Nat) : Nat := (a * b + 1) % 3

def step (A B : Cnt) : Cnt :=
  { c0 := A.c1 * B.c2 + A.c2 * B.c1
    c1 := A.c0 * B.c0 + A.c0 * B.c1 + A.c0 * B.c2 + A.c1 * B.c0 + A.c2 * B.c0
    c2 := A.c1 * B.c1 + A.c2 * B.c2 }

def unitChargeCnt (r : Nat) : Cnt :=
  match r % 3 with
  | 0 => ⟨1, 0, 0⟩
  | 1 => ⟨0, 1, 0⟩
  | _ => ⟨0, 0, 1⟩

theorem unitChargeCnt_op3 (x y : Nat) :
    unitChargeCnt (op3 x y) = step (unitChargeCnt (x % 3)) (unitChargeCnt (y % 3)) := by
  have hx : x % 3 < 3 := Nat.mod_lt x (by decide)
  have hy : y % 3 < 3 := Nat.mod_lt y (by decide)
  have hop : op3 x y = ((x % 3) * (y % 3) + 1) % 3 := by
    unfold op3
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_add_mod]
  rw [hop]
  generalize hx' : x % 3 = a at hx ⊢
  generalize hy' : y % 3 = b at hy ⊢
  match a, b with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => decide
  | _ + 3, _ => omega
  | _, _ + 3 => omega

/-! #### Алгебраические свойства `addCnt` и `step` -/

theorem addCnt_zero_left (A : Cnt) : addCnt zeroCnt A = A := by
  cases A
  simp only [addCnt, zeroCnt, Nat.zero_add]

theorem addCnt_zero_right (A : Cnt) : addCnt A zeroCnt = A := by
  cases A
  simp only [addCnt, zeroCnt, Nat.add_zero]

theorem addCnt_assoc (A B C : Cnt) : addCnt (addCnt A B) C = addCnt A (addCnt B C) := by
  cases A; cases B; cases C
  simp only [addCnt, Nat.add_assoc]

theorem step_zero_left (B : Cnt) : step zeroCnt B = zeroCnt := by
  simp only [step, zeroCnt, Nat.zero_mul]

theorem step_zero_right (A : Cnt) : step A zeroCnt = zeroCnt := by
  simp only [step, zeroCnt, Nat.mul_zero]

theorem step_add_left (A B C : Cnt) :
    step (addCnt A B) C = addCnt (step A C) (step B C) := by
  unfold step addCnt
  congr 1
  · simp only [Nat.add_mul, Nat.add_assoc, Nat.add_left_comm]
  · simp only [Nat.add_mul, Nat.add_assoc, Nat.add_left_comm]
  · simp only [Nat.add_mul, Nat.add_assoc, Nat.add_left_comm]

theorem step_add_right (A B C : Cnt) :
    step A (addCnt B C) = addCnt (step A B) (step A C) := by
  unfold step addCnt
  congr 1
  · simp only [Nat.mul_add, Nat.add_assoc, Nat.add_left_comm]
  · simp only [Nat.mul_add, Nat.add_assoc, Nat.add_left_comm]
  · simp only [Nat.mul_add, Nat.add_assoc, Nat.add_left_comm]

/-! #### Плоские бинарные деревья (деревья Каталана) и их заряды -/

inductive CatTree where
  | leaf : CatTree
  | node : CatTree → CatTree → CatTree
  deriving DecidableEq, Repr

def CatTree.leafCount : CatTree → Nat
  | .leaf => 1
  | .node l r => l.leafCount + r.leafCount

theorem leafCount_pos (t : CatTree) : 1 ≤ t.leafCount := by
  induction t with
  | leaf => decide
  | node l r ihl ihr =>
    simp only [CatTree.leafCount]
    omega

def CatTree.charge : CatTree → Nat
  | .leaf => 1
  | .node l r => op3 l.charge r.charge

theorem CatTree.charge_lt_three : ∀ t : CatTree, t.charge < 3
  | .leaf => by decide
  | .node l r => Nat.mod_lt _ (by decide)

theorem CatTree.charge_mod_three (t : CatTree) : t.charge % 3 = t.charge :=
  Nat.mod_eq_of_lt t.charge_lt_three

def countCharges : List CatTree → Cnt
  | [] => zeroCnt
  | t :: ts => addCnt (unitChargeCnt t.charge) (countCharges ts)

theorem countCharges_append (xs ys : List CatTree) :
    countCharges (xs ++ ys) = addCnt (countCharges xs) (countCharges ys) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, countCharges, addCnt_zero_left]
  | cons x xs ih =>
    simp only [List.cons_append, countCharges, ih, addCnt_assoc]

theorem countCharges_sum_eq_length (ts : List CatTree) :
    cntSum (countCharges ts) = ts.length := by
  induction ts with
  | nil => rfl
  | cons x xs ih =>
    simp only [countCharges, List.length_cons]
    have hlt := x.charge_lt_three
    unfold unitChargeCnt
    match hq : x.charge % 3 with
    | 0 =>
      unfold cntSum addCnt
      dsimp only
      unfold cntSum at ih
      omega
    | 1 =>
      unfold cntSum addCnt
      dsimp only
      unfold cntSum at ih
      omega
    | _ + 2 =>
      unfold cntSum addCnt
      dsimp only
      unfold cntSum at ih
      omega

/-! #### Комбинаторная свёртка деревьев и её билинейность -/

def combineOne (l : CatTree) : List CatTree → List CatTree
  | [] => []
  | r :: rs => CatTree.node l r :: combineOne l rs

def combineTrees : List CatTree → List CatTree → List CatTree
  | [], _ => []
  | l :: ls, rs => combineOne l rs ++ combineTrees ls rs

theorem combineOne_mem_iff {l t : CatTree} {rs : List CatTree} :
    t ∈ combineOne l rs ↔ ∃ r ∈ rs, t = CatTree.node l r := by
  induction rs with
  | nil =>
    simp only [combineOne, List.not_mem_nil, false_and, exists_false]
  | cons r rs ih =>
    simp only [combineOne, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨r', hr', rfl⟩)
      · exact ⟨r, Or.inl rfl, rfl⟩
      · exact ⟨r', Or.inr hr', rfl⟩
    · rintro ⟨r', (rfl | hr'), rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨r', hr', rfl⟩

theorem combineTrees_mem_iff {t : CatTree} {ls rs : List CatTree} :
    t ∈ combineTrees ls rs ↔ ∃ l ∈ ls, ∃ r ∈ rs, t = CatTree.node l r := by
  induction ls with
  | nil =>
    simp only [combineTrees, List.not_mem_nil, false_and, exists_false]
  | cons l ls ih =>
    simp only [combineTrees, List.mem_append, combineOne_mem_iff, ih, List.mem_cons]
    constructor
    · rintro (⟨r, hr, rfl⟩ | ⟨l', hl', r, hr, rfl⟩)
      · exact ⟨l, Or.inl rfl, r, hr, rfl⟩
      · exact ⟨l', Or.inr hl', r, hr, rfl⟩
    · rintro ⟨l', (rfl | hl'), r, hr, rfl⟩
      · exact Or.inl ⟨r, hr, rfl⟩
      · exact Or.inr ⟨l', hl', r, hr, rfl⟩

theorem countCharges_combineOne (l : CatTree) (rs : List CatTree) :
    countCharges (combineOne l rs) = step (unitChargeCnt l.charge) (countCharges rs) := by
  induction rs with
  | nil =>
    simp only [combineOne, countCharges, step_zero_right]
  | cons r rs ih =>
    simp only [combineOne, countCharges, CatTree.charge, ih]
    rw [unitChargeCnt_op3 l.charge r.charge]
    rw [l.charge_mod_three, r.charge_mod_three]
    rw [step_add_right]

theorem countCharges_combineTrees (ls rs : List CatTree) :
    countCharges (combineTrees ls rs) = step (countCharges ls) (countCharges rs) := by
  induction ls with
  | nil =>
    simp only [combineTrees, countCharges, step_zero_left]
  | cons l ls ih =>
    simp only [combineTrees, countCharges_append, countCharges_combineOne, ih, countCharges]
    rw [step_add_left]

/-! #### Построение всех деревьев Каталана уровня `n` -/

def buildLevelAux : List (List CatTree) → List (List CatTree) → List CatTree
  | [], _ => []
  | _, [] => []
  | ls :: lss, rs :: rss => combineTrees ls rs ++ buildLevelAux lss rss

def allTreesHist : Nat → List (List CatTree)
  | 0 => []
  | 1 => [[CatTree.leaf]]
  | k + 2 =>
    let prev := allTreesHist (k + 1)
    let cur := buildLevelAux prev prev.reverse
    cur :: prev

def allTrees : Nat → List CatTree
  | 0 => []
  | n + 1 => (allTreesHist (n + 1)).headD []

theorem allTreesHist_length (n : Nat) : (allTreesHist n).length = n := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | k + 2 =>
    simp only [allTreesHist, List.length_cons]
    rw [allTreesHist_length (k + 1)]

theorem allTrees_succ_eq (k : Nat) :
    allTrees (k + 2) = buildLevelAux (allTreesHist (k + 1)) (allTreesHist (k + 1)).reverse := by
  rfl

theorem allTreesHist_getElem?_eq_some (n i : Nat) (hi : i < n) :
    (allTreesHist n)[i]? = some (allTrees (n - i)) := by
  induction n generalizing i with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0
      rfl
    | succ k =>
      cases i with
      | zero => rfl
      | succ j =>
        simp only [allTreesHist, List.getElem?_cons_succ]
        have hj : j < k + 1 := by omega
        rw [ih j hj]
        congr 2
        omega

theorem buildLevelAux_leafCount :
    ∀ (lss rss : List (List CatTree)) (base : Nat),
      (∀ (idx : Nat) (ls : List CatTree), lss[idx]? = some ls → ∀ t ∈ ls, t.leafCount = base + idx) →
      (∀ (idx : Nat) (rs : List CatTree), rss[idx]? = some rs → ∀ t ∈ rs, t.leafCount = 1 + idx) →
      ∀ t ∈ buildLevelAux lss rss, t.leafCount = base + 1 := by
  intro lss
  induction lss with
  | nil =>
    intro rss _ _ _ t ht
    simp only [buildLevelAux, List.not_mem_nil] at ht
  | cons ls lss ih =>
    intro rss base hls hrs t ht
    cases rss with
    | nil =>
      simp only [buildLevelAux, List.not_mem_nil] at ht
    | cons rs rss =>
      simp only [buildLevelAux, List.mem_append] at ht
      rcases ht with hcur | hrest
      · rcases combineTrees_mem_iff.mp hcur with ⟨l, hl, r, hr, rfl⟩
        have hlc : l.leafCount = base := hls 0 ls rfl l hl
        have hrc : r.leafCount = 1 := hrs 0 rs rfl r hr
        simp only [CatTree.leafCount]
        omega
      · refine ih rss (base + 1) ?_ ?_ t hrest
        · intro idx ls' hget t' ht'
          have h := hls (idx + 1) ls' hget t' ht'
          omega
        · intro idx rs' hget t' ht'
          have h := hrs (idx + 1) rs' hget t' ht'
          omega

theorem allTrees_leafCount_invariant :
    ∀ {t : CatTree} (n : Nat), n ≥ 1 → t ∈ allTrees n → t.leafCount = n := by
  intro t n
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    intro hn ht
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        simp only [allTrees, allTreesHist, List.headD_cons, List.mem_singleton] at ht
        subst ht
        rfl
      | succ k =>
        rw [allTrees_succ_eq] at ht
        have hlen : (allTreesHist (k + 1)).length = k + 1 := allTreesHist_length (k + 1)
        have h1 : ∀ (idx : Nat) (ls : List CatTree),
            (allTreesHist (k + 1))[idx]? = some ls → ∀ x ∈ ls, x.leafCount = 1 + idx := by
          intro idx ls hget x hx
          have hidx : idx < k + 1 := by
            by_cases hlt : idx < k + 1
            · exact hlt
            · rw [List.getElem?_eq_none (by omega)] at hget
              cases hget
          rw [allTreesHist_getElem?_eq_some (k + 1) idx hidx, Option.some.injEq] at hget
          subst hget
          have hsub : k + 1 - idx < k + 2 := by omega
          have hge : k + 1 - idx ≥ 1 := by omega
          have hxc := ih (k + 1 - idx) hsub hge hx
          omega
        have h2 : ∀ (idx : Nat) (rs : List CatTree),
            (allTreesHist (k + 1)).reverse[idx]? = some rs → ∀ x ∈ rs, x.leafCount = 1 + idx := by
          intro idx rs hget x hx
          have hidx : idx < k + 1 := by
            by_cases hlt : idx < k + 1
            · exact hlt
            · rw [List.getElem?_eq_none (by rw [List.length_reverse]; omega)] at hget
              cases hget
          rw [List.getElem?_reverse (by omega)] at hget
          have hrev_idx : (allTreesHist (k + 1)).length - 1 - idx < k + 1 := by omega
          rw [allTreesHist_getElem?_eq_some (k + 1) _ hrev_idx, Option.some.injEq] at hget
          subst hget
          have hsub : k + 1 - ((allTreesHist (k + 1)).length - 1 - idx) < k + 2 := by omega
          have hge : k + 1 - ((allTreesHist (k + 1)).length - 1 - idx) ≥ 1 := by omega
          have hxc := ih _ hsub hge hx
          omega
        have hres := buildLevelAux_leafCount _ _ 1 h1 h2 t ht
        omega

theorem buildLevelAux_mem :
    ∀ (lss rss : List (List CatTree)) (idx : Nat) (ls rs : List CatTree) (l r : CatTree),
      lss[idx]? = some ls →
      rss[idx]? = some rs →
      l ∈ ls →
      r ∈ rs →
      CatTree.node l r ∈ buildLevelAux lss rss := by
  intro lss
  induction lss with
  | nil =>
    intro _ _ _ _ _ _ hget
    cases hget
  | cons ls' lss ih =>
    intro rss idx ls rs l r hls hrs hl hr
    cases rss with
    | nil => cases hrs
    | cons rs' rss =>
      cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hls hrs
        subst hls; subst hrs
        simp only [buildLevelAux, List.mem_append]
        exact Or.inl (combineTrees_mem_iff.mpr ⟨l, hl, r, hr, rfl⟩)
      | succ j =>
        simp only [List.getElem?_cons_succ] at hls hrs
        simp only [buildLevelAux, List.mem_append]
        exact Or.inr (ih rss j ls rs l r hls hrs hl hr)

theorem allTrees_mem_node {l r : CatTree} {k : Nat}
    (hl : l ∈ allTrees l.leafCount) (hr : r ∈ allTrees r.leafCount)
    (hsum : l.leafCount + r.leafCount = k + 2) :
    CatTree.node l r ∈ allTrees (k + 2) := by
  rw [allTrees_succ_eq]
  have hlen : (allTreesHist (k + 1)).length = k + 1 := allTreesHist_length (k + 1)
  have hl1 : 1 ≤ l.leafCount := leafCount_pos l
  have hr1 : 1 ≤ r.leafCount := leafCount_pos r
  let idx := l.leafCount - 1
  have hidx : idx < k + 1 := by omega
  have hrev_idx : (allTreesHist (k + 1)).length - 1 - idx < k + 1 := by omega
  have hls : (allTreesHist (k + 1))[idx]? = some (allTrees l.leafCount) := by
    rw [allTreesHist_getElem?_eq_some (k + 1) idx hidx]
    congr 2
    omega
  have hrs : (allTreesHist (k + 1)).reverse[idx]? = some (allTrees r.leafCount) := by
    rw [List.getElem?_reverse (by omega)]
    rw [allTreesHist_getElem?_eq_some (k + 1) _ hrev_idx]
    congr 2
    omega
  exact buildLevelAux_mem _ _ idx _ _ l r hls hrs hl hr

theorem mem_allTrees_of_leafCount_aux :
    ∀ (bound : Nat) (t : CatTree), t.leafCount ≤ bound → t ∈ allTrees t.leafCount := by
  intro bound
  induction bound with
  | zero =>
    intro t hle
    have hpos := leafCount_pos t
    omega
  | succ b ih =>
    intro t hle
    cases t with
    | leaf =>
      simp only [CatTree.leafCount, allTrees, allTreesHist, List.headD_cons, List.mem_singleton]
    | node l r =>
      have hpos_l := leafCount_pos l
      have hpos_r := leafCount_pos r
      have hsum : l.leafCount + r.leafCount = (CatTree.node l r).leafCount := rfl
      have hle_l : l.leafCount ≤ b := by omega
      have hle_r : r.leafCount ≤ b := by omega
      have hl := ih l hle_l
      have hr := ih r hle_r
      have hge2 : (CatTree.node l r).leafCount ≥ 2 := by omega
      obtain ⟨k, hk⟩ : ∃ k, (CatTree.node l r).leafCount = k + 2 := ⟨(CatTree.node l r).leafCount - 2, by omega⟩
      rw [hk]
      exact allTrees_mem_node hl hr (by omega)

/-- ТЕОРЕМА КОМБИНАТОРНОЙ ПОЛНОТЫ: любое дерево `CatTree` с `n` листьями
    гарантированно содержится в списке `allTrees n`. -/
theorem mem_allTrees_of_leafCount (t : CatTree) : t ∈ allTrees t.leafCount :=
  mem_allTrees_of_leafCount_aux t.leafCount t (Nat.le_refl _)

/-! #### Рекуррентность счётчиков `cnt` и главная теорема соответствия -/

def convolveRev : List Cnt → List Cnt → Cnt
  | [], _ => zeroCnt
  | _, [] => zeroCnt
  | a :: as, b :: bs => addCnt (step a b) (convolveRev as bs)

theorem convolveRev_nil_right (xs : List Cnt) : convolveRev xs [] = zeroCnt := by
  cases xs <;> rfl

def cntHist : Nat → List Cnt
  | 0 => []
  | 1 => [⟨0, 1, 0⟩]
  | k + 2 =>
    let prev := cntHist (k + 1)
    let cur := convolveRev prev prev.reverse
    cur :: prev

def cnt : Nat → Cnt
  | 0 => zeroCnt
  | n + 1 => (cntHist (n + 1)).headD zeroCnt

theorem countCharges_buildLevelAux :
    ∀ (lss rss : List (List CatTree)),
      countCharges (buildLevelAux lss rss) =
        convolveRev (lss.map countCharges) (rss.map countCharges) := by
  intro lss
  induction lss with
  | nil =>
    intro rss
    rfl
  | cons ls lss ih =>
    intro rss
    cases rss with
    | nil =>
      simp only [buildLevelAux, countCharges, List.map_nil, convolveRev_nil_right]
    | cons rs rss =>
      simp only [buildLevelAux, countCharges_append, countCharges_combineTrees, ih,
        List.map_cons, convolveRev]

theorem allTreesHist_charges_eq_cntHist (n : Nat) :
    (allTreesHist n).map countCharges = cntHist n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ k =>
      dsimp only [allTreesHist, cntHist]
      rw [List.map_cons, List.cons.injEq]
      refine ⟨?_, ih⟩
      rw [countCharges_buildLevelAux, List.map_reverse, ih]

/-- ГЛАВНАЯ ТЕОРЕМА СООТВЕТСТВИЯ «ДЕРЕВЬЯ КАТАЛАНА → cnt»:
    для любого натурального `n` распределение троичных зарядов по всем
    плоским бинарным деревьям уровня `n` в точности совпадает с `cnt n`. -/
theorem countTreeCharges_eq_cnt (n : Nat) :
    countCharges (allTrees n) = cnt n := by
  cases n with
  | zero => rfl
  | succ m =>
    simp only [allTrees, cnt]
    have h := allTreesHist_charges_eq_cntHist (m + 1)
    rw [← h]
    cases allTreesHist (m + 1) with
    | nil => rfl
    | cons hd tl =>
      simp only [List.map_cons, List.headD_cons]

/-- СЛЕДСТВИЕ О ЧИСЛЕ ДЕРЕВЬЕВ КАТАЛАНА: сумма счётчиков `cnt n`
    совпадает с общим числом деревьев уровня `n` (`= C_{n-1}`). -/
theorem cntSum_eq_allTrees_length (n : Nat) :
    cntSum (cnt n) = (allTrees n).length := by
  rw [← countTreeCharges_eq_cnt n, countCharges_sum_eq_length]

/-! #### Расширенные точные сертификаты уровней n = 15..18 -/

/-- Уровень n = 15: сумма = C₁₄ = 2 674 440. -/
theorem cnt_15 : cnt 15 = ⟨823800, 987152, 863488⟩ := by decide

/-- Уровень n = 16: сумма = C₁₅ = 9 694 845. -/
theorem cnt_16 : cnt 16 = ⟨2867440, 3798720, 3028685⟩ := by decide

/-- Уровень n = 17: сумма = C₁₆ = 35 357 670. -/
theorem cnt_17 : cnt 17 = ⟨10030530, 13826628, 11500512⟩ := by decide

/-- Уровень n = 18: сумма = C₁₇ = 129 644 790. -/
theorem cnt_18 : cnt 18 = ⟨38595568, 49245960, 41803262⟩ := by decide

end Chronogenesis.Sec44Quater

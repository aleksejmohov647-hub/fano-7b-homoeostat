/-!
### 44-кватер. Теорема соответствия: деревья Каталана → `cnt` и сертификаты n = 15..18
    Самодостаточный модуль на чистом Lean 4 (`Init`), без `Mathlib` и без незавершённых доказательств.
    Отдельный файл `chronogenesis_sec44quater.lean` в корень репозитория.

    Включает:
    • Индуктивный тип плоских бинарных деревьев `CatTree` и вычислитель заряда `CatTree.charge`;
    • Конструктивный генератор всех деревьев Каталана уровня `n` (`allTrees n`);
    • Инвариант числа листьев `allTrees_leafCount_invariant` и теорему комбинаторной
      полноты `mem_allTrees_of_leafCount` (`t ∈ allTrees n ↔ 1 ≤ n ∧ t.leafCount = n`);
    • Главную теорему соответствия `countTreeCharges_eq_cnt`: распределение зарядов
      по всем деревьям уровня `n` в точности совпадает с рекуррентностью `cnt n` для всех `n`;
    • Следствие `cntSum_eq_allTrees_length`: сумма счётчиков уровня `n` равна числу деревьев
      Каталана `(allTrees n).length` (= C_{n-1});
    • Расширенные точные сертификаты уровней n = 15..18 (вплоть до C₁₇ = 129 644 790).
-/

namespace Chronogenesis.Sec44Quater

/-! #### Базовые структуры и операции -/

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

/-! #### Алгебраические свойства `addCnt`, `step` и `unitChargeCnt` -/

theorem op3_lt_three (a b : Nat) : op3 a b < 3 :=
  Nat.mod_lt _ (by decide)

theorem unitChargeCnt_mod (r : Nat) : unitChargeCnt (r % 3) = unitChargeCnt r := by
  unfold unitChargeCnt
  rw [Nat.mod_mod]

theorem unitChargeCnt_op3 (a b : Nat) :
    unitChargeCnt (op3 a b) = step (unitChargeCnt (a % 3)) (unitChargeCnt (b % 3)) := by
  have ha : a % 3 < 3 := Nat.mod_lt a (by decide)
  have hb : b % 3 < 3 := Nat.mod_lt b (by decide)
  have hop : op3 a b = op3 (a % 3) (b % 3) := by
    unfold op3
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_add_mod]
  rw [hop]
  match a % 3, b % 3 with
  | 0, 0 | 0, 1 | 0, 2
  | 1, 0 | 1, 1 | 1, 2
  | 2, 0 | 2, 1 | 2, 2 => decide
  | _ + 3, _ | _, _ + 3 => omega

theorem addCnt_zero_left (A : Cnt) : addCnt zeroCnt A = A := by
  cases A
  simp only [addCnt, zeroCnt, Nat.zero_add]

theorem addCnt_zero_right (A : Cnt) : addCnt A zeroCnt = A := by
  cases A
  simp only [addCnt, zeroCnt, Nat.add_zero]

theorem addCnt_assoc (A B C : Cnt) :
    addCnt (addCnt A B) C = addCnt A (addCnt B C) := by
  cases A; cases B; cases C
  simp only [addCnt, Nat.add_assoc]

theorem step_zero_left (B : Cnt) : step zeroCnt B = zeroCnt := by
  simp only [step, zeroCnt, Nat.zero_mul]

theorem step_zero_right (A : Cnt) : step A zeroCnt = zeroCnt := by
  simp only [step, zeroCnt, Nat.mul_zero]

theorem step_add_left (A₁ A₂ B : Cnt) :
    step (addCnt A₁ A₂) B = addCnt (step A₁ B) (step A₂ B) := by
  unfold step addCnt
  congr 1 <;>
    (simp only [Nat.add_mul, Nat.add_assoc, Nat.add_left_comm]; omega)

theorem step_add_right (A B₁ B₂ : Cnt) :
    step A (addCnt B₁ B₂) = addCnt (step A B₁) (step A B₂) := by
  unfold step addCnt
  congr 1 <;>
    (simp only [Nat.mul_add, Nat.add_assoc, Nat.add_left_comm]; omega)

/-! #### Плоские бинарные деревья и подсчёт их зарядов -/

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
    unfold CatTree.leafCount
    omega

def CatTree.charge : CatTree → Nat
  | .leaf => 1
  | .node l r => op3 l.charge r.charge

def countCharges : List CatTree → Cnt
  | [] => zeroCnt
  | t :: ts => addCnt (unitChargeCnt t.charge) (countCharges ts)

theorem countCharges_append (xs ys : List CatTree) :
    countCharges (xs ++ ys) = addCnt (countCharges xs) (countCharges ys) := by
  induction xs with
  | nil => simp only [List.nil_append, countCharges, addCnt_zero_left]
  | cons x xs ih =>
    simp only [List.cons_append, countCharges, ih, addCnt_assoc]

theorem countCharges_sum_eq_length (xs : List CatTree) :
    cntSum (countCharges xs) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [countCharges, List.length_cons]
    have hcases : x.charge % 3 = 0 ∨ x.charge % 3 = 1 ∨ ∃ n, x.charge % 3 = n + 2 := by
      match x.charge % 3 with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr (Or.inl rfl)
      | n + 2 => exact Or.inr (Or.inr ⟨n, rfl⟩)
    rcases hcases with h0 | h1 | ⟨n, h2⟩
    · unfold cntSum addCnt
      dsimp only
      simp only [unitChargeCnt, h0]
      dsimp only
      unfold cntSum at ih
      omega
    · unfold cntSum addCnt
      dsimp only
      simp only [unitChargeCnt, h1]
      dsimp only
      unfold cntSum at ih
      omega
    · unfold cntSum addCnt
      dsimp only
      simp only [unitChargeCnt, h2]
      dsimp only
      unfold cntSum at ih
      omega

/-! #### Декартово произведение поддеревьев -/

def combineOne (l : CatTree) : List CatTree → List CatTree
  | [] => []
  | r :: rs => CatTree.node l r :: combineOne l rs

def combineTrees : List CatTree → List CatTree → List CatTree
  | [], _ => []
  | l :: ls, rs => combineOne l rs ++ combineTrees ls rs

theorem combineOne_mem_iff (l : CatTree) (rs : List CatTree) (t : CatTree) :
    t ∈ combineOne l rs ↔ ∃ r, r ∈ rs ∧ t = CatTree.node l r := by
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

theorem combineTrees_mem_iff (ls rs : List CatTree) (t : CatTree) :
    t ∈ combineTrees ls rs ↔ ∃ l r, l ∈ ls ∧ r ∈ rs ∧ t = CatTree.node l r := by
  induction ls with
  | nil =>
    simp only [combineTrees, List.not_mem_nil, false_and, exists_false]
  | cons l ls ih =>
    simp only [combineTrees, List.mem_append, combineOne_mem_iff, ih, List.mem_cons]
    constructor
    · rintro (⟨r, hr, rfl⟩ | ⟨l', r', hl', hr', rfl⟩)
      · exact ⟨l, r, Or.inl rfl, hr, rfl⟩
      · exact ⟨l', r', Or.inr hl', hr', rfl⟩
    · rintro ⟨l', r', (rfl | hl'), hr', rfl⟩
      · exact Or.inl ⟨r', hr', rfl⟩
      · exact Or.inr ⟨l', r', hl', hr', rfl⟩

theorem countCharges_combineOne (l : CatTree) (rs : List CatTree) :
    countCharges (combineOne l rs) = step (unitChargeCnt l.charge) (countCharges rs) := by
  induction rs with
  | nil =>
    simp only [combineOne, countCharges, step_zero_right]
  | cons r rs ih =>
    simp only [combineOne, countCharges, CatTree.charge, ih, step_add_right]
    rw [unitChargeCnt_op3, unitChargeCnt_mod l.charge, unitChargeCnt_mod r.charge]

theorem countCharges_combineTrees (ls rs : List CatTree) :
    countCharges (combineTrees ls rs) = step (countCharges ls) (countCharges rs) := by
  induction ls with
  | nil =>
    simp only [combineTrees, countCharges, step_zero_left]
  | cons l ls ih =>
    simp only [combineTrees, countCharges_append, countCharges_combineOne,
      countCharges, ih, step_add_left]

/-! #### Свёртка уровней деревьев и рекуррентность счётчиков -/

def buildLevelAux : List (List CatTree) → List (List CatTree) → List CatTree
  | [], _ => []
  | _, [] => []
  | ls :: lss, rs :: rss => combineTrees ls rs ++ buildLevelAux lss rss

def allTreesHist : Nat → List (List CatTree)
  | 0 => []
  | 1 => [[CatTree.leaf]]
  | (k + 2) =>
    let prev := allTreesHist (k + 1)
    let cur := buildLevelAux prev prev.reverse
    cur :: prev

def allTrees : Nat → List CatTree
  | 0 => []
  | (m + 1) => (allTreesHist (m + 1)).headD []

def convolveRev : List Cnt → List Cnt → Cnt
  | [], _ => zeroCnt
  | _, [] => zeroCnt
  | x :: xs, y :: ys => addCnt (step x y) (convolveRev xs ys)

theorem convolveRev_nil_right (xs : List Cnt) : convolveRev xs [] = zeroCnt := by
  cases xs <;> rfl

def cntHist : Nat → List Cnt
  | 0 => []
  | 1 => [⟨0, 1, 0⟩]
  | (k + 2) =>
    let prev := cntHist (k + 1)
    let cur := convolveRev prev prev.reverse
    cur :: prev

def cnt : Nat → Cnt
  | 0 => zeroCnt
  | (m + 1) => (cntHist (m + 1)).headD zeroCnt

/-! #### Комбинаторная корректность и полнота генератора деревьев -/

theorem allTreesHist_length : ∀ n, (allTreesHist n).length = n
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    dsimp only [allTreesHist]
    simp only [List.length_cons, allTreesHist_length (k + 1)]

theorem buildLevelAux_leafCount :
    ∀ (lss rss : List (List CatTree)) (base : Nat),
      (∀ idx (ls rs : List CatTree),
        lss[idx]? = some ls → rss[idx]? = some rs →
        (∀ l ∈ ls, l.leafCount = idx + 1) ∧
        (∀ r ∈ rs, r.leafCount = base + lss.length - idx)) →
      ∀ t ∈ buildLevelAux lss rss, t.leafCount = lss.length + base := by
  intro lss
  induction lss with
  | nil =>
    intro rss _ _ t ht
    simp only [buildLevelAux, List.not_mem_nil] at ht
  | cons ls lss ih =>
    intro rss base hspec t ht
    cases rss with
    | nil =>
      simp only [buildLevelAux, List.not_mem_nil] at ht
    | cons rs rss =>
      simp only [buildLevelAux, List.mem_append, combineTrees_mem_iff] at ht
      rcases ht with ⟨l, hl, r, hr, rfl⟩ | hrest
      · have h0 := hspec 0 ls rs rfl rfl
        have hl_cnt : l.leafCount = 1 := h0.1 l hl
        have hr_cnt : r.leafCount = base + (ls :: lss).length - 0 := h0.2 r hr
        unfold CatTree.leafCount
        simp only [List.length_cons] at hr_cnt ⊢
        omega
      · have h_ih := ih rss (base + 1) (by
          intro idx ls' rs' hls hrs
          have hstep := hspec (idx + 1) ls' rs' hls hrs
          refine ⟨?_, ?_⟩
          · intro l hmem
            have := hstep.1 l hmem
            omega
          · intro r hmem
            have := hstep.2 r hmem
            simp only [List.length_cons] at this ⊢
            have heq : base + 1 + lss.length - idx = base + (lss.length + 1) - (idx + 1) := by
              omega
            rw [heq]
            exact this) t hrest
        simp only [List.length_cons] at h_ih ⊢
        omega

theorem allTreesHist_getElem?_eq_some :
    ∀ (n i : Nat), i < n → (allTreesHist n)[i]? = some (allTrees (n - i))
  | 0, _, hi => by omega
  | 1, 0, _ => rfl
  | 1, i + 1, hi => by omega
  | k + 2, 0, _ => by
    dsimp only [allTreesHist, allTrees]
    simp only [Nat.sub_zero, List.getElem?_cons_zero, List.headD_cons]
  | k + 2, i + 1, hi => by
    dsimp only [allTreesHist]
    rw [List.getElem?_cons_succ]
    have heq : k + 2 - (i + 1) = k + 1 - i := by omega
    rw [heq]
    exact allTreesHist_getElem?_eq_some (k + 1) i (by omega)

theorem allTrees_leafCount_invariant_aux (bound : Nat) :
    ∀ (n : Nat) (t : CatTree), n ≤ bound → t ∈ allTrees n → t.leafCount = n := by
  induction bound with
  | zero =>
    intro n t hle ht
    have hn0 : n = 0 := by omega
    subst hn0
    simp only [allTrees, List.not_mem_nil] at ht
  | succ b ih =>
    intro n t hle ht
    match n with
    | 0 => simp only [allTrees, List.not_mem_nil] at ht
    | 1 =>
      simp only [allTrees, allTreesHist, List.headD_cons, List.mem_singleton] at ht
      subst ht
      rfl
    | m + 2 =>
      dsimp only [allTrees, allTreesHist] at ht
      simp only [List.headD_cons] at ht
      have hlen : (allTreesHist (m + 1)).length = m + 1 := allTreesHist_length (m + 1)
      have hcnt := buildLevelAux_leafCount (allTreesHist (m + 1)) (allTreesHist (m + 1)).reverse 1 (by
        intro idx ls rs hls hrs
        have hidx : idx < (allTreesHist (m + 1)).length := by
          by_cases hlt : idx < (allTreesHist (m + 1)).length
          · exact hlt
          · rw [List.getElem?_eq_none (Nat.not_lt.mp hlt)] at hls
            contradiction
        have hrev_idx : (allTreesHist (m + 1)).length - 1 - idx < (allTreesHist (m + 1)).length := by
          omega
        rw [List.getElem?_reverse hidx] at hrs
        have hfwd := allTreesHist_getElem?_eq_some (m + 1) idx (by omega)
        have hrev := allTreesHist_getElem?_eq_some (m + 1)
          ((allTreesHist (m + 1)).length - 1 - idx) (by omega)
        rw [hfwd] at hls
        rw [hrev] at hrs
        injection hls with hls_eq
        injection hrs with hrs_eq
        subst hls_eq
        subst hrs_eq
        refine ⟨?_, ?_⟩
        · intro l hl
          have hsub : m + 1 - idx ≤ b := by omega
          have := ih (m + 1 - idx) l hsub hl
          omega
        · intro r hr
          have hsub : m + 1 - ((allTreesHist (m + 1)).length - 1 - idx) ≤ b := by omega
          have := ih (m + 1 - ((allTreesHist (m + 1)).length - 1 - idx)) r hsub hr
          omega) t ht
      omega

theorem allTrees_leafCount_invariant (n : Nat) (t : CatTree) (ht : t ∈ allTrees n) :
    t.leafCount = n :=
  allTrees_leafCount_invariant_aux n n t (Nat.le_refl n) ht

theorem buildLevelAux_mem :
    ∀ (lss rss : List (List CatTree)) (idx : Nat) (ls rs : List CatTree) (l r : CatTree),
      lss[idx]? = some ls → rss[idx]? = some rs →
      l ∈ ls → r ∈ rs →
      CatTree.node l r ∈ buildLevelAux lss rss := by
  intro lss
  induction lss with
  | nil =>
    intro _ idx _ _ _ _ hls
    simp only [List.getElem?_nil] at hls
    contradiction
  | cons ls lss ih =>
    intro rss idx ls' rs' l r hls hrs hl hr
    cases rss with
    | nil =>
      simp only [List.getElem?_nil] at hrs
      contradiction
    | cons rs rss =>
      simp only [buildLevelAux, List.mem_append, combineTrees_mem_iff]
      cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero] at hls hrs
        injection hls with hls_eq
        injection hrs with hrs_eq
        subst hls_eq
        subst hrs_eq
        exact Or.inl ⟨l, r, hl, hr, rfl⟩
      | succ idx' =>
        simp only [List.getElem?_cons_succ] at hls hrs
        exact Or.inr (ih rss idx' ls' rs' l r hls hrs hl hr)

theorem allTrees_mem_node (k : Nat) (l r : CatTree)
    (hl : l ∈ allTrees l.leafCount) (hr : r ∈ allTrees r.leafCount)
    (hsum : l.leafCount + r.leafCount = k + 2) :
    CatTree.node l r ∈ allTrees (k + 2) := by
  dsimp only [allTrees, allTreesHist]
  simp only [List.headD_cons]
  have hlen : (allTreesHist (k + 1)).length = k + 1 := allTreesHist_length (k + 1)
  have hl1 : 1 ≤ l.leafCount := leafCount_pos l
  have hr1 : 1 ≤ r.leafCount := leafCount_pos r
  let idx := l.leafCount - 1
  have hidx_lt : idx < (allTreesHist (k + 1)).length := by
    dsimp only [idx]
    omega
  have hrev_idx_lt : (allTreesHist (k + 1)).length - 1 - idx < (allTreesHist (k + 1)).length := by
    dsimp only [idx]
    omega
  have hfwd : (allTreesHist (k + 1))[idx]? = some (allTrees l.leafCount) := by
    have h1 := allTreesHist_getElem?_eq_some (k + 1) idx (by dsimp only [idx]; omega)
    have h2 : k + 1 - idx = l.leafCount := by
      dsimp only [idx]
      omega
    rw [h2] at h1
    exact h1
  have hrev : (allTreesHist (k + 1)).reverse[idx]? = some (allTrees r.leafCount) := by
    rw [List.getElem?_reverse hidx_lt]
    have h1 := allTreesHist_getElem?_eq_some (k + 1)
      ((allTreesHist (k + 1)).length - 1 - idx) (by dsimp only [idx]; omega)
    have h2 : k + 1 - ((allTreesHist (k + 1)).length - 1 - idx) = r.leafCount := by
      dsimp only [idx]
      omega
    rw [h2] at h1
    exact h1
  exact buildLevelAux_mem (allTreesHist (k + 1)) (allTreesHist (k + 1)).reverse
    idx (allTrees l.leafCount) (allTrees r.leafCount) l r hfwd hrev hl hr

theorem mem_allTrees_of_leafCount_aux (bound : Nat) :
    ∀ (t : CatTree), t.leafCount ≤ bound → t ∈ allTrees t.leafCount := by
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
      have hl1 := leafCount_pos l
      have hr1 := leafCount_pos r
      have hsum : l.leafCount + r.leafCount = (l.leafCount + r.leafCount - 2) + 2 := by
        unfold CatTree.leafCount at hle
        omega
      have hl_mem : l ∈ allTrees l.leafCount := by
        apply ih l
        unfold CatTree.leafCount at hle
        omega
      have hr_mem : r ∈ allTrees r.leafCount := by
        apply ih r
        unfold CatTree.leafCount at hle
        omega
      unfold CatTree.leafCount
      rw [hsum]
      exact allTrees_mem_node (l.leafCount + r.leafCount - 2) l r hl_mem hr_mem hsum

theorem mem_allTrees_of_leafCount (n : Nat) (t : CatTree)
    (hn : 1 ≤ n) (hcnt : t.leafCount = n) :
    t ∈ allTrees n := by
  subst hcnt
  exact mem_allTrees_of_leafCount_aux t.leafCount t (Nat.le_refl t.leafCount)

/-! #### Главная теорема соответствия: деревья Каталана → `cnt` -/

theorem countCharges_buildLevelAux (lss rss : List (List CatTree)) :
    countCharges (buildLevelAux lss rss) =
      convolveRev (lss.map countCharges) (rss.map countCharges) := by
  induction lss generalizing rss with
  | nil =>
    simp only [buildLevelAux, countCharges, List.map_nil, convolveRev]
  | cons ls lss ih =>
    cases rss with
    | nil =>
      simp only [buildLevelAux, countCharges, List.map_nil, convolveRev_nil_right]
    | cons rs rss =>
      simp only [buildLevelAux, countCharges_append, countCharges_combineTrees,
        List.map_cons, convolveRev, ih]

theorem allTreesHist_charges_eq_cntHist :
    ∀ n, (allTreesHist n).map countCharges = cntHist n
  | 0 => rfl
  | 1 => rfl
  | (k + 2) => by
    have ih := allTreesHist_charges_eq_cntHist (k + 1)
    dsimp only [allTreesHist, cntHist]
    rw [List.map_cons, countCharges_buildLevelAux, List.map_reverse, ih]

/-- ГЛАВНАЯ ТЕОРЕМА СООТВЕТСТВИЯ:
    Для любого уровня `n` (числа листьев) вектор троичных зарядов всех плоских
    бинарных деревьев Каталана уровня `n` в точности равен рекуррентности `cnt n`. -/
theorem countTreeCharges_eq_cnt (n : Nat) :
    countCharges (allTrees n) = cnt n := by
  cases n with
  | zero => rfl
  | succ m =>
    have h := allTreesHist_charges_eq_cntHist (m + 1)
    simp only [allTrees, cnt]
    rw [← h]
    cases allTreesHist (m + 1) with
    | nil => rfl
    | cons hd tl => rfl

/-- СЛЕДСТВИЕ О НОРМЕ КАТАЛАНА:
    Сумма счётчиков уровня `n` в точности равна числу деревьев `(allTrees n).length` (= C_{n-1}). -/
theorem cntSum_eq_allTrees_length (n : Nat) :
    cntSum (cnt n) = (allTrees n).length := by
  rw [← countTreeCharges_eq_cnt n]
  exact countCharges_sum_eq_length (allTrees n)

/-! #### Расширенные сертификаты уровней n = 15..18 -/

/-- Уровень n = 15: сумма = C₁₄ = 2 674 440. -/
theorem cnt_15 : cnt 15 = ⟨823800, 987152, 863488⟩ := by decide

/-- Уровень n = 16: сумма = C₁₅ = 9 694 845. -/
theorem cnt_16 : cnt 16 = ⟨2867440, 3798720, 3028685⟩ := by decide

/-- Уровень n = 17: сумма = C₁₆ = 35 357 670. -/
theorem cnt_17 : cnt 17 = ⟨10030530, 13826628, 11500512⟩ := by decide

/-- Уровень n = 18: сумма = C₁₇ = 129 644 790. -/
theorem cnt_18 : cnt 18 = ⟨38595568, 49245960, 41803262⟩ := by decide

/-- Проверка сумм уровней n = 15..18 на совпадение с числами Каталана C₁₄..C₁₇. -/
theorem cnt_sums_15_to_18 :
    cntSum (cnt 15) = 2674440 ∧
    cntSum (cnt 16) = 9694845 ∧
    cntSum (cnt 17) = 35357670 ∧
    cntSum (cnt 18) = 129644790 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

end Chronogenesis.Sec44Quater

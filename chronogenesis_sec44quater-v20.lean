/-!
### 44-кватер. Теорема соответствия «Деревья Каталана → cnt» и сертификаты n = 15..18
    Самодостаточный модуль на чистом Lean 4 (`Init`), без `Mathlib` и без `sorry`.
    Отдельный файл `chronogenesis_sec44quater-v20.lean` в корень репозитория.

    Включает:
    • Индуктивный тип бинарных деревьев Каталана `CatTree`, подсчёт листьев `leafCount`
      и рекурсивное вычисление заряда `charge` в магме `op3 a b = (a * b + 1) % 3`;
    • Конструктивный генератор всех деревьев уровня n (`allTrees n`) и подсчёт
      вектора зарядов (`countCharges`);
    • Доказательство комбинаторного инварианта `allTrees_leafCount_invariant`
      и полноты порождения `mem_allTrees_of_leafCount` (`t ∈ allTrees n ↔ 1 ≤ n ∧ t.leafCount = n`);
    • Главную теорему соответствия `countTreeCharges_eq_cnt` для всех натуральных n;
    • Следствие `cntSum_eq_allTrees_length` (сумма счётчиков равна числу деревьев);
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

def unitChargeCnt (r : Nat) : Cnt :=
  match r % 3 with
  | 0 => ⟨1, 0, 0⟩
  | 1 => ⟨0, 1, 0⟩
  | _ => ⟨0, 0, 1⟩

def step (A B : Cnt) : Cnt :=
  { c0 := A.c1 * B.c2 + A.c2 * B.c1
    c1 := A.c0 * B.c0 + A.c0 * B.c1 + A.c0 * B.c2 + A.c1 * B.c0 + A.c2 * B.c0
    c2 := A.c1 * B.c1 + A.c2 * B.c2 }

def convolveRev : List Cnt → List Cnt → Cnt
  | [], _ => zeroCnt
  | _, [] => zeroCnt
  | a :: as, b :: bs => addCnt (step a b) (convolveRev as bs)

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

/-! #### Билинейные свойства оператора `step` -/

theorem unitChargeCnt_op3 (x y : Nat) :
    step (unitChargeCnt x) (unitChargeCnt y) = unitChargeCnt (op3 x y) := by
  have hx : x % 3 < 3 := Nat.mod_lt x (by decide)
  have hy : y % 3 < 3 := Nat.mod_lt y (by decide)
  have hop : op3 x y = op3 (x % 3) (y % 3) := by
    unfold op3
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_add_mod]
  rw [hop]
  unfold unitChargeCnt
  match h1 : x % 3, h2 : y % 3 with
  | 0, 0 => decide
  | 0, 1 => decide
  | 0, 2 => decide
  | 1, 0 => decide
  | 1, 1 => decide
  | 1, 2 => decide
  | 2, 0 => decide
  | 2, 1 => decide
  | 2, 2 => decide
  | _ + 3, _ => omega
  | _, _ + 3 => omega

theorem step_zero_left (B : Cnt) : step zeroCnt B = zeroCnt := by
  simp only [step, zeroCnt, Nat.zero_mul]

theorem step_zero_right (A : Cnt) : step A zeroCnt = zeroCnt := by
  simp only [step, zeroCnt, Nat.mul_zero]

theorem step_add_left (A₁ A₂ B : Cnt) :
    step (addCnt A₁ A₂) B = addCnt (step A₁ B) (step A₂ B) := by
  unfold step addCnt
  congr 1 <;>
    simp only [Nat.add_mul, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem step_add_right (A B₁ B₂ : Cnt) :
    step A (addCnt B₁ B₂) = addCnt (step A B₁) (step A B₂) := by
  unfold step addCnt
  congr 1 <;>
    simp only [Nat.add_mul, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem addCnt_assoc (A B C : Cnt) :
    addCnt (addCnt A B) C = addCnt A (addCnt B C) := by
  simp only [addCnt, Nat.add_assoc]

theorem addCnt_zero_left (A : Cnt) : addCnt zeroCnt A = A := by
  cases A
  simp only [addCnt, zeroCnt, Nat.zero_add]

theorem addCnt_zero_right (A : Cnt) : addCnt A zeroCnt = A := by
  cases A
  simp only [addCnt, zeroCnt, Nat.add_zero]

/-! #### Плоские бинарные деревья Каталана и их заряды -/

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
  | node l r _ _ =>
    simp only [CatTree.leafCount]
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
  | nil =>
    simp only [List.nil_append, countCharges, addCnt_zero_left]
  | cons x xs ih =>
    simp only [List.cons_append, countCharges, ih, addCnt_assoc]

theorem countCharges_sum_eq_length (xs : List CatTree) :
    cntSum (countCharges xs) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [countCharges, List.length_cons]
    have hmod : x.charge % 3 < 3 := Nat.mod_lt x.charge (by decide)
    unfold cntSum addCnt
    dsimp only
    unfold cntSum at ih
    match h : x.charge % 3 with
    | 0 =>
      simp only [unitChargeCnt, h]
      omega
    | 1 =>
      simp only [unitChargeCnt, h]
      omega
    | _ + 2 =>
      simp only [unitChargeCnt, h]
      omega

/-! #### Конструктивный генератор всех деревьев Каталана -/

def combineOne (l : CatTree) : List CatTree → List CatTree
  | [] => []
  | r :: rs => CatTree.node l r :: combineOne l rs

def combineTrees : List CatTree → List CatTree → List CatTree
  | [], _ => []
  | l :: ls, rs => combineOne l rs ++ combineTrees ls rs

theorem combineOne_mem_iff (l : CatTree) (rs : List CatTree) (t : CatTree) :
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
    · rintro ⟨r', rfl | hr', rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨r', hr', rfl⟩

theorem combineTrees_mem_iff (ls rs : List CatTree) (t : CatTree) :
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
    · rintro ⟨l', rfl | hl', r, hr, rfl⟩
      · exact Or.inl ⟨r, hr, rfl⟩
      · exact Or.inr ⟨l', hl', r, hr, rfl⟩

theorem countCharges_combineOne (l : CatTree) (rs : List CatTree) :
    countCharges (combineOne l rs) = step (unitChargeCnt l.charge) (countCharges rs) := by
  induction rs with
  | nil =>
    simp only [combineOne, countCharges, step_zero_right]
  | cons r rs ih =>
    simp only [combineOne, countCharges, ih, CatTree.charge, unitChargeCnt_op3, step_add_right]

theorem countCharges_combineTrees (ls rs : List CatTree) :
    countCharges (combineTrees ls rs) = step (countCharges ls) (countCharges rs) := by
  induction ls with
  | nil =>
    simp only [combineTrees, countCharges, step_zero_left]
  | cons l ls ih =>
    simp only [combineTrees, countCharges_append, countCharges_combineOne, countCharges,
      ih, step_add_left]

def buildLevelAux : List (List CatTree) → List (List CatTree) → List CatTree
  | [], _ => []
  | _, [] => []
  | ls :: lss, rs :: rss => combineTrees ls rs ++ buildLevelAux lss rss

def allTreesHist : Nat → List (List CatTree)
  | 0 => []
  | 1 => [[.leaf]]
  | k + 2 =>
    let prev := allTreesHist (k + 1)
    let cur := buildLevelAux prev prev.reverse
    cur :: prev

def allTrees : Nat → List CatTree
  | 0 => []
  | n + 1 => (allTreesHist (n + 1)).headD []

/-! #### Инвариант числа листьев и комбинаторная полнота `allTrees` -/

theorem allTreesHist_length (n : Nat) : (allTreesHist n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ m =>
      simp only [allTreesHist, List.length_cons, ih]

theorem allTreesHist_getElem?_eq_some (n i : Nat) (hi : i < n) :
    (allTreesHist n)[i]? = some (allTrees (n - i)) := by
  induction n generalizing i with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0
      rfl
    | succ m =>
      cases i with
      | zero =>
        simp only [Nat.sub_zero, allTrees, allTreesHist, List.getElem?_cons_zero, List.headD_cons]
      | succ j =>
        have hlt : j < m + 1 := by omega
        have hsub : m + 2 - (j + 1) = m + 1 - j := by omega
        rw [hsub]
        dsimp only [allTreesHist]
        rw [List.getElem?_cons_succ]
        exact ih j hlt

theorem buildLevelAux_leafCount (lss rss : List (List CatTree)) (n idx : Nat)
    (hl : ∀ (j : Nat) (ls : List CatTree), lss[j]? = some ls → ∀ t ∈ ls, t.leafCount = idx + 1 + j)
    (hr : ∀ (j : Nat) (rs : List CatTree), rss[j]? = some rs → ∀ t ∈ rs, t.leafCount = n - (idx + 1 + j))
    (t : CatTree) (hmem : t ∈ buildLevelAux lss rss) :
    t.leafCount = n := by
  induction lss generalizing rss idx with
  | nil =>
    simp only [buildLevelAux, List.not_mem_nil] at hmem
  | cons ls lss ih =>
    cases rss with
    | nil =>
      simp only [buildLevelAux, List.not_mem_nil] at hmem
    | cons rs rss =>
      simp only [buildLevelAux, List.mem_append] at hmem
      rcases hmem with hhead | htail
      · rcases (combineTrees_mem_iff ls rs t).mp hhead with ⟨l, hl_mem, r, hr_mem, rfl⟩
        have hlc : l.leafCount = idx + 1 := by
          have := hl 0 ls rfl l hl_mem
          omega
        have hrc : r.leafCount = n - (idx + 1) := by
          have := hr 0 rs rfl r hr_mem
          omega
        have hle : idx + 1 ≤ n := by
          have hrpos := leafCount_pos r
          omega
        simp only [CatTree.leafCount]
        omega
      · apply ih rss (idx + 1)
        · intro j ls' hj t' ht'
          have := hl (j + 1) ls' hj t' ht'
          omega
        · intro j rs' hj t' ht'
          have := hr (j + 1) rs' hj t' ht'
          omega
        · exact htail

theorem allTrees_leafCount_invariant (n : Nat) :
    ∀ t ∈ allTrees n, t.leafCount = n := by
  induction n with
  | zero =>
    intro t ht
    simp only [allTrees, List.not_mem_nil] at ht
  | succ k ih =>
    cases k with
    | zero =>
      intro t ht
      simp only [allTrees, allTreesHist, List.headD_cons, List.mem_singleton] at ht
      subst ht
      rfl
    | succ m =>
      intro t ht
      simp only [allTrees, allTreesHist, List.headD_cons] at ht
      have hlen : (allTreesHist (m + 1)).length = m + 1 := allTreesHist_length (m + 1)
      apply buildLevelAux_leafCount (allTreesHist (m + 1)) (allTreesHist (m + 1)).reverse (m + 2) 0
      · intro j ls hj t' ht'
        have hlt : j < m + 1 := by
          by_cases hlt : j < m + 1
          · exact hlt
          · have hnone : (allTreesHist (m + 1))[j]? = none :=
              List.getElem?_eq_none (by omega)
            rw [hnone] at hj
            cases hj
        rw [allTreesHist_getElem?_eq_some (m + 1) j hlt] at hj
        injection hj with hls
        subst hls
        have hsub : m + 1 - j < m + 2 := by omega
        have hc := ih (m + 1 - j) hsub t' ht'
        omega
      · intro j rs hj t' ht'
        have hlt : j < m + 1 := by
          by_cases hlt : j < m + 1
          · exact hlt
          · have hnone : (allTreesHist (m + 1)).reverse[j]? = none := by
              apply List.getElem?_eq_none
              rw [List.length_reverse]
              omega
            rw [hnone] at hj
            cases hj
        have hj_rev : j < (allTreesHist (m + 1)).length := by omega
        rw [List.getElem?_reverse hj_rev] at hj
        have hidx : (allTreesHist (m + 1)).length - 1 - j < m + 1 := by omega
        rw [allTreesHist_getElem?_eq_some (m + 1) ((allTreesHist (m + 1)).length - 1 - j) hidx] at hj
        injection hj with hrs
        subst hrs
        have hsub : m + 1 - ((allTreesHist (m + 1)).length - 1 - j) < m + 2 := by omega
        have hc := ih (m + 1 - ((allTreesHist (m + 1)).length - 1 - j)) hsub t' ht'
        omega
      · exact ht

theorem buildLevelAux_mem (lss rss : List (List CatTree)) (idx : Nat) (t : CatTree)
    (hidx : idx < lss.length) (hidx_r : idx < rss.length)
    (hmem : t ∈ combineTrees lss[idx] rss[idx]) :
    t ∈ buildLevelAux lss rss := by
  induction lss generalizing rss idx with
  | nil =>
    simp only [List.length_nil] at hidx
    omega
  | cons ls lss ih =>
    cases rss with
    | nil =>
      simp only [List.length_nil] at hidx_r
      omega
    | cons rs rss =>
      cases idx with
      | zero =>
        simp only [buildLevelAux, List.mem_append, List.getElem_cons_zero]
        exact Or.inl hmem
      | succ j =>
        simp only [buildLevelAux, List.mem_append, List.getElem_cons_succ] at hmem ⊢
        apply Or.inr
        exact ih rss j (by simp only [List.length_cons] at hidx; omega)
          (by simp only [List.length_cons] at hidx_r; omega) hmem

theorem allTrees_mem_node (l r : CatTree)
    (hl : l ∈ allTrees l.leafCount) (hr : r ∈ allTrees r.leafCount) :
    CatTree.node l r ∈ allTrees (l.leafCount + r.leafCount) := by
  have hl1 : 1 ≤ l.leafCount := leafCount_pos l
  have hr1 : 1 ≤ r.leafCount := leafCount_pos r
  obtain ⟨m, hm⟩ : ∃ m, l.leafCount + r.leafCount = m + 2 := ⟨l.leafCount + r.leafCount - 2, by omega⟩
  rw [hm]
  simp only [allTrees, allTreesHist, List.headD_cons]
  have hlen : (allTreesHist (m + 1)).length = m + 1 := allTreesHist_length (m + 1)
  let idx := m + 1 - l.leafCount
  have hidx_lt : idx < m + 1 := by omega
  have hidx_len : idx < (allTreesHist (m + 1)).length := by omega
  have hidx_rev_len : idx < (allTreesHist (m + 1)).reverse.length := by
    rw [List.length_reverse]
    exact hidx_len
  apply buildLevelAux_mem (allTreesHist (m + 1)) (allTreesHist (m + 1)).reverse idx _ hidx_len hidx_rev_len
  have hleft_eq : (allTreesHist (m + 1))[idx] = allTrees l.leafCount := by
    have hopt : (allTreesHist (m + 1))[idx]? = some (allTrees l.leafCount) := by
      have h1 := allTreesHist_getElem?_eq_some (m + 1) idx hidx_lt
      have hsub : m + 1 - idx = l.leafCount := by omega
      rw [hsub] at h1
      exact h1
    rw [List.getElem?_eq_getElem hidx_len] at hopt
    injection hopt
  have hright_eq : (allTreesHist (m + 1)).reverse[idx] = allTrees r.leafCount := by
    have hopt : (allTreesHist (m + 1)).reverse[idx]? = some (allTrees r.leafCount) := by
      rw [List.getElem?_reverse hidx_len]
      have hsub_lt : (allTreesHist (m + 1)).length - 1 - idx < m + 1 := by omega
      have h1 := allTreesHist_getElem?_eq_some (m + 1) ((allTreesHist (m + 1)).length - 1 - idx) hsub_lt
      have hsub2 : m + 1 - ((allTreesHist (m + 1)).length - 1 - idx) = r.leafCount := by omega
      rw [hsub2] at h1
      exact h1
    rw [List.getElem?_eq_getElem hidx_rev_len] at hopt
    injection hopt
  rw [hleft_eq, hright_eq]
  exact (combineTrees_mem_iff _ _ _).mpr ⟨l, hl, r, hr, rfl⟩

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
      have hl1 : 1 ≤ l.leafCount := leafCount_pos l
      have hr1 : 1 ≤ r.leafCount := leafCount_pos r
      have hsum : (CatTree.node l r).leafCount = l.leafCount + r.leafCount := rfl
      rw [hsum] at hle ⊢
      have hl_mem := ih l (by omega)
      have hr_mem := ih r (by omega)
      exact allTrees_mem_node l r hl_mem hr_mem

theorem mem_allTrees_of_leafCount (n : Nat) (t : CatTree) (hn : 1 ≤ n) (hl : t.leafCount = n) :
    t ∈ allTrees n := by
  subst hl
  exact mem_allTrees_of_leafCount_aux t.leafCount t (Nat.le_refl _)

/-! #### Главная теорема соответствия: `countCharges (allTrees n) = cnt n` -/

theorem convolveRev_nil_right (xs : List Cnt) : convolveRev xs [] = zeroCnt := by
  cases xs <;> rfl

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
      simp only [buildLevelAux, countCharges_append, countCharges_combineTrees, ih,
        List.map_cons, convolveRev]

theorem allTreesHist_charges_eq_cntHist (n : Nat) :
    (allTreesHist n).map countCharges = cntHist n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ m =>
      dsimp only [allTreesHist, cntHist]
      rw [List.map_cons, List.cons.injEq]
      refine ⟨?_, ih⟩
      rw [countCharges_buildLevelAux, List.map_reverse, ih]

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

theorem cntSum_eq_allTrees_length (n : Nat) :
    cntSum (cnt n) = (allTrees n).length := by
  rw [← countTreeCharges_eq_cnt n]
  exact countCharges_sum_eq_length (allTrees n)

/-! #### Расширенные сертификаты уровней n = 15..18 (вплоть до C₁₇ = 129 644 790) -/

/-- Уровень n = 15: сумма = C₁₄ = 2 674 440. -/
theorem cnt_15 : cnt 15 = ⟨823800, 987152, 863488⟩ := by decide

/-- Уровень n = 16: сумма = C₁₅ = 9 694 845. -/
theorem cnt_16 : cnt 16 = ⟨2867440, 3798720, 3028685⟩ := by decide

/-- Уровень n = 17: сумма = C₁₆ = 35 357 670. -/
theorem cnt_17 : cnt 17 = ⟨10030530, 13826628, 11500512⟩ := by decide

/-- Уровень n = 18: сумма = C₁₇ = 129 644 790. -/
theorem cnt_18 : cnt 18 = ⟨38595568, 49245960, 41803262⟩ := by decide

/-- Проверка норм уровней 15..18 по числам Каталана C₁₄..C₁₇. -/
theorem cnt_sums_15_to_18 :
    cntSum (cnt 15) = 2674440 ∧
    cntSum (cnt 16) = 9694845 ∧
    cntSum (cnt 17) = 35357670 ∧
    cntSum (cnt 18) = 129644790 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

end Chronogenesis.Sec44Quater

/-!
### 44-кватер. Теорема соответствия «Деревья Каталана → cnt» и сертификаты уровней n = 15..18
    Самодостаточный модуль на чистом Lean 4 (`Init`), без `Mathlib` и без `sorry`.
    Отдельный файл `chronogenesis_sec44quater.lean` в корень репозитория.

    Доказывает главный комбинаторный мост теории:
    1. Конструктивная генерация всех плоских бинарных деревьев Каталана `allTrees n`
       с `n` листьями (размерности C_{n-1});
    2. Комбинаторная корректность и полнота: `t ∈ allTrees n ↔ n ≥ 1 ∧ t.leafCount = n`;
    3. Билинейность оператора `step` по сложению счётчиков и закон композиции зарядов;
    4. Главная теорема соответствия `countTreeCharges_eq_cnt`: для любого `n : Nat`
       вектор троичных зарядов всех деревьев уровня `n` в точности равен `cnt n`;
    5. Следствие `cntSum_eq_allTrees_length`: сумма счётчиков равна числу деревьев C_{n-1};
    6. Расширенные точные сертификаты уровней n = 15..18 (вплоть до C₁₇ = 129 644 790).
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

/-- Единичный вектор заряда для числа `x` по модулю 3. -/
def unitChargeCnt (x : Nat) : Cnt :=
  match x % 3 with
  | 0 => ⟨1, 0, 0⟩
  | 1 => ⟨0, 1, 0⟩
  | _ => ⟨0, 0, 1⟩

/-! #### Рекуррентность счётчиков `cnt` -/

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

/-! #### Плоские бинарные деревья Каталана и их заряды -/

/-- Плоское бинарное дерево с немаркированными листьями. -/
inductive CatTree where
  | leaf : CatTree
  | node : CatTree → CatTree → CatTree
  deriving DecidableEq, Repr

/-- Число листьев в дереве. -/
def CatTree.leafCount : CatTree → Nat
  | .leaf => 1
  | .node l r => l.leafCount + r.leafCount

theorem CatTree.leafCount_pos (t : CatTree) : 1 ≤ t.leafCount := by
  induction t with
  | leaf => simp [CatTree.leafCount]
  | node l r ihl ihr =>
    simp only [CatTree.leafCount]
    omega

/-- Вычисление заряда дерева в универсальной троичной магме `op3`. -/
def CatTree.charge : CatTree → Nat
  | .leaf => 1
  | .node l r => op3 l.charge r.charge

theorem CatTree.charge_lt_three (t : CatTree) : t.charge < 3 := by
  cases t with
  | leaf => decide
  | node l r =>
    simp only [CatTree.charge, op3]
    exact Nat.mod_lt _ (by decide)

/-- Подсчёт вектора троичных зарядов для списка деревьев. -/
def countCharges : List CatTree → Cnt
  | [] => zeroCnt
  | t :: ts => addCnt (unitChargeCnt t.charge) (countCharges ts)

/-! #### Билинейность `step` и дистрибутивность зарядов -/

theorem step_add_left (A B C : Cnt) :
    step (addCnt A B) C = addCnt (step A C) (step B C) := by
  unfold step addCnt
  congr 1 <;> simp only [Nat.add_mul] <;> omega

theorem step_add_right (A B C : Cnt) :
    step A (addCnt B C) = addCnt (step A B) (step A C) := by
  unfold step addCnt
  congr 1 <;> simp only [Nat.mul_add] <;> omega

theorem step_zero_left (B : Cnt) : step zeroCnt B = zeroCnt := by
  unfold step zeroCnt; rfl

theorem step_zero_right (A : Cnt) : step A zeroCnt = zeroCnt := by
  unfold step zeroCnt
  congr 1 <;> simp only [Nat.mul_zero, Nat.add_zero]

theorem addCnt_zero_left (A : Cnt) : addCnt zeroCnt A = A := by
  cases A; unfold addCnt zeroCnt; simp

theorem addCnt_zero_right (A : Cnt) : addCnt A zeroCnt = A := by
  cases A; unfold addCnt zeroCnt; simp

theorem addCnt_assoc (A B C : Cnt) :
    addCnt (addCnt A B) C = addCnt A (addCnt B C) := by
  cases A; cases B; cases C
  simp only [addCnt, Nat.add_assoc]

theorem countCharges_append (xs ys : List CatTree) :
    countCharges (xs ++ ys) = addCnt (countCharges xs) (countCharges ys) := by
  induction xs with
  | nil => simp [countCharges, addCnt_zero_left]
  | cons x xs ih =>
    simp only [List.cons_append, countCharges, ih, addCnt_assoc]

theorem unitChargeCnt_op3 (x y : Nat) (hx : x < 3) (hy : y < 3) :
    unitChargeCnt (op3 x y) = step (unitChargeCnt x) (unitChargeCnt y) := by
  match x, y with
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

theorem countCharges_sum_eq_length (xs : List CatTree) :
    cntSum (countCharges xs) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hlt := x.charge_lt_three
    have hmod : x.charge % 3 = x.charge := Nat.mod_eq_of_lt hlt
    simp only [countCharges, List.length_cons]
    unfold cntSum addCnt unitChargeCnt
    rw [hmod]
    unfold cntSum at ih
    match x.charge with
    | 0 => dsimp only; omega
    | 1 => dsimp only; omega
    | _ + 2 => dsimp only; omega

/-! #### Конструктивная генерация всех деревьев Каталана -/

/-- Соединяет одно левое дерево `l` со всеми правыми деревьями из `rs`. -/
def combineOne (l : CatTree) : List CatTree → List CatTree
  | [] => []
  | r :: rs => CatTree.node l r :: combineOne l rs

/-- Декартово произведение деревьев `ls × rs` с образованием узлов `node l r`. -/
def combineTrees : List CatTree → List CatTree → List CatTree
  | [], _ => []
  | l :: ls, rs => combineOne l rs ++ combineTrees ls rs

/-- Свёртка пар списков деревьев уровней `(1, n-1), ..., (n-1, 1)`. -/
def buildLevelAux : List (List CatTree) → List (List CatTree) → List CatTree
  | [], _ => []
  | _, [] => []
  | ls :: lss, rs :: rss => combineTrees ls rs ++ buildLevelAux lss rss

/-- История списков деревьев уровней `[allTrees n, ..., allTrees 1]`. -/
def allTreesHist : Nat → List (List CatTree)
  | 0 => []
  | 1 => [[CatTree.leaf]]
  | k + 2 =>
    let prev := allTreesHist (k + 1)
    let cur := buildLevelAux prev prev.reverse
    cur :: prev

/-- Полный список всех плоских бинарных деревьев с `n` листьями. -/
def allTrees : Nat → List CatTree
  | 0 => []
  | n + 1 => (allTreesHist (n + 1)).headD []

/-! #### Комбинаторная корректность и полнота `allTrees` -/

theorem mem_combineOne {l : CatTree} {rs : List CatTree} {t : CatTree} :
    t ∈ combineOne l rs ↔ ∃ r ∈ rs, t = CatTree.node l r := by
  induction rs with
  | nil =>
    simp [combineOne]
  | cons r rs ih =>
    simp only [combineOne, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨r', hr', rfl⟩)
      · exact ⟨r, Or.inl rfl, rfl⟩
      · exact ⟨r', Or.inr hr', rfl⟩
    · rintro ⟨r', (rfl | hr'), rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨r', hr', rfl⟩

theorem mem_combineTrees {ls rs : List CatTree} {t : CatTree} :
    t ∈ combineTrees ls rs ↔ ∃ l ∈ ls, ∃ r ∈ rs, t = CatTree.node l r := by
  induction ls with
  | nil =>
    simp [combineTrees]
  | cons l ls ih =>
    simp only [combineTrees, List.mem_append, mem_combineOne, List.mem_cons, ih]
    constructor
    · rintro (⟨r, hr, rfl⟩ | ⟨l', hl', r, hr, rfl⟩)
      · exact ⟨l, Or.inl rfl, r, hr, rfl⟩
      · exact ⟨l', Or.inr hl', r, hr, rfl⟩
    · rintro ⟨l', (rfl | hl'), r, hr, rfl⟩
      · exact Or.inl ⟨r, hr, rfl⟩
      · exact Or.inr ⟨l', hl', r, hr, rfl⟩

theorem buildLevelAux_leafCount :
    ∀ (fwd rev : List (List CatTree)) (n k : Nat),
    (∀ i ls, fwd[i]? = some ls → ∀ t ∈ ls, t.leafCount = k + i) →
    (∀ i rs, rev[i]? = some rs → ∀ t ∈ rs, t.leafCount = n - (k + i)) →
    (∀ i, fwd[i]?.isSome → k + i < n) →
    ∀ t ∈ buildLevelAux fwd rev, t.leafCount = n
  | [], _, _, _, _, _, _ => by simp [buildLevelAux]
  | _ :: _, [], _, _, _, _, _ => by simp [buildLevelAux]
  | ls :: lss, rs :: rss, n, k, hfwd, hrev, hlt => by
    simp only [buildLevelAux, List.mem_append, mem_combineTrees]
    rintro (⟨l, hl, r, hr, rfl⟩ | hmem)
    · have hl_cnt := hfwd 0 ls (by simp) l hl
      have hr_cnt := hrev 0 rs (by simp) r hr
      have hk_lt : k < n := by
        have h0 := hlt 0 (by simp)
        omega
      simp only [CatTree.leafCount]
      omega
    · refine buildLevelAux_leafCount lss rss n (k + 1) ?_ ?_ ?_ _ hmem
      · intro i ls' hi t ht
        have := hfwd (i + 1) ls' (by simpa using hi) t ht
        omega
      · intro i rs' hi t ht
        have := hrev (i + 1) rs' (by simpa using hi) t ht
        omega
      · intro i hi
        have := hlt (i + 1) (by simpa using hi)
        omega

theorem allTreesHist_length : ∀ n, (allTreesHist n).length = n
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    simp only [allTreesHist, List.length_cons, allTreesHist_length (k + 1)]

theorem allTreesHist_spec :
    ∀ n i ls, (allTreesHist n)[i]? = some ls → i < n ∧ ∀ t ∈ ls, t.leafCount = n - i
  | 0, _, _, h => by simp [allTreesHist] at h
  | 1, 0, ls, h => by
    simp [allTreesHist] at h
    subst h
    refine ⟨by omega, ?_⟩
    intro t ht
    simp at ht
    subst ht
    rfl
  | 1, i + 1, _, h => by simp [allTreesHist] at h
  | k + 2, 0, ls, h => by
    simp only [allTreesHist, List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    refine ⟨by omega, ?_⟩
    have hlen : (allTreesHist (k + 1)).length = k + 1 := allTreesHist_length (k + 1)
    refine buildLevelAux_leafCount (allTreesHist (k + 1)) (allTreesHist (k + 1)).reverse
      (k + 2) 1 ?_ ?_ ?_
    · intro i ls' hi t ht
      have ⟨_, hcnt⟩ := allTreesHist_spec (k + 1) i ls' hi
      have := hcnt t ht
      omega
    · intro i rs' hi t ht
      by_cases hij : i < (allTreesHist (k + 1)).length
      · rw [List.getElem?_reverse hij] at hi
        have ⟨_, hcnt⟩ := allTreesHist_spec (k + 1) ((allTreesHist (k + 1)).length - 1 - i) rs' hi
        have := hcnt t ht
        omega
      · rw [List.getElem?_eq_none (by simp; omega)] at hi
        cases hi
    · intro i hi
      by_cases hil : i < (allTreesHist (k + 1)).length
      · omega
      · rw [List.getElem?_eq_none (Nat.not_lt.mp hil)] at hi
        simp at hi
  | k + 2, i + 1, ls, h => by
    simp only [allTreesHist, List.getElem?_cons_succ] at h
    have ⟨hlt, hcnt⟩ := allTreesHist_spec (k + 1) i ls h
    refine ⟨by omega, ?_⟩
    intro t ht
    have := hcnt t ht
    omega

/-- ИНВАРИАНТ ЧИСЛА ЛИСТЬЕВ: каждое дерево в `allTrees n` имеет ровно `n` листьев. -/
theorem allTrees_leafCount_invariant (n : Nat) :
    ∀ t ∈ allTrees n, t.leafCount = n := by
  cases n with
  | zero => simp [allTrees]
  | succ m =>
    intro t ht
    simp only [allTrees] at ht
    cases h : allTreesHist (m + 1) with
    | nil =>
      rw [h] at ht
      simp at ht
    | cons hd tl =>
      rw [h] at ht
      simp only [List.headD_cons] at ht
      have h0 : (allTreesHist (m + 1))[0]? = some hd := by simp [h]
      have ⟨_, hcnt⟩ := allTreesHist_spec (m + 1) 0 hd h0
      exact hcnt t ht

theorem mem_buildLevelAux :
    ∀ (fwd rev : List (List CatTree)) (i : Nat) (ls rs : List CatTree) (t : CatTree),
    fwd[i]? = some ls → rev[i]? = some rs → t ∈ combineTrees ls rs →
    t ∈ buildLevelAux fwd rev
  | [], _, _, _, _, _, hfwd, _, _ => by simp at hfwd
  | _ :: _, [], _, _, _, _, _, hrev, _ => by simp at hrev
  | ls0 :: lss, rs0 :: rss, 0, ls, rs, t, hfwd, hrev, ht => by
    simp at hfwd hrev
    subst hfwd; subst hrev
    simp [buildLevelAux, ht]
  | _ :: lss, _ :: rss, i + 1, ls, rs, t, hfwd, hrev, ht => by
    simp only [List.getElem?_cons_succ] at hfwd hrev
    simp only [buildLevelAux, List.mem_append]
    exact Or.inr (mem_buildLevelAux lss rss i ls rs t hfwd hrev ht)

theorem allTreesHist_head_eq_allTrees : ∀ n, (allTreesHist n).headD [] = allTrees n
  | 0 => rfl
  | _ + 1 => rfl

theorem allTreesHist_getElem?_eq_allTrees :
    ∀ n i, i < n → (allTreesHist n)[i]? = some (allTrees (n - i))
  | 0, _, hlt => by omega
  | 1, 0, _ => rfl
  | 1, _ + 1, hlt => by omega
  | k + 2, 0, _ => rfl
  | k + 2, i + 1, hlt => by
    simp only [allTreesHist, List.getElem?_cons_succ]
    have := allTreesHist_getElem?_eq_allTrees (k + 1) i (by omega)
    simpa [Nat.succ_sub_succ] using this

/-- КОМБИНАТОРНАЯ ПОЛНОТА: любое плоское бинарное дерево `t` с `n` листьями
    гарантированно содержится в списке `allTrees n`. -/
theorem mem_allTrees_of_leafCount_aux :
    ∀ (bound : Nat) (t : CatTree), t.leafCount ≤ bound → t ∈ allTrees t.leafCount
  | 0, t, hle => by
    have hpos := t.leafCount_pos
    omega
  | bound + 1, .leaf, _ => by
    simp [CatTree.leafCount, allTrees, allTreesHist]
  | bound + 1, .node l r, hle => by
    have hl_pos := l.leafCount_pos
    have hr_pos := r.leafCount_pos
    simp only [CatTree.leafCount] at hle ⊢
    have hl_mem : l ∈ allTrees l.leafCount :=
      mem_allTrees_of_leafCount_aux bound l (by omega)
    have hr_mem : r ∈ allTrees r.leafCount :=
      mem_allTrees_of_leafCount_aux bound r (by omega)
    have hsum : l.leafCount + r.leafCount = (l.leafCount + r.leafCount - 2) + 2 := by omega
    rw [hsum]
    set m := l.leafCount + r.leafCount - 2
    simp only [allTrees, allTreesHist, List.headD_cons]
    set i := l.leafCount - 1
    have hi_lt : i < m + 1 := by omega
    have hfwd : (allTreesHist (m + 1))[i]? = some (allTrees l.leafCount) := by
      have h1 := allTreesHist_getElem?_eq_allTrees (m + 1) i hi_lt
      have hsub : m + 1 - i = l.leafCount := by omega
      rwa [hsub] at h1
    have hrev : (allTreesHist (m + 1)).reverse[i]? = some (allTrees r.leafCount) := by
      have hlen : (allTreesHist (m + 1)).length = m + 1 := allTreesHist_length (m + 1)
      rw [List.getElem?_reverse (by omega)]
      have hidx : (allTreesHist (m + 1)).length - 1 - i = m - i := by omega
      rw [hidx]
      have h2 := allTreesHist_getElem?_eq_allTrees (m + 1) (m - i) (by omega)
      have hsub2 : m + 1 - (m - i) = r.leafCount := by omega
      rwa [hsub2] at h2
    refine mem_buildLevelAux (allTreesHist (m + 1)) (allTreesHist (m + 1)).reverse
      i (allTrees l.leafCount) (allTrees r.leafCount) (CatTree.node l r) hfwd hrev ?_
    exact mem_combineTrees.mpr ⟨l, hl_mem, r, hr_mem, rfl⟩

theorem mem_allTrees_of_leafCount (n : Nat) (t : CatTree) (ht : t.leafCount = n) :
    t ∈ allTrees n := by
  subst ht
  exact mem_allTrees_of_leafCount_aux t.leafCount t (Nat.le_refl _)

/-! #### Билинейность `countCharges` по композиции деревьев -/

theorem countCharges_combineOne (l : CatTree) (rs : List CatTree) :
    countCharges (combineOne l rs) = step (unitChargeCnt l.charge) (countCharges rs) := by
  induction rs with
  | nil =>
    simp [combineOne, countCharges, step_zero_right]
  | cons r rs ih =>
    simp only [combineOne, countCharges, ih, CatTree.charge]
    rw [unitChargeCnt_op3 l.charge r.charge l.charge_lt_three r.charge_lt_three]
    rw [step_add_right]

theorem countCharges_combineTrees (ls rs : List CatTree) :
    countCharges (combineTrees ls rs) = step (countCharges ls) (countCharges rs) := by
  induction ls with
  | nil =>
    simp [combineTrees, countCharges, step_zero_left]
  | cons l ls ih =>
    simp only [combineTrees, countCharges_append, countCharges_combineOne, ih, countCharges]
    rw [step_add_left]

theorem countCharges_buildLevelAux (fwd rev : List (List CatTree)) :
    countCharges (buildLevelAux fwd rev) =
      convolveRev (fwd.map countCharges) (rev.map countCharges) := by
  induction fwd generalizing rev with
  | nil =>
    simp [buildLevelAux, countCharges, convolveRev]
  | cons ls lss ih =>
    cases rev with
    | nil =>
      simp [buildLevelAux, countCharges, convolveRev]
    | cons rs rss =>
      simp only [buildLevelAux, countCharges_append, countCharges_combineTrees,
        ih, List.map_cons, convolveRev]

/-! #### Главная теорема соответствия «Деревья Каталана → cnt» -/

theorem allTreesHist_charges_eq_cntHist :
    ∀ n : Nat, (allTreesHist n).map countCharges = cntHist n
  | 0 => rfl
  | 1 => by decide
  | k + 2 => by
    dsimp only [allTreesHist, cntHist]
    rw [List.map_cons]
    have ih := allTreesHist_charges_eq_cntHist (k + 1)
    rw [countCharges_buildLevelAux, List.map_reverse, ih]

/-- ГЛАВНАЯ ТЕОРЕМА СООТВЕТСТВИЯ:
    для любого уровня `n : Nat` вектор троичных зарядов всех плоских бинарных
    деревьев Каталана уровня `n` в точности равен рекуррентной функции `cnt n`. -/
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
    | cons hd tl => simp only [List.map_cons, List.headD_cons]

/-- СЛЕДСТВИЕ О КАТАЛАНОВОЙ НОРМЕ:
    сумма счётчиков `cntSum (cnt n)` совпадает с общим числом деревьев Каталана уровня `n`. -/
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

end Chronogenesis.Sec44Quater

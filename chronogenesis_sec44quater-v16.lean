/-!
### 44-кватер. Теорема соответствия «Деревья Каталана → cnt» и сертификаты n = 15..18
    Самодостаточный модуль на чистом Lean 4 (`Init`), без `Mathlib` и без `sorry`.
    Отдельный файл `chronogenesis_sec44quater.lean` в корень репозитория.

    Включает:
    • Конструктивное порождение всех плоских бинарных деревьев с n листьями (`allTrees n`);
    • Доказательство инварианта числа листьев (`allTrees_leafCount_invariant`:
      каждое дерево в `allTrees n` имеет ровно n листьев);
    • Доказательство комбинаторной полноты (`mem_allTrees_of_leafCount`:
      любое дерево `CatTree` с n листьями содержится в `allTrees n`);
    • Доказательство билинейности оператора эволюции `step` по сложению счётчиков;
    • Главную теорему соответствия `countTreeCharges_eq_cnt`:
      для любого n ∈ Nat распределение троичных зарядов всех деревьев уровня n
      в точности совпадает с рекуррентной функцией `cnt n`;
    • Следствие `cntSum_eq_allTrees_length`: сумма счётчиков равна числу деревьев;
    • Точные сертификаты уровней n = 15..18 (вплоть до C₁₇ = 129 644 790).
-/

namespace Chronogenesis.Sec44Quater

/-! #### 1. Базовые структуры, троичная магма и билинейный оператор -/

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
  match r with
  | 0 => ⟨1, 0, 0⟩
  | 1 => ⟨0, 1, 0⟩
  | _ => ⟨0, 0, 1⟩

theorem unitChargeCnt_op3 (a b : Nat) (ha : a < 3) (hb : b < 3) :
    unitChargeCnt (op3 a b) = step (unitChargeCnt a) (unitChargeCnt b) := by
  match a, b with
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

/-! #### 2. Алгебраические свойства `addCnt` и билинейность `step` -/

theorem addCnt_zero_left (A : Cnt) : addCnt zeroCnt A = A := by
  cases A
  simp only [addCnt, zeroCnt, Nat.zero_add]

theorem addCnt_zero_right (A : Cnt) : addCnt A zeroCnt = A := by
  cases A
  simp only [addCnt, zeroCnt, Nat.add_zero]

theorem addCnt_assoc (A B C : Cnt) : addCnt (addCnt A B) C = addCnt A (addCnt B C) := by
  simp only [addCnt, Nat.add_assoc]

theorem step_zero_left (B : Cnt) : step zeroCnt B = zeroCnt := by
  simp only [step, zeroCnt, Nat.zero_mul]

theorem step_zero_right (A : Cnt) : step A zeroCnt = zeroCnt := by
  simp only [step, zeroCnt, Nat.mul_zero]

theorem step_add_left (A₁ A₂ B : Cnt) :
    step (addCnt A₁ A₂) B = addCnt (step A₁ B) (step A₂ B) := by
  unfold step addCnt
  dsimp only
  congr 1 <;>
    simp only [Nat.add_mul] <;>
    omega

theorem step_add_right (A B₁ B₂ : Cnt) :
    step A (addCnt B₁ B₂) = addCnt (step A B₁) (step A B₂) := by
  unfold step addCnt
  dsimp only
  congr 1 <;>
    simp only [Nat.mul_add] <;>
    omega

/-! #### 3. Плоские бинарные деревья Каталана и подсчёт зарядов -/

inductive CatTree where
  | leaf : CatTree
  | node : CatTree → CatTree → CatTree
  deriving DecidableEq, Repr

def CatTree.leafCount : CatTree → Nat
  | .leaf => 1
  | .node l r => l.leafCount + r.leafCount

theorem leafCount_pos (t : CatTree) : 1 ≤ t.leafCount := by
  cases t with
  | leaf => decide
  | node l r =>
    have hl := leafCount_pos l
    have hr := leafCount_pos r
    simp only [CatTree.leafCount]
    omega

def CatTree.charge : CatTree → Nat
  | .leaf => 1
  | .node l r => op3 l.charge r.charge

theorem charge_lt_three (t : CatTree) : t.charge < 3 := by
  cases t with
  | leaf => decide
  | node l r =>
    simp only [CatTree.charge, op3]
    exact Nat.mod_lt _ (by decide)

def countCharges : List CatTree → Cnt
  | [] => zeroCnt
  | x :: xs => addCnt (unitChargeCnt x.charge) (countCharges xs)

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
  | nil => decide
  | cons x xs ih =>
    have hlt : x.charge < 3 := charge_lt_three x
    simp only [countCharges, List.length_cons]
    unfold cntSum addCnt
    dsimp only
    unfold cntSum at ih
    match hc : x.charge with
    | 0 =>
      simp only [unitChargeCnt]
      omega
    | 1 =>
      simp only [unitChargeCnt]
      omega
    | n + 2 =>
      simp only [unitChargeCnt]
      omega

/-! #### 4. Декартово произведение деревьев и его билинейность -/

def combineOne (l : CatTree) : List CatTree → List CatTree
  | [] => []
  | r :: rs => CatTree.node l r :: combineOne l rs

def combineTrees : List CatTree → List CatTree → List CatTree
  | [], _ => []
  | l :: ls, rs => combineOne l rs ++ combineTrees ls rs

theorem mem_combineOne_iff (l t : CatTree) (rs : List CatTree) :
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

theorem mem_combineTrees_iff (t : CatTree) (ls rs : List CatTree) :
    t ∈ combineTrees ls rs ↔ ∃ l r, l ∈ ls ∧ r ∈ rs ∧ t = CatTree.node l r := by
  induction ls with
  | nil =>
    simp only [combineTrees, List.not_mem_nil, false_and, exists_false]
  | cons l ls ih =>
    simp only [combineTrees, List.mem_append, mem_combineOne_iff, ih, List.mem_cons]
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
    simp only [combineOne, countCharges, CatTree.charge, ih]
    rw [unitChargeCnt_op3 l.charge r.charge (charge_lt_three l) (charge_lt_three r)]
    rw [step_add_right]

theorem countCharges_combineTrees (ls rs : List CatTree) :
    countCharges (combineTrees ls rs) = step (countCharges ls) (countCharges rs) := by
  induction ls with
  | nil =>
    simp only [combineTrees, countCharges, step_zero_left]
  | cons l ls ih =>
    simp only [combineTrees, countCharges_append, countCharges_combineOne, countCharges, ih]
    rw [step_add_left]

/-! #### 5. Построение уровней Каталана и инвариант числа листьев -/

def buildLevelAux : List (List CatTree) → List (List CatTree) → List CatTree
  | [], _ => []
  | _, [] => []
  | ls :: lss, rs :: rss => combineTrees ls rs ++ buildLevelAux lss rss

/-- История списков деревьев: `[allTrees n, allTrees (n-1), ..., allTrees 1]`. -/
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
  cases n with
  | zero => rfl
  | succ k =>
    induction k with
    | zero => rfl
    | succ m ih =>
      simp only [allTreesHist, List.length_cons, ih]

theorem allTreesHist_eq_allTrees_cons (k : Nat) :
    allTreesHist (k + 1) = allTrees (k + 1) :: allTreesHist k := by
  cases k with
  | zero => rfl
  | succ m => rfl

theorem buildLevelAux_leafCount :
    ∀ (lss rss : List (List CatTree)) (n i : Nat),
      (∀ (j : Nat) (ls : List CatTree), lss[j]? = some ls →
        ∀ t, t ∈ ls → t.leafCount = i + j) →
      (∀ (j : Nat) (rs : List CatTree), rss[j]? = some rs →
        i + j ≤ n ∧ ∀ t, t ∈ rs → t.leafCount = n - (i + j)) →
      ∀ t, t ∈ buildLevelAux lss rss → t.leafCount = n := by
  intro lss
  induction lss with
  | nil =>
    intro rss n i _ _ t ht
    simp only [buildLevelAux, List.not_mem_nil] at ht
  | cons ls lss ih =>
    intro rss n i hfwd hrev t ht
    cases rss with
    | nil =>
      simp only [buildLevelAux, List.not_mem_nil] at ht
    | cons rs rss =>
      simp only [buildLevelAux, List.mem_append, mem_combineTrees_iff] at ht
      rcases ht with ⟨l, r, hl, hr, rfl⟩ | ht_rest
      · have hls : (ls :: lss)[0]? = some ls := rfl
        have hrs : (rs :: rss)[0]? = some rs := rfl
        have hl_cnt : l.leafCount = i + 0 := hfwd 0 ls hls l hl
        have hr_spec := hrev 0 rs hrs
        have hle : i + 0 ≤ n := hr_spec.1
        have hr_cnt : r.leafCount = n - (i + 0) := hr_spec.2 r hr
        simp only [CatTree.leafCount]
        omega
      · apply ih rss n (i + 1)
        · intro j ls' hget t' ht'
          have hget' : (ls :: lss)[j + 1]? = some ls' := hget
          have hres := hfwd (j + 1) ls' hget' t' ht'
          omega
        · intro j rs' hget
          have hget' : (rs :: rss)[j + 1]? = some rs' := hget
          have hres := hrev (j + 1) rs' hget'
          constructor
          · omega
          · intro t' ht'
            have hcnt := hres.2 t' ht'
            omega
        · exact ht_rest

theorem allTreesHist_spec :
    ∀ (n j : Nat) (ls : List CatTree),
      (allTreesHist n)[j]? = some ls →
        j < n ∧ ∀ t, t ∈ ls → t.leafCount = n - j := by
  intro n
  induction n with
  | zero =>
    intro j ls hget
    simp only [allTreesHist, List.getElem?_nil] at hget
    cases hget
  | succ m ih =>
    cases m with
    | zero =>
      intro j ls hget
      cases j with
      | zero =>
        simp only [allTreesHist, List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        refine ⟨by omega, ?_⟩
        intro t ht
        simp only [List.mem_singleton] at ht
        subst ht
        rfl
      | succ k =>
        simp only [allTreesHist, List.getElem?_cons_succ, List.getElem?_nil] at hget
        cases hget
    | succ k =>
      intro j ls hget
      cases j with
      | succ j' =>
        simp only [allTreesHist, List.getElem?_cons_succ] at hget
        have hres := ih j' ls hget
        refine ⟨by omega, ?_⟩
        intro t ht
        have hcnt := hres.2 t ht
        omega
      | zero =>
        simp only [allTreesHist, List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        refine ⟨by omega, ?_⟩
        intro t ht
        apply buildLevelAux_leafCount (allTreesHist (k + 1)) (allTreesHist (k + 1)).reverse (k + 2) 1
        · intro idx ls' hget' t' ht'
          have hres := ih idx ls' hget'
          have hlt : idx < k + 1 := hres.1
          have hcnt := hres.2 t' ht'
          omega
        · intro idx rs' hget'
          have hlen : (allTreesHist (k + 1)).length = k + 1 := allTreesHist_length (k + 1)
          by_cases hlt : idx < k + 1
          · have hlt_len : idx < (allTreesHist (k + 1)).length := by omega
            rw [List.getElem?_reverse hlt_len] at hget'
            have hres := ih ((allTreesHist (k + 1)).length - 1 - idx) rs' hget'
            refine ⟨by omega, ?_⟩
            intro t' ht'
            have hcnt := hres.2 t' ht'
            omega
          · have hge : (allTreesHist (k + 1)).reverse.length ≤ idx := by
              rw [List.length_reverse]
              omega
            rw [List.getElem?_eq_none hge] at hget'
            cases hget'
        · exact ht

theorem allTrees_leafCount_invariant (n : Nat) (t : CatTree) (ht : t ∈ allTrees n) :
    t.leafCount = n := by
  cases n with
  | zero =>
    simp only [allTrees, List.not_mem_nil] at ht
  | succ k =>
    have hget : (allTreesHist (k + 1))[0]? = some (allTrees (k + 1)) := by
      rw [allTreesHist_eq_allTrees_cons]
      rfl
    have hspec := allTreesHist_spec (k + 1) 0 (allTrees (k + 1)) hget
    have hcnt := hspec.2 t ht
    omega

/-! #### 6. Комбинаторная полнота: любое дерево с `n` листьями лежит в `allTrees n` -/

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
    intro rss idx ls rs l r hls _ _ _
    simp only [List.getElem?_nil] at hls
    cases hls
  | cons lhead ltail ih =>
    intro rss idx ls rs l r hls hrs hl hr
    cases rss with
    | nil =>
      simp only [List.getElem?_nil] at hrs
      cases hrs
    | cons rhead rtail =>
      simp only [buildLevelAux, List.mem_append]
      cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hls hrs
        subst hls
        subst hrs
        left
        exact (mem_combineTrees_iff (CatTree.node l r) lhead rhead).mpr ⟨l, r, hl, hr, rfl⟩
      | succ idx' =>
        simp only [List.getElem?_cons_succ] at hls hrs
        right
        exact ih rtail idx' ls rs l r hls hrs hl hr

theorem allTreesHist_getElem?_eq_some :
    ∀ (n idx : Nat), idx < n → (allTreesHist n)[idx]? = some (allTrees (n - idx)) := by
  intro n
  induction n with
  | zero =>
    intro idx hlt
    omega
  | succ m ih =>
    intro idx hlt
    cases idx with
    | zero =>
      rw [allTreesHist_eq_allTrees_cons]
      rfl
    | succ idx' =>
      rw [allTreesHist_eq_allTrees_cons]
      simp only [List.getElem?_cons_succ]
      have hres := ih idx' (by omega)
      have heq : m - idx' = m + 1 - (idx' + 1) := by omega
      rw [heq] at hres
      exact hres

theorem allTrees_mem_node (l r : CatTree) (hl : l ∈ allTrees l.leafCount) (hr : r ∈ allTrees r.leafCount) :
    CatTree.node l r ∈ allTrees (l.leafCount + r.leafCount) := by
  have hl_pos : 1 ≤ l.leafCount := leafCount_pos l
  have hr_pos : 1 ≤ r.leafCount := leafCount_pos r
  have hsum_ge2 : 2 ≤ l.leafCount + r.leafCount := by omega
  obtain ⟨k, hk⟩ : ∃ k, l.leafCount + r.leafCount = k + 2 :=
    ⟨l.leafCount + r.leafCount - 2, by omega⟩
  rw [hk]
  simp only [allTrees, allTreesHist, List.headD_cons]
  let idx := l.leafCount - 1
  have hidx_lt : idx < k + 1 := by omega
  have hlen : (allTreesHist (k + 1)).length = k + 1 := allTreesHist_length (k + 1)
  have hfwd : (allTreesHist (k + 1))[idx]? = some (allTrees l.leafCount) := by
    have h1 := allTreesHist_getElem?_eq_some (k + 1) idx hidx_lt
    have heq : k + 1 - idx = l.leafCount := by omega
    rw [heq] at h1
    exact h1
  have hrev : (allTreesHist (k + 1)).reverse[idx]? = some (allTrees r.leafCount) := by
    have hlt_len : idx < (allTreesHist (k + 1)).length := by omega
    rw [List.getElem?_reverse hlt_len]
    have hidx2_lt : (allTreesHist (k + 1)).length - 1 - idx < k + 1 := by omega
    have h2 := allTreesHist_getElem?_eq_some (k + 1) ((allTreesHist (k + 1)).length - 1 - idx) hidx2_lt
    have heq : k + 1 - ((allTreesHist (k + 1)).length - 1 - idx) = r.leafCount := by omega
    rw [heq] at h2
    exact h2
  exact buildLevelAux_mem (allTreesHist (k + 1)) (allTreesHist (k + 1)).reverse
    idx (allTrees l.leafCount) (allTrees r.leafCount) l r hfwd hrev hl hr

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
      have hl_pos := leafCount_pos l
      have hr_pos := leafCount_pos r
      simp only [CatTree.leafCount] at hle ⊢
      have hl_mem : l ∈ allTrees l.leafCount := ih l (by omega)
      have hr_mem : r ∈ allTrees r.leafCount := ih r (by omega)
      exact allTrees_mem_node l r hl_mem hr_mem

theorem mem_allTrees_of_leafCount (n : Nat) (t : CatTree) (h : t.leafCount = n) :
    t ∈ allTrees n := by
  subst h
  exact mem_allTrees_of_leafCount_aux t.leafCount t (Nat.le_refl _)

/-! #### 7. Рекуррентность `cnt` и главная теорема соответствия -/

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

theorem countCharges_buildLevelAux (lss rss : List (List CatTree)) :
    countCharges (buildLevelAux lss rss) =
      convolveRev (lss.map countCharges) (rss.map countCharges) := by
  induction lss generalizing rss with
  | nil =>
    simp only [buildLevelAux, countCharges, List.map_nil, convolveRev]
  | cons ls lss ih =>
    cases rss with
    | nil =>
      simp only [buildLevelAux, countCharges, List.map_nil, convolveRev]
    | cons rs rss =>
      simp only [buildLevelAux, countCharges_append, countCharges_combineTrees,
        List.map_cons, convolveRev, ih]

/-- Вектор зарядов всей истории деревьев совпадает с `cntHist n` для любого `n`. -/
theorem allTreesHist_charges_eq_cntHist (n : Nat) :
    (allTreesHist n).map countCharges = cntHist n := by
  cases n with
  | zero => rfl
  | succ k =>
    induction k with
    | zero => rfl
    | succ m ih =>
      dsimp only [allTreesHist, cntHist]
      rw [List.map_cons, List.cons.injEq]
      refine ⟨?_, ih⟩
      rw [countCharges_buildLevelAux, List.map_reverse, ih]

/-- **ГЛАВНАЯ ТЕОРЕМА СООТВЕТСТВИЯ**:
    Для любого натурального числа листьев `n` распределение троичных зарядов
    всех плоских бинарных деревьев Каталана уровня `n` в точности равно `cnt n`. -/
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
    | cons hd tl => rfl

/-- Следствие: сумма счётчиков `cnt n` равна полному числу деревьев уровня `n` (= C_{n-1}). -/
theorem cntSum_eq_allTrees_length (n : Nat) :
    cntSum (cnt n) = (allTrees n).length := by
  rw [← countTreeCharges_eq_cnt n, countCharges_sum_eq_length]

/-! #### 8. Расширенные точные сертификаты уровней n = 15..18 -/

/-- Уровень n = 15: сумма = C₁₄ = 2 674 440. -/
theorem cnt_15 : cnt 15 = ⟨823800, 987152, 863488⟩ := by decide

/-- Уровень n = 16: сумма = C₁₅ = 9 694 845. -/
theorem cnt_16 : cnt 16 = ⟨2867440, 3798720, 3028685⟩ := by decide

/-- Уровень n = 17: сумма = C₁₆ = 35 357 670. -/
theorem cnt_17 : cnt 17 = ⟨10030530, 13826628, 11500512⟩ := by decide

/-- Уровень n = 18: сумма = C₁₇ = 129 644 790. -/
theorem cnt_18 : cnt 18 = ⟨38595568, 49245960, 41803262⟩ := by decide

end Chronogenesis.Sec44Quater

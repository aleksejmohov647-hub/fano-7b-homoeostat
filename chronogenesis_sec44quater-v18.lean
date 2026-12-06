/-!
### 44-кватер. Теорема комбинаторного соответствия «Деревья Каталана → cnt»
    и расширенные сертификаты уровней n = 15..18
    Самодостаточный модуль на чистом Lean 4 (`Init`), без `Mathlib` и без `sorry`.
    Отдельный файл `chronogenesis_sec44quater.lean` в корень репозитория.

    Включает:
    • Индуктивный тип плоских бинарных деревьев `CatTree`, число листьев `leafCount`
      и вычисление троичного заряда дерева `evalOp3` в магме `op3`;
    • Конструктивное порождение всех деревьев Каталана уровня `n` (`allTrees n`)
      и подсчёт вектора зарядов (`countCharges`);
    • Строгую теорему инварианта числа листьев `allTrees_leafCount_invariant`
      и теорему комбинаторной полноты `mem_allTrees_of_leafCount`
      (`t ∈ allTrees n ↔ 1 ≤ n ∧ t.leafCount = n`);
    • Билинейность оператора `step` и дистрибутивность относительно `addCnt`;
    • Главную теорему соответствия `countTreeCharges_eq_cnt` для всех `n : Nat`
      и следствие о числе деревьев Каталана `cntSum_eq_allTrees_length`;
    • Расширенные точные сертификаты уровней n = 15..18 (вплоть до C₁₇ = 129 644 790).
-/

namespace Chronogenesis.Sec44Quater

/-! #### Базовые структуры, магма и оператор эволюции -/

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

def convolveRev : List Cnt → List Cnt → Cnt
  | [], _ => zeroCnt
  | _, [] => zeroCnt
  | x :: xs, y :: ys => addCnt (step x y) (convolveRev xs ys)

def cntHist : Nat → List Cnt
  | 0 => []
  | 1 => [⟨0, 1, 0⟩]
  | k + 2 =>
      let prev := cntHist (k + 1)
      convolveRev prev prev.reverse :: prev

def cnt : Nat → Cnt
  | 0 => zeroCnt
  | n + 1 => (cntHist (n + 1)).headD zeroCnt

/-! #### Алгебраические свойства `addCnt` и `step` -/

theorem addCnt_zero_left (A : Cnt) : addCnt zeroCnt A = A := by
  cases A; simp [addCnt, zeroCnt]

theorem addCnt_zero_right (A : Cnt) : addCnt A zeroCnt = A := by
  cases A; simp [addCnt, zeroCnt]

theorem addCnt_assoc (A B C : Cnt) : addCnt (addCnt A B) C = addCnt A (addCnt B C) := by
  cases A; cases B; cases C
  simp only [addCnt, Nat.add_assoc]

theorem addCnt_comm (A B : Cnt) : addCnt A B = addCnt B A := by
  cases A; cases B
  simp only [addCnt, Nat.add_comm]

theorem step_zero_left (B : Cnt) : step zeroCnt B = zeroCnt := by
  simp only [step, zeroCnt, Nat.zero_mul]

theorem step_zero_right (A : Cnt) : step A zeroCnt = zeroCnt := by
  simp only [step, zeroCnt, Nat.mul_zero]

theorem step_add_left (A B C : Cnt) : step (addCnt A B) C = addCnt (step A C) (step B C) := by
  unfold step addCnt
  congr 1 <;> simp only [Nat.add_mul] <;> omega

theorem step_add_right (A B C : Cnt) : step A (addCnt B C) = addCnt (step A B) (step A C) := by
  unfold step addCnt
  congr 1 <;> simp only [Nat.mul_add] <;> omega

/-! #### Единичный заряд и соответствие `op3` ↔ `step` -/

def unitChargeCnt : Nat → Cnt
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

def CatTree.evalOp3 : CatTree → Nat
  | .leaf => 1
  | .node l r => op3 l.evalOp3 r.evalOp3

theorem evalOp3_lt_three (t : CatTree) : t.evalOp3 < 3 := by
  cases t with
  | leaf => decide
  | node l r =>
      unfold CatTree.evalOp3 op3
      exact Nat.mod_lt _ (by decide)

def countCharges : List CatTree → Cnt
  | [] => zeroCnt
  | t :: ts => addCnt (unitChargeCnt t.evalOp3) (countCharges ts)

theorem countCharges_append (xs ys : List CatTree) :
    countCharges (xs ++ ys) = addCnt (countCharges xs) (countCharges ys) := by
  induction xs with
  | nil => simp [countCharges, addCnt_zero_left]
  | cons x xs ih =>
      simp only [List.cons_append, countCharges, ih, addCnt_assoc]

theorem countCharges_sum_eq_length (xs : List CatTree) :
    cntSum (countCharges xs) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [countCharges, List.length_cons]
      have hlt := evalOp3_lt_three x
      unfold cntSum addCnt
      dsimp only
      unfold cntSum at ih
      match h : x.evalOp3 with
      | 0 => simp only [unitChargeCnt]; omega
      | 1 => simp only [unitChargeCnt]; omega
      | _ + 2 => simp only [unitChargeCnt]; omega

/-! #### Порождение всех деревьев Каталана уровня `n` -/

def combineOne (l : CatTree) : List CatTree → List CatTree
  | [] => []
  | r :: rs => CatTree.node l r :: combineOne l rs

def combineTrees : List CatTree → List CatTree → List CatTree
  | [], _ => []
  | l :: ls, rs => combineOne l rs ++ combineTrees ls rs

def buildLevelAux : List (List CatTree) → List (List CatTree) → List CatTree
  | [], _ => []
  | _, [] => []
  | ls :: lss, rs :: rss => combineTrees ls rs ++ buildLevelAux lss rss

def allTreesHist : Nat → List (List CatTree)
  | 0 => []
  | 1 => [[CatTree.leaf]]
  | k + 2 =>
      let prev := allTreesHist (k + 1)
      buildLevelAux prev prev.reverse :: prev

def allTrees : Nat → List CatTree
  | 0 => []
  | n + 1 => (allTreesHist (n + 1)).headD []

/-! #### Алгебраическая билинейность `combineOne` и `combineTrees` -/

theorem countCharges_combineOne (l : CatTree) (rs : List CatTree) :
    countCharges (combineOne l rs) = step (unitChargeCnt l.evalOp3) (countCharges rs) := by
  induction rs with
  | nil =>
      simp [combineOne, countCharges, step_zero_right]
  | cons r rs ih =>
      simp only [combineOne, countCharges, ih, CatTree.evalOp3]
      rw [unitChargeCnt_op3 l.evalOp3 r.evalOp3 (evalOp3_lt_three l) (evalOp3_lt_three r)]
      rw [step_add_right]

theorem countCharges_combineTrees (ls rs : List CatTree) :
    countCharges (combineTrees ls rs) = step (countCharges ls) (countCharges rs) := by
  induction ls with
  | nil =>
      simp [combineTrees, countCharges, step_zero_left]
  | cons l ls ih =>
      simp only [combineTrees, countCharges_append, countCharges_combineOne, countCharges, ih]
      rw [step_add_left]

/-! #### Комбинаторная корректность и полнота порождения `allTrees` -/

theorem combineOne_mem_iff (l : CatTree) (rs : List CatTree) (t : CatTree) :
    t ∈ combineOne l rs ↔ ∃ r ∈ rs, t = CatTree.node l r := by
  induction rs with
  | nil => simp [combineOne]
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
    t ∈ combineTrees ls rs ↔ ∃ l ∈ ls, ∃ r ∈ rs, t = CatTree.node l r := by
  induction ls with
  | nil => simp [combineTrees]
  | cons l ls ih =>
      simp only [combineTrees, List.mem_append, combineOne_mem_iff, List.mem_cons, ih]
      constructor
      · rintro (⟨r, hr, rfl⟩ | ⟨l', hl', r, hr, rfl⟩)
        · exact ⟨l, Or.inl rfl, r, hr, rfl⟩
        · exact ⟨l', Or.inr hl', r, hr, rfl⟩
      · rintro ⟨l', (rfl | hl'), r, hr, rfl⟩
        · exact Or.inl ⟨r, hr, rfl⟩
        · exact Or.inr ⟨l', hl', r, hr, rfl⟩

theorem combineTrees_leafCount (ls rs : List CatTree) (a b : Nat)
    (hl : ∀ t ∈ ls, t.leafCount = a) (hr : ∀ t ∈ rs, t.leafCount = b) :
    ∀ t ∈ combineTrees ls rs, t.leafCount = a + b := by
  intro t hmem
  rcases (combineTrees_mem_iff ls rs t).mp hmem with ⟨l, hl_mem, r, hr_mem, rfl⟩
  simp only [CatTree.leafCount]
  rw [hl l hl_mem, hr r hr_mem]

theorem buildLevelAux_leafCount (lss rss : List (List CatTree)) (n k : Nat)
    (hfwd : ∀ (i : Nat) (ls : List CatTree), lss[i]? = some ls → ∀ t ∈ ls, t.leafCount = k + i)
    (hrev : ∀ (j : Nat) (rs : List CatTree), rss[j]? = some rs → ∀ t ∈ rs, t.leafCount = n - (k + j))
    (hk : k ≤ n) :
    ∀ t ∈ buildLevelAux lss rss, t.leafCount = n := by
  induction lss generalizing rss k with
  | nil => simp [buildLevelAux]
  | cons ls lss ih =>
      cases rss with
      | nil => simp [buildLevelAux]
      | cons rs rss =>
          intro t hmem
          simp only [buildLevelAux, List.mem_append] at hmem
          rcases hmem with hhead | htail
          · have hls : ∀ x ∈ ls, x.leafCount = k := hfwd 0 ls rfl
            have hrs : ∀ y ∈ rs, y.leafCount = n - k := hrev 0 rs rfl
            have hsum := combineTrees_leafCount ls rs k (n - k) hls hrs t hhead
            omega
          · by_cases hlt : k < n
            · refine ih rss (k + 1) ?_ ?_ (by omega) t htail
              · intro i ls' hi x hx
                have h := hfwd (i + 1) ls' hi x hx
                omega
              · intro j rs' hj y hy
                have h := hrev (j + 1) rs' hj y hy
                omega
            · exfalso
              have hls0 : ∀ x ∈ ls, x.leafCount = n := by
                have h := hfwd 0 ls rfl
                omega
              rcases (combineTrees_mem_iff ls rs t).mp hhead with ⟨l, hl_mem, _r, _hr_mem, rfl⟩
              have hl_eq := hls0 l hl_mem
              simp only [CatTree.leafCount] at hl_eq
              omega

theorem allTreesHist_length (n : Nat) : (allTreesHist n).length = n := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | k + 2 =>
      simp only [allTreesHist, List.length_cons]
      rw [allTreesHist_length (k + 1)]

theorem allTreesHist_leafCount_spec (n : Nat) :
    ∀ (i : Nat) (ls : List CatTree),
      (allTreesHist n)[i]? = some ls → i < n ∧ ∀ t ∈ ls, t.leafCount = n - i := by
  match n with
  | 0 =>
      intro i ls h
      simp [allTreesHist] at h
  | 1 =>
      intro i ls h
      cases i with
      | zero =>
          simp only [allTreesHist, List.getElem?_cons_zero, Option.some.injEq] at h
          subst h
          refine ⟨by omega, ?_⟩
          intro t ht
          simp only [List.mem_singleton] at ht
          subst ht
          rfl
      | succ i =>
          simp [allTreesHist] at h
  | k + 2 =>
      have ih := allTreesHist_leafCount_spec (k + 1)
      have hlen : (allTreesHist (k + 1)).length = k + 1 := allTreesHist_length (k + 1)
      intro i ls h
      cases i with
      | zero =>
          simp only [allTreesHist, List.getElem?_cons_zero, Option.some.injEq] at h
          subst h
          refine ⟨by omega, ?_⟩
          intro t ht
          refine buildLevelAux_leafCount (allTreesHist (k + 1)) (allTreesHist (k + 1)).reverse (k + 2) 1 ?_ ?_ (by omega) t ht
          · intro idx ls' hidx x hx
            rcases ih idx ls' hidx with ⟨_, hleaf⟩
            have h := hleaf x hx
            omega
          · intro idx rs' hidx y hy
            by_cases hlt : idx < (allTreesHist (k + 1)).length
            · rw [List.getElem?_reverse hlt] at hidx
              rcases ih ((allTreesHist (k + 1)).length - 1 - idx) rs' hidx with ⟨_, hleaf⟩
              have h := hleaf y hy
              omega
            · rw [List.getElem?_eq_none (by simp; omega)] at hidx
              contradiction
      | succ i =>
          simp only [allTreesHist, List.getElem?_cons_succ] at h
          rcases ih i ls h with ⟨hi, hleaf⟩
          refine ⟨by omega, ?_⟩
          intro t ht
          have h := hleaf t ht
          omega

theorem allTrees_leafCount_invariant (n : Nat) (t : CatTree) (ht : t ∈ allTrees n) :
    t.leafCount = n := by
  cases n with
  | zero => simp [allTrees] at ht
  | succ m =>
      have hlen : (allTreesHist (m + 1)).length = m + 1 := allTreesHist_length (m + 1)
      cases hhist : allTreesHist (m + 1) with
      | nil =>
          rw [hhist] at hlen
          simp at hlen
      | cons hd tl =>
          simp only [allTrees, hhist, List.headD_cons] at ht
          have h0 : (allTreesHist (m + 1))[0]? = some hd := by
            rw [hhist]
            rfl
          rcases allTreesHist_leafCount_spec (m + 1) 0 hd h0 with ⟨_, hleaf⟩
          have h := hleaf t ht
          omega

theorem buildLevelAux_mem (lss rss : List (List CatTree)) (idx : Nat)
    (ls rs : List CatTree) (hls : lss[idx]? = some ls) (hrs : rss[idx]? = some rs)
    (l r : CatTree) (hl : l ∈ ls) (hr : r ∈ rs) :
    CatTree.node l r ∈ buildLevelAux lss rss := by
  induction idx generalizing lss rss with
  | zero =>
      cases lss with
      | nil => simp at hls
      | cons ls0 lss' =>
          cases rss with
          | nil => simp at hrs
          | cons rs0 rss' =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hls hrs
              subst hls; subst hrs
              simp only [buildLevelAux, List.mem_append]
              exact Or.inl ((combineTrees_mem_iff ls0 rs0 (CatTree.node l r)).mpr ⟨l, hl, r, hr, rfl⟩)
  | succ idx ih =>
      cases lss with
      | nil => simp at hls
      | cons ls0 lss' =>
          cases rss with
          | nil => simp at hrs
          | cons rs0 rss' =>
              simp only [List.getElem?_cons_succ] at hls hrs
              simp only [buildLevelAux, List.mem_append]
              exact Or.inr (ih lss' rss' hls hrs)

theorem allTreesHist_getElem?_eq_some (n i : Nat) (hi : i < n) :
    (allTreesHist n)[i]? = some (allTrees (n - i)) := by
  match n with
  | 0 => omega
  | 1 =>
      cases i with
      | zero => rfl
      | succ i => omega
  | k + 2 =>
      cases i with
      | zero =>
          simp only [Nat.sub_zero, allTrees, allTreesHist, List.headD_cons, List.getElem?_cons_zero]
      | succ i =>
          simp only [allTreesHist, List.getElem?_cons_succ, Nat.succ_sub_succ]
          exact allTreesHist_getElem?_eq_some (k + 1) i (by omega)

theorem allTrees_mem_node (l r : CatTree) (hl : l ∈ allTrees l.leafCount) (hr : r ∈ allTrees r.leafCount) :
    CatTree.node l r ∈ allTrees (l.leafCount + r.leafCount) := by
  have hl_pos := leafCount_pos l
  have hr_pos := leafCount_pos r
  have hsum_ge : 2 ≤ l.leafCount + r.leafCount := by omega
  obtain ⟨k, hk⟩ : ∃ k, l.leafCount + r.leafCount = k + 2 := ⟨l.leafCount + r.leafCount - 2, by omega⟩
  rw [hk]
  simp only [allTrees, allTreesHist, List.headD_cons]
  have hlen : (allTreesHist (k + 1)).length = k + 1 := allTreesHist_length (k + 1)
  let idx := k + 1 - l.leafCount
  have hidx_lt : idx < k + 1 := by omega
  have hfwd : (allTreesHist (k + 1))[idx]? = some (allTrees l.leafCount) := by
    rw [allTreesHist_getElem?_eq_some (k + 1) idx hidx_lt]
    congr 1
    omega
  have hrev : (allTreesHist (k + 1)).reverse[idx]? = some (allTrees r.leafCount) := by
    rw [List.getElem?_reverse (by omega)]
    rw [allTreesHist_getElem?_eq_some (k + 1) ((allTreesHist (k + 1)).length - 1 - idx) (by omega)]
    congr 1
    omega
  exact buildLevelAux_mem (allTreesHist (k + 1)) (allTreesHist (k + 1)).reverse idx
    (allTrees l.leafCount) (allTrees r.leafCount) hfwd hrev l r hl hr

theorem mem_allTrees_of_leafCount_aux (bound : Nat) (t : CatTree) (hle : t.leafCount ≤ bound) :
    t ∈ allTrees t.leafCount := by
  induction bound generalizing t with
  | zero =>
      have hpos := leafCount_pos t
      omega
  | succ b ih =>
      cases t with
      | leaf =>
          simp [CatTree.leafCount, allTrees, allTreesHist]
      | node l r =>
          simp only [CatTree.leafCount] at hle ⊢
          have hl_pos := leafCount_pos l
          have hr_pos := leafCount_pos r
          have hl_mem := ih l (by omega)
          have hr_mem := ih r (by omega)
          exact allTrees_mem_node l r hl_mem hr_mem

/-- ТЕОРЕМА КОМБИНАТОРНОЙ ПОЛНОТЫ: любое плоское бинарное дерево с `n` листьями
    гарантированно содержится в списке `allTrees n`. -/
theorem mem_allTrees_of_leafCount (n : Nat) (t : CatTree) (ht : t.leafCount = n) :
    t ∈ allTrees n := by
  rw [← ht]
  exact mem_allTrees_of_leafCount_aux t.leafCount t (Nat.le_refl _)

/-! #### Главная теорема соответствия «Деревья Каталана → cnt» -/

theorem convolveRev_nil_right (xs : List Cnt) : convolveRev xs [] = zeroCnt := by
  cases xs <;> rfl

theorem countCharges_buildLevelAux (lss rss : List (List CatTree)) :
    countCharges (buildLevelAux lss rss) =
      convolveRev (lss.map countCharges) (rss.map countCharges) := by
  induction lss generalizing rss with
  | nil =>
      simp [buildLevelAux, countCharges, convolveRev]
  | cons ls lss ih =>
      cases rss with
      | nil =>
          simp only [buildLevelAux, countCharges, List.map_nil]
          exact (convolveRev_nil_right (List.map countCharges (ls :: lss))).symm
      | cons rs rss =>
          simp only [buildLevelAux, countCharges_append, countCharges_combineTrees, ih,
                     List.map_cons, convolveRev]

theorem allTreesHist_charges_eq_cntHist (n : Nat) :
    (allTreesHist n).map countCharges = cntHist n := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | k + 2 =>
      have ih := allTreesHist_charges_eq_cntHist (k + 1)
      dsimp only [allTreesHist, cntHist]
      rw [List.map_cons, countCharges_buildLevelAux, List.map_reverse, ih]

/-- ГЛАВНАЯ ТЕОРЕМА СООТВЕТСТВИЯ: для любого `n : Nat` вектор счётчиков
    троичных зарядов всех плоских бинарных деревьев уровня `n` совпадает с `cnt n`. -/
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
      | cons hd tl =>
          simp only [List.map_cons, List.headD_cons]

/-- СЛЕДСТВИЕ О ЧИСЛЕ КАТАЛАНА: сумма счётчиков `cnt n` равна общему числу
    деревьев Каталана `(allTrees n).length` (= C_{n-1}) для любого `n : Nat`. -/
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

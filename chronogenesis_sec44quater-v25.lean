/-!
### 44-кватер. Теорема соответствия «Деревья Каталана → cnt» и сертификаты n = 15..18
    Самодостаточный модуль на чистом Lean 4 (`Init`), без `Mathlib` и без `sorry`.
    Отдельный файл `chronogenesis_sec44quater.lean` в корень репозитория.

    Включает:
    • Индуктивный тип плоских бинарных деревьев `CatTree` и функцию заряда `evalOp3`;
    • Конструктивное порождение всех деревьев Каталана `allTrees n` уровня `n` (число листьев);
    • Инвариант числа листьев `allTrees_leafCount_invariant` и теорему полноты
      `mem_allTrees_of_leafCount`: множество `allTrees n` в точности совпадает со множеством
      всех деревьев `CatTree` с `n` листьями;
    • Билинейность оператора `step` по сложению счётчиков (`step_add_left`, `step_add_right`);
    • Главную теорему соответствия `countTreeCharges_eq_cnt`: для любого `n`
      распределение зарядов по всем деревьям уровня `n` равно `cnt n`;
    • Следствие `cntSum_eq_allTrees_length`: сумма счётчиков равна числу деревьев уровня `n` (= C_{n-1});
    • Расширенные сертификаты уровней n = 15..18 (вплоть до C₁₇ = 129 644 790).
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
  match r with
  | 0 => ⟨1, 0, 0⟩
  | 1 => ⟨0, 1, 0⟩
  | _ => ⟨0, 0, 1⟩

/-! #### Алгебраические свойства `addCnt`, `step` и `unitChargeCnt` -/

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

theorem step_add_left (A1 A2 B : Cnt) :
    step (addCnt A1 A2) B = addCnt (step A1 B) (step A2 B) := by
  unfold step addCnt
  congr 1
  · simp only [Nat.add_mul, Nat.add_assoc, Nat.add_left_comm]
  · simp only [Nat.add_mul, Nat.add_assoc, Nat.add_left_comm]
  · simp only [Nat.add_mul, Nat.add_assoc, Nat.add_left_comm]

theorem step_add_right (A B1 B2 : Cnt) :
    step A (addCnt B1 B2) = addCnt (step A B1) (step A B2) := by
  unfold step addCnt
  congr 1
  · simp only [Nat.mul_add, Nat.add_assoc, Nat.add_left_comm]
  · simp only [Nat.mul_add, Nat.add_assoc, Nat.add_left_comm]
  · simp only [Nat.mul_add, Nat.add_assoc, Nat.add_left_comm]

theorem unitChargeCnt_op3 (x y : Nat) (hx : x < 3) (hy : y < 3) :
    step (unitChargeCnt x) (unitChargeCnt y) = unitChargeCnt (op3 x y) := by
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
  | leaf => exact Nat.le_refl 1
  | node l r ihl ihr =>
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
  | nil => rfl
  | cons x xs ih =>
    simp only [countCharges, List.length_cons]
    have hlt := charge_lt_three x
    match h : x.charge with
    | 0 =>
      simp only [unitChargeCnt, cntSum, addCnt] at ih ⊢
      omega
    | 1 =>
      simp only [unitChargeCnt, cntSum, addCnt] at ih ⊢
      omega
    | n + 2 =>
      omega

/-! #### Конструктивное порождение всех деревьев Каталана уровня `n` -/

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
    simp only [combineTrees, List.mem_append, combineOne_mem_iff, List.mem_cons, ih]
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
    simp only [combineOne, countCharges, CatTree.charge, ih, step_add_right]
    rw [unitChargeCnt_op3 l.charge r.charge (charge_lt_three l) (charge_lt_three r)]

theorem countCharges_combineTrees (ls rs : List CatTree) :
    countCharges (combineTrees ls rs) = step (countCharges ls) (countCharges rs) := by
  induction ls with
  | nil =>
    simp only [combineTrees, countCharges, step_zero_left]
  | cons l ls ih =>
    simp only [combineTrees, countCharges_append, countCharges_combineOne,
               countCharges, ih, step_add_left]

def buildLevelAux : List (List CatTree) → List (List CatTree) → List CatTree
  | [], _ => []
  | _, [] => []
  | ls :: lss, rs :: rss => combineTrees ls rs ++ buildLevelAux lss rss

/-- История списков деревьев: `allTreesHist n = [allTrees n, ..., allTrees 1]`. -/
def allTreesHist : Nat → List (List CatTree)
  | 0 => []
  | 1 => [[CatTree.leaf]]
  | k + 2 =>
    let prev := allTreesHist (k + 1)
    buildLevelAux prev prev.reverse :: prev

def allTrees (n : Nat) : List CatTree :=
  match n with
  | 0 => []
  | m + 1 => (allTreesHist (m + 1)).headD []

/-! #### Инвариант числа листьев и теорема комбинаторной полноты -/

theorem allTreesHist_length (n : Nat) : (allTreesHist n).length = n := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | k + 2 =>
    simp only [allTreesHist, List.length_cons]
    exact congrArg Nat.succ (allTreesHist_length (k + 1))

theorem combineTrees_leafCount (ls rs : List CatTree) (a b : Nat)
    (hls : ∀ l ∈ ls, l.leafCount = a)
    (hrs : ∀ r ∈ rs, r.leafCount = b) :
    ∀ t ∈ combineTrees ls rs, t.leafCount = a + b := by
  intro t ht
  rcases (combineTrees_mem_iff ls rs t).mp ht with ⟨l, hl, r, hr, rfl⟩
  simp only [CatTree.leafCount]
  rw [hls l hl, hrs r hr]

theorem buildLevelAux_leafCount (lss rss : List (List CatTree)) (base total : Nat)
    (h1 : ∀ (j : Nat) (ls : List CatTree), lss[j]? = some ls → ∀ t ∈ ls, t.leafCount = base + j)
    (h2 : ∀ (j : Nat) (rs : List CatTree), rss[j]? = some rs → ∀ t ∈ rs, t.leafCount = total - (base + j))
    (hle : ∀ (j : Nat) (ls : List CatTree), lss[j]? = some ls → base + j ≤ total) :
    ∀ t ∈ buildLevelAux lss rss, t.leafCount = total := by
  induction lss generalizing rss base with
  | nil =>
    intro t ht
    simp only [buildLevelAux, List.not_mem_nil] at ht
  | cons ls lss ih =>
    cases rss with
    | nil =>
      intro t ht
      simp only [buildLevelAux, List.not_mem_nil] at ht
    | cons rs rss =>
      intro t ht
      simp only [buildLevelAux, List.mem_append] at ht
      cases ht with
      | inl hleft =>
        have hls := h1 0 ls rfl
        have hrs := h2 0 rs rfl
        have hb := hle 0 ls rfl
        have hsum := combineTrees_leafCount ls rs (base + 0) (total - (base + 0)) hls hrs t hleft
        omega
      | inr hright =>
        refine ih rss (base + 1) ?_ ?_ ?_ t hright
        · intro j x hx
          have h := h1 (j + 1) x hx
          have heq : base + (j + 1) = (base + 1) + j := by omega
          rw [← heq]
          exact h
        · intro j x hx
          have h := h2 (j + 1) x hx
          have heq : base + (j + 1) = (base + 1) + j := by omega
          rw [← heq]
          exact h
        · intro j x hx
          have h := hle (j + 1) x hx
          omega

theorem allTrees_leafCount_invariant_aux :
    ∀ (bound : Nat) (n : Nat) (t : CatTree),
      n ≤ bound → t ∈ allTrees n → t.leafCount = n := by
  intro bound
  induction bound with
  | zero =>
    intro n t hn ht
    have hn0 : n = 0 := by omega
    subst hn0
    simp only [allTrees, List.not_mem_nil] at ht
  | succ b ih =>
    intro n t hn ht
    match n with
    | 0 => simp only [allTrees, List.not_mem_nil] at ht
    | 1 =>
      simp only [allTrees, allTreesHist, List.headD_cons, List.mem_singleton] at ht
      subst ht
      rfl
    | k + 2 =>
      simp only [allTrees, allTreesHist, List.headD_cons] at ht
      refine buildLevelAux_leafCount (allTreesHist (k + 1)) (allTreesHist (k + 1)).reverse 1 (k + 2)
        ?_ ?_ ?_ t ht
      · intro j ls hj u hu
        have hlen := allTreesHist_length (k + 1)
        have hlt : j < k + 1 := by
          by_cases h : j < k + 1
          · exact h
          · rw [List.getElem?_eq_none (by omega)] at hj
            cases hj
        have hsub : k + 1 - j ≤ b := by omega
        have heq_tree : allTrees (k + 1 - j) = ls := by
          clear hu
          induction k generalizing j with
          | zero =>
            have hj0 : j = 0 := by omega
            subst hj0
            simp only [allTreesHist, List.getElem?_cons_zero, Option.some.injEq] at hj
            simp only [allTrees, allTreesHist, List.headD_cons]
            exact hj
          | succ m ihk =>
            cases j with
            | zero =>
              simp only [allTreesHist, List.getElem?_cons_zero, Option.some.injEq] at hj
              simp only [allTrees, List.headD_cons]
              exact hj
            | succ j' =>
              simp only [allTreesHist, List.getElem?_cons_succ] at hj
              have hlen' := allTreesHist_length (m + 1)
              have hlt' : j' < m + 1 := by omega
              have hstep := ihk j' hlt' hj hlen' (by omega)
              have hsub_eq : m + 1 + 1 - (j' + 1) = m + 1 - j' := by omega
              rw [hsub_eq]
              exact hstep
        rw [← heq_tree] at hu
        have hleaf := ih (k + 1 - j) u hsub hu
        omega
      · intro j rs hj u hu
        have hlen := allTreesHist_length (k + 1)
        have hlt : j < k + 1 := by
          by_cases h : j < k + 1
          · exact h
          · rw [List.getElem?_eq_none (by rw [List.length_reverse]; omega)] at hj
            cases hj
        rw [List.getElem?_reverse (by omega)] at hj
        simp only [hlen] at hj
        have hidx_lt : k + 1 - 1 - j < k + 1 := by omega
        have hsub : j + 1 ≤ b := by omega
        have heq_tree : allTrees (j + 1) = rs := by
          clear hu
          have hgen : ∀ (m idx : Nat) (x : List CatTree),
              idx < m + 1 → (allTreesHist (m + 1))[idx]? = some x →
              allTrees (m + 1 - idx) = x := by
            intro m
            induction m with
            | zero =>
              intro idx x hidx hx
              have hidx0 : idx = 0 := by omega
              subst hidx0
              simp only [allTreesHist, List.getElem?_cons_zero, Option.some.injEq] at hx
              simp only [allTrees, allTreesHist, List.headD_cons]
              exact hx
            | succ m' ihm =>
              intro idx x hidx hx
              cases idx with
              | zero =>
                simp only [allTreesHist, List.getElem?_cons_zero, Option.some.injEq] at hx
                simp only [allTrees, List.headD_cons]
                exact hx
              | succ idx' =>
                simp only [allTreesHist, List.getElem?_cons_succ] at hx
                have hrec := ihm idx' (by omega) hx
                have hsub_eq : m' + 1 + 1 - (idx' + 1) = m' + 1 - idx' := by omega
                rw [hsub_eq]
                exact hrec
          have hres := hgen k (k + 1 - 1 - j) rs hidx_lt hj
          have hidx_eq : k + 1 - (k + 1 - 1 - j) = j + 1 := by omega
          rw [hidx_eq] at hres
          exact hres
        rw [← heq_tree] at hu
        have hleaf := ih (j + 1) u hsub hu
        omega
      · intro j ls hj
        have hlen := allTreesHist_length (k + 1)
        by_cases h : j < k + 1
        · omega
        · rw [List.getElem?_eq_none (by omega)] at hj
          cases hj

theorem allTrees_leafCount_invariant (n : Nat) (t : CatTree) (ht : t ∈ allTrees n) :
    t.leafCount = n :=
  allTrees_leafCount_invariant_aux n n t (Nat.le_refl n) ht

theorem buildLevelAux_mem (lss rss : List (List CatTree)) (idx : Nat)
    (ls rs : List CatTree) (l r : CatTree)
    (hls : lss[idx]? = some ls) (hrs : rss[idx]? = some rs)
    (hl : l ∈ ls) (hr : r ∈ rs) :
    CatTree.node l r ∈ buildLevelAux lss rss := by
  induction lss generalizing rss idx with
  | nil =>
    simp only [List.getElem?_nil] at hls
    cases hls
  | cons x lss ih =>
    cases rss with
    | nil =>
      simp only [List.getElem?_nil] at hrs
      cases hrs
    | cons y rss =>
      cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hls hrs
        subst hls; subst hrs
        simp only [buildLevelAux, List.mem_append]
        exact Or.inl ((combineTrees_mem_iff ls rs (CatTree.node l r)).mpr ⟨l, hl, r, hr, rfl⟩)
      | succ idx' =>
        simp only [List.getElem?_cons_succ] at hls hrs
        simp only [buildLevelAux, List.mem_append]
        exact Or.inr (ih rss idx' hls hrs)

theorem allTreesHist_getElem?_eq_some (n idx : Nat) (hidx : idx < n) :
    (allTreesHist n)[idx]? = some (allTrees (n - idx)) := by
  match n with
  | 0 => omega
  | 1 =>
    have h0 : idx = 0 := by omega
    subst h0
    rfl
  | k + 2 =>
    cases idx with
    | zero =>
      simp only [Nat.sub_zero, allTrees, allTreesHist, List.getElem?_cons_zero, List.headD_cons]
    | succ idx' =>
      simp only [allTreesHist, List.getElem?_cons_succ]
      have hrec := allTreesHist_getElem?_eq_some (k + 1) idx' (by omega)
      have heq : k + 2 - (idx' + 1) = k + 1 - idx' := by omega
      rw [heq]
      exact hrec

theorem allTrees_mem_node (l r : CatTree) :
    CatTree.node l r ∈ allTrees (l.leafCount + r.leafCount) := by
  have hl1 : 1 ≤ l.leafCount := leafCount_pos l
  have hr1 : 1 ≤ r.leafCount := leafCount_pos r
  have hsum_ge2 : 2 ≤ l.leafCount + r.leafCount := by omega
  obtain ⟨k, hk⟩ : ∃ k, l.leafCount + r.leafCount = k + 2 :=
    ⟨l.leafCount + r.leafCount - 2, by omega⟩
  rw [hk]
  simp only [allTrees, allTreesHist, List.headD_cons]
  have hlen := allTreesHist_length (k + 1)
  have hidx1 : r.leafCount - 1 < k + 1 := by omega
  have hfwd := allTreesHist_getElem?_eq_some (k + 1) (r.leafCount - 1) hidx1
  have hsub1 : k + 1 - (r.leafCount - 1) = l.leafCount := by omega
  rw [hsub1] at hfwd
  have hidx2 : r.leafCount - 1 < (allTreesHist (k + 1)).reverse.length := by
    rw [List.length_reverse, hlen]
    omega
  have hrev : ((allTreesHist (k + 1)).reverse)[r.leafCount - 1]? = some (allTrees r.leafCount) := by
    rw [List.getElem?_reverse hidx2]
    simp only [hlen]
    have hidx3 : k + 1 - 1 - (r.leafCount - 1) < k + 1 := by omega
    have hget := allTreesHist_getElem?_eq_some (k + 1) (k + 1 - 1 - (r.leafCount - 1)) hidx3
    have hsub2 : k + 1 - (k + 1 - 1 - (r.leafCount - 1)) = r.leafCount := by omega
    rw [hsub2] at hget
    exact hget
  exact buildLevelAux_mem (allTreesHist (k + 1)) (allTreesHist (k + 1)).reverse
    (r.leafCount - 1) (allTrees l.leafCount) (allTrees r.leafCount) l r hfwd hrev
    (allTrees_mem_node_helper l) (allTrees_mem_node_helper r)
where
  allTrees_mem_node_helper (t : CatTree) : t ∈ allTrees t.leafCount := by
    induction t with
    | leaf =>
      simp only [CatTree.leafCount, allTrees, allTreesHist, List.headD_cons, List.mem_singleton]
    | node a b iha ihb =>
      simp only [CatTree.leafCount]
      have ha1 : 1 ≤ a.leafCount := leafCount_pos a
      have hb1 : 1 ≤ b.leafCount := leafCount_pos b
      obtain ⟨k, hk⟩ : ∃ k, a.leafCount + b.leafCount = k + 2 :=
        ⟨a.leafCount + b.leafCount - 2, by omega⟩
      rw [hk]
      simp only [allTrees, allTreesHist, List.headD_cons]
      have hlen := allTreesHist_length (k + 1)
      have hidx1 : b.leafCount - 1 < k + 1 := by omega
      have hfwd := allTreesHist_getElem?_eq_some (k + 1) (b.leafCount - 1) hidx1
      have hsub1 : k + 1 - (b.leafCount - 1) = a.leafCount := by omega
      rw [hsub1] at hfwd
      have hidx2 : b.leafCount - 1 < (allTreesHist (k + 1)).reverse.length := by
        rw [List.length_reverse, hlen]
        omega
      have hrev : ((allTreesHist (k + 1)).reverse)[b.leafCount - 1]? = some (allTrees b.leafCount) := by
        rw [List.getElem?_reverse hidx2]
        simp only [hlen]
        have hidx3 : k + 1 - 1 - (b.leafCount - 1) < k + 1 := by omega
        have hget := allTreesHist_getElem?_eq_some (k + 1) (k + 1 - 1 - (b.leafCount - 1)) hidx3
        have hsub2 : k + 1 - (k + 1 - 1 - (b.leafCount - 1)) = b.leafCount := by omega
        rw [hsub2] at hget
        exact hget
      exact buildLevelAux_mem (allTreesHist (k + 1)) (allTreesHist (k + 1)).reverse
        (b.leafCount - 1) (allTrees a.leafCount) (allTrees b.leafCount) a b hfwd hrev iha ihb

theorem mem_allTrees_of_leafCount (n : Nat) (t : CatTree) (ht : t.leafCount = n) :
    t ∈ allTrees n := by
  subst ht
  exact allTrees_mem_node.allTrees_mem_node_helper t

/-! #### Рекуррентность счётчиков `cnt` и главная теорема соответствия -/

def convolveRev : List Cnt → List Cnt → Cnt
  | [], _ => zeroCnt
  | _, [] => zeroCnt
  | x :: xs, y :: ys => addCnt (step x y) (convolveRev xs ys)

theorem convolveRev_nil_right (xs : List Cnt) : convolveRev xs [] = zeroCnt := by
  cases xs <;> rfl

def cntHist : Nat → List Cnt
  | 0 => []
  | 1 => [⟨0, 1, 0⟩]
  | k + 2 =>
    let prev := cntHist (k + 1)
    convolveRev prev prev.reverse :: prev

def cnt (n : Nat) : Cnt :=
  match n with
  | 0 => zeroCnt
  | m + 1 => (cntHist (m + 1)).headD zeroCnt

theorem countCharges_buildLevelAux (lss rss : List (List CatTree)) :
    countCharges (buildLevelAux lss rss) =
      convolveRev (lss.map countCharges) (rss.map countCharges) := by
  induction lss generalizing rss with
  | nil => rfl
  | cons ls lss ih =>
    cases rss with
    | nil =>
      simp only [buildLevelAux, List.map_nil, countCharges, convolveRev_nil_right]
    | cons rs rss =>
      simp only [buildLevelAux, List.map_cons, countCharges_append,
                 countCharges_combineTrees, convolveRev, ih]

theorem allTreesHist_charges_eq_cntHist (n : Nat) :
    (allTreesHist n).map countCharges = cntHist n := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | k + 2 =>
    have ih := allTreesHist_charges_eq_cntHist (k + 1)
    dsimp only [allTreesHist, cntHist]
    rw [List.map_cons, List.cons.injEq]
    refine ⟨?_, ih⟩
    rw [countCharges_buildLevelAux, List.map_reverse, ih]

/-- ГЛАВНАЯ ТЕОРЕМА СООТВЕТСТВИЯ:
    Для любого натурального `n` распределение троичных зарядов по всем
    плоским бинарным деревьям Каталана уровня `n` в точности совпадает с `cnt n`. -/
theorem countTreeCharges_eq_cnt (n : Nat) :
    countCharges (allTrees n) = cnt n := by
  match n with
  | 0 => rfl
  | m + 1 =>
    simp only [allTrees, cnt]
    have h := allTreesHist_charges_eq_cntHist (m + 1)
    rw [← h]
    cases allTreesHist (m + 1) <;> rfl

/-- Следствие: сумма счётчиков уровня `n` равна точному числу деревьев Каталана уровня `n`. -/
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

/-- Проверка норм уровней 15..18 (совпадение с C₁₄..C₁₇). -/
theorem cnt_sums_15_to_18 :
    cntSum (cnt 15) = 2674440 ∧
    cntSum (cnt 16) = 9694845 ∧
    cntSum (cnt 17) = 35357670 ∧
    cntSum (cnt 18) = 129644790 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

end Chronogenesis.Sec44Quater

/-!
### 44-кватер. Теорема соответствия «Деревья Каталана → `cnt`» и сертификаты n = 15..18
    Самодостаточный модуль на чистом Lean 4 (`Init`), без `Mathlib` и без `sorry`.
    Отдельный файл `chronogenesis_sec44quater.lean` в корень репозитория.

    Включает:
    • Полную конструкцию списка всех бинарных деревьев Каталана `allTrees n`
      уровня `n` (число листьев) и вычислитель их троичного заряда `CatTree.charge`;
    • Комбинаторную корректность (`allTrees_leafCount_invariant`: каждое дерево
      в `allTrees n` имеет ровно `n` листьев) и полноту (`mem_allTrees_of_leafCount`:
      любое дерево с `n` листьями принадлежит `allTrees n`);
    • Точную целочисленную рекуррентность `cnt` (за `O(n²)` по структурной
      рекурсии на `Nat`);
    • Главную теорему комбинаторного соответствия `countTreeCharges_eq_cnt`:
      для ЛЮБОГО натурального `n` вектор счётчиков зарядов по всем `C_{n-1}`
      деревьям Каталана в точности равен `cnt n` (индукция по разбиениям дерева);
    • Следствие о мощности семейства деревьев `cntSum_eq_allTrees_length`
      (сумма счётчиков `cntSum (cnt n)` совпадает с числом деревьев `(allTrees n).length`);
    • Расширенные точные сертификаты уровней n = 15..18 (`C_14 .. C_17`).
-/

namespace Chronogenesis.Sec44Quater

/-! #### 1. Базовая алгебра счётчиков и троичной магмы -/

structure Cnt where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  deriving DecidableEq, Repr

def zeroCnt : Cnt := ⟨0, 0, 0⟩

def unitChargeCnt (r : Nat) : Cnt :=
  if r % 3 = 0 then ⟨1, 0, 0⟩
  else if r % 3 = 1 then ⟨0, 1, 0⟩
  else ⟨0, 0, 1⟩

def addCnt (A B : Cnt) : Cnt := ⟨A.c0 + B.c0, A.c1 + B.c1, A.c2 + B.c2⟩

def cntSum (A : Cnt) : Nat := A.c0 + A.c1 + A.c2

def op3 (a b : Nat) : Nat := (a * b + 1) % 3

def step (A B : Cnt) : Cnt :=
  { c0 := A.c1 * B.c2 + A.c2 * B.c1
    c1 := A.c0 * B.c0 + A.c0 * B.c1 + A.c0 * B.c2 + A.c1 * B.c0 + A.c2 * B.c0
    c2 := A.c1 * B.c1 + A.c2 * B.c2 }

theorem addCnt_assoc (A B C : Cnt) :
    addCnt (addCnt A B) C = addCnt A (addCnt B C) := by
  unfold addCnt
  congr 1 <;> exact Nat.add_assoc _ _ _

theorem addCnt_zero_left (A : Cnt) : addCnt zeroCnt A = A := by
  cases A; simp [addCnt, zeroCnt]

theorem addCnt_zero_right (A : Cnt) : addCnt A zeroCnt = A := by
  cases A; simp [addCnt, zeroCnt]

theorem step_zero_left (B : Cnt) : step zeroCnt B = zeroCnt := by
  simp [step, zeroCnt]

theorem step_zero_right (A : Cnt) : step A zeroCnt = zeroCnt := by
  simp [step, zeroCnt]

theorem step_add_left (A1 A2 B : Cnt) :
    step (addCnt A1 A2) B = addCnt (step A1 B) (step A2 B) := by
  unfold step addCnt
  dsimp only
  congr 1
  · simp only [Nat.add_mul]; ac_rfl
  · simp only [Nat.add_mul]; ac_rfl
  · simp only [Nat.add_mul]; ac_rfl

theorem step_add_right (A B1 B2 : Cnt) :
    step A (addCnt B1 B2) = addCnt (step A B1) (step A B2) := by
  unfold step addCnt
  dsimp only
  congr 1
  · simp only [Nat.mul_add]; ac_rfl
  · simp only [Nat.mul_add]; ac_rfl
  · simp only [Nat.mul_add]; ac_rfl

theorem unitChargeCnt_op3 (a b : Nat) (ha : a < 3) (hb : b < 3) :
    step (unitChargeCnt a) (unitChargeCnt b) = unitChargeCnt (op3 a b) := by
  have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have hb_cases : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases ha_cases with rfl | rfl | rfl <;>
  rcases hb_cases with rfl | rfl | rfl <;>
  decide

/-! #### 2. Бинарные деревья Каталана, число листьев и заряды -/

inductive CatTree where
  | leaf : CatTree
  | node : CatTree → CatTree → CatTree
  deriving DecidableEq, Repr

/-- Число листьев бинарного дерева. -/
def CatTree.leafCount : CatTree → Nat
  | .leaf => 1
  | .node l r => l.leafCount + r.leafCount

theorem CatTree.leafCount_pos (t : CatTree) : 1 ≤ t.leafCount := by
  cases t with
  | leaf => decide
  | node l r =>
    unfold CatTree.leafCount
    have hl := l.leafCount_pos
    have hr := r.leafCount_pos
    omega

/-- Заряд дерева в троичной магме `op3` (лист несёт заряд `1`). -/
def CatTree.charge : CatTree → Nat
  | .leaf => 1
  | .node l r => op3 l.charge r.charge

theorem CatTree.charge_lt_three (t : CatTree) : t.charge < 3 := by
  cases t with
  | leaf => decide
  | node l r =>
    unfold CatTree.charge op3
    exact Nat.mod_lt _ (by decide)

/-- Подсчёт вектора зарядов по произвольному списку деревьев. -/
def countCharges : List CatTree → Cnt
  | [] => zeroCnt
  | t :: ts => addCnt (unitChargeCnt t.charge) (countCharges ts)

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
    have hlt := x.charge_lt_three
    have hcases : x.charge = 0 ∨ x.charge = 1 ∨ x.charge = 2 := by omega
    have hunit : cntSum (unitChargeCnt x.charge) = 1 := by
      rcases hcases with h0 | h1 | h2
      · simp [unitChargeCnt, cntSum, h0]
      · simp [unitChargeCnt, cntSum, h1]
      · simp [unitChargeCnt, cntSum, h2]
    unfold cntSum addCnt
    dsimp only
    unfold cntSum at ih
    omega

/-- Декартово произведение списков левых и правых поддеревьев. -/
def combineTrees : List CatTree → List CatTree → List CatTree
  | [], _ => []
  | l :: ls, rs => (rs.map (fun r => CatTree.node l r)) ++ combineTrees ls rs

theorem mem_combineTrees {l r : CatTree} {ls rs : List CatTree}
    (hl : l ∈ ls) (hr : r ∈ rs) :
    CatTree.node l r ∈ combineTrees ls rs := by
  induction ls with
  | nil => simp at hl
  | cons x xs ih =>
    simp only [combineTrees, List.mem_append, List.mem_map]
    rcases List.mem_cons.mp hl with rfl | hxs
    · exact Or.inl ⟨r, hr, rfl⟩
    · exact Or.inr (ih hxs)

theorem combineTrees_leafCount {ls rs : List CatTree} {a b : Nat}
    (hls : ∀ l ∈ ls, l.leafCount = a)
    (hrs : ∀ r ∈ rs, r.leafCount = b) :
    ∀ t ∈ combineTrees ls rs, t.leafCount = a + b := by
  induction ls with
  | nil =>
    intro t ht
    simp [combineTrees] at ht
  | cons x xs ih =>
    intro t ht
    simp only [combineTrees, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨r, hr, rfl⟩ | hxs
    · unfold CatTree.leafCount
      rw [hls x (List.mem_cons_self _ _), hrs r hr]
    · exact ih (fun l hl => hls l (List.mem_cons_of_mem _ hl)) t hxs

theorem countCharges_map_node (l : CatTree) (rs : List CatTree) :
    countCharges (rs.map (fun r => CatTree.node l r)) =
    step (unitChargeCnt l.charge) (countCharges rs) := by
  induction rs with
  | nil => simp [countCharges, step_zero_right]
  | cons r rs ih =>
    simp only [List.map_cons, countCharges, ih, step_add_right]
    congr 1
    exact (unitChargeCnt_op3 l.charge r.charge l.charge_lt_three r.charge_lt_three).symm

theorem countCharges_combineTrees (ls rs : List CatTree) :
    countCharges (combineTrees ls rs) = step (countCharges ls) (countCharges rs) := by
  induction ls with
  | nil => simp [combineTrees, countCharges, step_zero_left]
  | cons l ls ih =>
    simp only [combineTrees, countCharges_append, countCharges_map_node, ih,
               countCharges, step_add_left]

/-! #### 3. Генерация всех деревьев Каталана уровня `n` через историю уровней -/

/-- Свёртка списка истории `[T_m, T_{m-1}, ..., T_1]` для построения уровня `m + 1`. -/
def buildLevelAux : List (List CatTree) → List (List CatTree) → List CatTree
  | [], _ => []
  | _, [] => []
  | l :: ls, r :: rs => combineTrees l r ++ buildLevelAux ls rs

/-- Строит список `[allTrees n, allTrees (n-1), ..., allTrees 1]`
    чистой структурной рекурсией по `n : Nat`. -/
def allTreesHist : Nat → List (List CatTree)
  | 0 => []
  | 1 => [[CatTree.leaf]]
  | k + 2 =>
    let hist := allTreesHist (k + 1)
    let cur := buildLevelAux hist hist.reverse
    cur :: hist

/-- Полный список всех бинарных деревьев Каталана с `n` листьями. -/
def allTrees : Nat → List CatTree
  | 0 => []
  | n + 1 => (allTreesHist (n + 1)).headD []

theorem allTreesHist_length : ∀ n : Nat, (allTreesHist n).length = n
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    dsimp only [allTreesHist]
    simp only [List.length_cons, allTreesHist_length (k + 1)]

/-- Вспомогательная лемма: `allTreesHist n` на позиции `idx` (считая от 0)
    содержит уровень `allTrees (n - idx)`. -/
theorem allTreesHist_getElem :
    ∀ (n idx : Nat) (h : idx < (allTreesHist n).length),
      (allTreesHist n)[idx]'h = allTrees (n - idx)
  | 0, _, h => by simp [allTreesHist] at h
  | 1, 0, _ => rfl
  | 1, idx + 1, h => by simp [allTreesHist] at h
  | k + 2, 0, _ => rfl
  | k + 2, idx + 1, h => by
    dsimp only [allTreesHist] at h ⊢
    simp only [List.getElem_cons_succ, Nat.succ_sub_succ_eq_sub]
    exact allTreesHist_getElem (k + 1) idx (Nat.lt_of_succ_lt_succ h)

theorem buildLevelAux_leafCount :
    ∀ (xs ys : List (List CatTree)) (m : Nat),
      (∀ (i : Nat) (hi : i < xs.length) (t : CatTree),
        t ∈ xs[i]'hi → t.leafCount = xs.length - i) →
      (∀ (i : Nat) (hi : i < ys.length) (t : CatTree),
        t ∈ ys[i]'hi → t.leafCount = i + 1) →
      xs.length = m →
      ys.length = m →
      ∀ t ∈ buildLevelAux xs ys, t.leafCount = m + 1
  | [], _, _, _, _, hlenx, _, t, ht => by simp [buildLevelAux] at ht
  | _ :: _, [], _, _, _, _, hleny, t, ht => by simp [buildLevelAux] at ht
  | l :: ls, r :: rs, 0, _, _, hlenx, _, _, _ => by simp at hlenx
  | l :: ls, r :: rs, m + 1, hxs, hys, hlenx, hleny, t, ht => by
    simp only [buildLevelAux, List.mem_append] at ht
    rcases ht with hcur | hrest
    · have hl0 : ∀ u ∈ l, u.leafCount = m + 1 := by
        intro u hu
        have h := hxs 0 (Nat.zero_lt_succ _) u hu
        rw [hlenx, Nat.sub_zero] at h
        exact h
      have hr0 : ∀ v ∈ r, v.leafCount = 1 := by
        intro v hv
        exact hys 0 (Nat.zero_lt_succ _) v hv
      have hsum := combineTrees_leafCount hl0 hr0 t hcur
      omega
    · have hxs' : ∀ (i : Nat) (hi : i < ls.length) (u : CatTree),
          u ∈ ls[i]'hi → u.leafCount = ls.length - i := by
        intro i hi u hu
        have h := hxs (i + 1) (Nat.succ_lt_succ hi) u hu
        simp only [List.length_cons, Nat.succ_sub_succ_eq_sub] at h
        exact h
      have hys' : ∀ (i : Nat) (hi : i < rs.length) (v : CatTree),
          v ∈ rs[i]'hi → v.leafCount = i + 1 := by
        intro i hi v hv
        have h := hys (i + 1) (Nat.succ_lt_succ hi) v hv
        omega
      simp only [List.length_cons] at hlenx hleny
      have hrec := buildLevelAux_leafCount ls rs m hxs' hys'
        (Nat.succ.inj hlenx) (Nat.succ.inj hleny) t hrest
      omega

/-- КОРРЕКТНОСТЬ КОМБИНАТОРНОЙ КОНСТРУКЦИИ:
    Для любого `n ≥ 1` каждое дерево в списке `allTrees n` имеет ровно `n` листьев. -/
theorem allTrees_leafCount_invariant :
    ∀ (n : Nat) (t : CatTree), t ∈ allTrees n → t.leafCount = n
  | 0, _, ht => by simp [allTrees] at ht
  | 1, t, ht => by
    simp only [allTrees, allTreesHist, List.headD_cons, List.mem_singleton] at ht
    subst ht
    rfl
  | k + 2, t, ht => by
    simp only [allTrees] at ht
    dsimp only [allTreesHist] at ht
    simp only [List.headD_cons] at ht
    have hlen : (allTreesHist (k + 1)).length = k + 1 := allTreesHist_length (k + 1)
    have hxs : ∀ (i : Nat) (hi : i < (allTreesHist (k + 1)).length) (u : CatTree),
        u ∈ (allTreesHist (k + 1))[i]'hi → u.leafCount = (allTreesHist (k + 1)).length - i := by
      intro i hi u hu
      rw [allTreesHist_getElem (k + 1) i hi] at hu
      rw [hlen]
      have hsub_pos : 1 ≤ (k + 1) - i := by omega
      cases hm : (k + 1) - i with
      | zero => omega
      | succ m =>
        rw [hm] at hu
        exact allTrees_leafCount_invariant (m + 1) u hu
    have hys : ∀ (i : Nat) (hi : i < (allTreesHist (k + 1)).reverse.length) (v : CatTree),
        v ∈ (allTreesHist (k + 1)).reverse[i]'hi → v.leafCount = i + 1 := by
      intro i hi v hv
      rw [List.getElem_reverse] at hv
      have hidx : (allTreesHist (k + 1)).length - 1 - i < (allTreesHist (k + 1)).length := by
        rw [List.length_reverse] at hi
        omega
      rw [allTreesHist_getElem (k + 1) _ hidx] at hv
      rw [hlen] at hv
      have hidx_eq : (k + 1) - (k + 1 - 1 - i) = i + 1 := by
        rw [List.length_reverse, hlen] at hi
        omega
      rw [hidx_eq] at hv
      exact allTrees_leafCount_invariant (i + 1) v hv
    exact buildLevelAux_leafCount
      (allTreesHist (k + 1)) (allTreesHist (k + 1)).reverse (k + 1)
      hxs hys hlen (by rw [List.length_reverse, hlen]) t ht

theorem mem_buildLevelAux :
    ∀ (xs ys : List (List CatTree)) (idx : Nat) (hix : idx < xs.length) (hiy : idx < ys.length)
      (l r : CatTree),
      l ∈ xs[idx]'hix → r ∈ ys[idx]'hiy →
      CatTree.node l r ∈ buildLevelAux xs ys
  | [], _, _, hix, _, _, _, _, _ => by simp at hix
  | _ :: _, [], _, _, hiy, _, _, _, _ => by simp at hiy
  | x :: xs, y :: ys, 0, _, _, l, r, hl, hr => by
    simp only [buildLevelAux, List.mem_append]
    exact Or.inl (mem_combineTrees hl hr)
  | x :: xs, y :: ys, idx + 1, hix, hiy, l, r, hl, hr => by
    simp only [buildLevelAux, List.mem_append]
    exact Or.inr (mem_buildLevelAux xs ys idx
      (Nat.lt_of_succ_lt_succ hix) (Nat.lt_of_succ_lt_succ hiy) l r hl hr)

/-- ПОЛНОТА КОМБИНАТОРНОЙ КОНСТРУКЦИИ:
    Любое бинарное дерево `t : CatTree` с `n` листьями гарантированно
    содержится в списке `allTrees n`. -/
theorem mem_allTrees_of_leafCount (t : CatTree) :
    t ∈ allTrees t.leafCount := by
  induction t with
  | leaf =>
    simp [CatTree.leafCount, allTrees, allTreesHist]
  | node l r ihl ihr =>
    have hlp := l.leafCount_pos
    have hrp := r.leafCount_pos
    have hsum : l.leafCount + r.leafCount ≥ 2 := by omega
    cases hn : l.leafCount + r.leafCount with
    | zero => omega
    | succ m =>
      cases m with
      | zero => omega
      | succ k =>
        unfold CatTree.leafCount
        rw [hn]
        simp only [allTrees]
        dsimp only [allTreesHist]
        simp only [List.headD_cons]
        have hlen : (allTreesHist (k + 1)).length = k + 1 := allTreesHist_length (k + 1)
        let idx := r.leafCount - 1
        have hix : idx < (allTreesHist (k + 1)).length := by
          rw [hlen]; omega
        have hiy : idx < (allTreesHist (k + 1)).reverse.length := by
          rw [List.length_reverse, hlen]; omega
        have hl_idx : l ∈ (allTreesHist (k + 1))[idx]'hix := by
          rw [allTreesHist_getElem (k + 1) idx hix]
          have heq : (k + 1) - idx = l.leafCount := by omega
          rw [heq]
          exact ihl
        have hr_idx : r ∈ (allTreesHist (k + 1)).reverse[idx]'hiy := by
          rw [List.getElem_reverse]
          have hidx2 : (allTreesHist (k + 1)).length - 1 - idx < (allTreesHist (k + 1)).length := by
            rw [hlen]; omega
          rw [allTreesHist_getElem (k + 1) _ hidx2]
          have heq : (k + 1) - ((allTreesHist (k + 1)).length - 1 - idx) = r.leafCount := by
            rw [hlen]; omega
          rw [heq]
          exact ihr
        exact mem_buildLevelAux (allTreesHist (k + 1)) (allTreesHist (k + 1)).reverse
          idx hix hiy l r hl_idx hr_idx

/-! #### 4. Точная целочисленная рекуррентность `cnt` через историю уровней -/

def convolveCntAux : List Cnt → List Cnt → Cnt
  | [], _ => zeroCnt
  | _, [] => zeroCnt
  | a :: as, b :: bs => addCnt (step a b) (convolveCntAux as bs)

def cntHist : Nat → List Cnt
  | 0 => []
  | 1 => [⟨0, 1, 0⟩]
  | k + 2 =>
    let hist := cntHist (k + 1)
    let cur := convolveCntAux hist hist.reverse
    cur :: hist

def cnt : Nat → Cnt
  | 0 => zeroCnt
  | n + 1 => (cntHist (n + 1)).headD zeroCnt

/-! #### 5. Главная теорема соответствия «Деревья Каталана → `cnt`» -/

theorem countCharges_buildLevelAux :
    ∀ (xs ys : List (List CatTree)),
      countCharges (buildLevelAux xs ys) =
      convolveCntAux (xs.map countCharges) (ys.map countCharges)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | l :: ls, r :: rs => by
    simp only [buildLevelAux, List.map_cons, convolveCntAux,
               countCharges_append, countCharges_combineTrees]
    congr 1
    exact countCharges_buildLevelAux ls rs

theorem map_reverse_comm {α β : Type} (f : α → β) (xs : List α) :
    (xs.reverse).map f = (xs.map f).reverse := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, ih]

/-- Индуктивная теорема по всей истории уровней:
    вектор зарядов каждого уровня в `allTreesHist n` равен `cntHist n`. -/
theorem allTreesHist_charges_eq_cntHist :
    ∀ n : Nat, (allTreesHist n).map countCharges = cntHist n
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    have ih := allTreesHist_charges_eq_cntHist (k + 1)
    dsimp only [allTreesHist, cntHist]
    rw [List.map_cons, List.cons.injEq]
    refine ⟨?_, ih⟩
    rw [countCharges_buildLevelAux, map_reverse_comm, ih]

/-- ГЛАВНАЯ ТЕОРЕМА СООТВЕТСТВИЯ (`countTreeCharges_eq_cnt`):
    Для ЛЮБОГО натурального числа `n` вектор счётчиков троичных зарядов
    по всем бинарным деревьям Каталана с `n` листьями в точности совпадает
    с рекуррентной функцией `cnt n`. -/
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

/-- СЛЕДСТВИЕ О НОРМЕ И ЧИСЛАХ КАТАЛАНА:
    Сумма компонент `cntSum (cnt n)` для любого `n` равна общему количеству
    деревьев Каталана `(allTrees n).length` (`= C_{n-1}`). -/
theorem cntSum_eq_allTrees_length (n : Nat) :
    cntSum (cnt n) = (allTrees n).length := by
  rw [← countTreeCharges_eq_cnt n]
  exact countCharges_sum_eq_length (allTrees n)

/-! #### 6. Расширенные точные сертификаты уровней n = 15..18 -/

/-- Уровень n = 15: сумма = C₁₄ = 2674440. -/
theorem cnt_15 : cnt 15 = ⟨823800, 987152, 863488⟩ := by decide

/-- Уровень n = 16: сумма = C₁₅ = 9694845. -/
theorem cnt_16 : cnt 16 = ⟨2867440, 3798720, 3028685⟩ := by decide

/-- Уровень n = 17: сумма = C₁₆ = 35357670. -/
theorem cnt_17 : cnt 17 = ⟨10030530, 13826628, 11500512⟩ := by decide

/-- Уровень n = 18: сумма = C₁₇ = 129644790. -/
theorem cnt_18 : cnt 18 = ⟨38595568, 49245960, 41803262⟩ := by decide

end Chronogenesis.Sec44Quater

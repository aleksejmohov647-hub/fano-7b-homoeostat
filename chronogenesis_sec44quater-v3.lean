/-!
### 44-кватер. Теорема соответствия «Деревья Каталана → `cnt`» и сертификаты n = 15..18
    Самодостаточный модуль на чистом Lean 4 (`Init`), без `Mathlib` и без `sorry`.
    Отдельный файл `chronogenesis_sec44quater.lean` в корень репозитория.

    Включает:
    • Полную конструкцию списка всех бинарных деревьев Каталана `allTrees n`
      уровня `n` (число листьев) и вычислитель их троичного заряда `CatTree.charge`;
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

/-! #### 2. Бинарные деревья Каталана и подсчёт зарядов -/

inductive CatTree where
  | leaf : CatTree
  | node : CatTree → CatTree → CatTree
  deriving DecidableEq, Repr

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
    have hunit : cntSum (unitChargeCnt x.charge) = 1 := by
      have hlt := x.charge_lt_three
      have hcases : x.charge = 0 ∨ x.charge = 1 ∨ x.charge = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · simp [unitChargeCnt, cntSum, h0]
      · simp [unitChargeCnt, cntSum, h1]
      · simp [unitChargeCnt, cntSum, h2]
    unfold cntSum addCnt at ih ⊢
    dsimp only at ih ⊢
    omega

/-- Декартово произведение списков левых и правых поддеревьев. -/
def combineTrees : List CatTree → List CatTree → List CatTree
  | [], _ => []
  | l :: ls, rs => (rs.map (fun r => CatTree.node l r)) ++ combineTrees ls rs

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
    cases h_all : allTreesHist (m + 1) with
    | nil =>
      rw [h_all] at h
      simp at h
    | cons hd tl =>
      rw [h_all] at h
      simp only [List.map_cons] at h
      cases h_cnt : cntHist (m + 1) with
      | nil =>
        rw [h_cnt] at h
        simp at h
      | cons chd ctl =>
        rw [h_cnt] at h
        simp only [List.cons.injEq] at h
        simp only [List.headD_cons]
        exact h.1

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

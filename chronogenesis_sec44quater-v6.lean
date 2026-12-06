/-!
### 44-кватер. Теорема соответствия «Деревья Каталана → cnt» и сертификаты n = 15..18
    Самодостаточный модуль на чистом Lean 4 (`Init`), без `Mathlib` и без `sorry`.
    Отдельный файл `chronogenesis_sec44quater.lean` в корень репозитория.

    Включает:
    • Индуктивный тип плоских бинарных деревьев `CatTree`, число листьев `leafCount`
      и вычисление троичного заряда `charge` по магме `op3`;
    • Конструктивный генератор всех деревьев Каталана уровня `n` (`allTrees n`)
      через структурную рекурсию по списку историй уровней `allTreesHist`;
    • Комбинаторную корректность и полноту генератора:
      `t ∈ allTrees n ↔ n ≥ 1 ∧ t.leafCount = n` (`allTrees_leafCount_invariant`
      и `mem_allTrees_of_leafCount`);
    • Главную теорему соответствия `countTreeCharges_eq_cnt`:
      для любого натурального n вектор счётчиков зарядов всех деревьев уровня n
      в точности совпадает с рекуррентной функцией `cnt n`;
    • Следствие `cntSum_eq_allTrees_length`: сумма счётчиков равна числу деревьев C_{n-1};
    • Расширенные сертификаты уровней n = 15..18 (вплоть до C₁₇ = 129 644 790).
-/

namespace Chronogenesis.Sec44Quater

/-- Тройка целочисленных счётчиков (заряд 0, заряд 1, заряд 2). -/
structure Cnt where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  deriving DecidableEq, Repr

def zeroCnt : Cnt := ⟨0, 0, 0⟩

def addCnt (A B : Cnt) : Cnt := ⟨A.c0 + B.c0, A.c1 + B.c1, A.c2 + B.c2⟩

def cntSum (A : Cnt) : Nat := A.c0 + A.c1 + A.c2

/-- Универсальная троичная магма: `a ⊙₁ b = (a * b + 1) % 3`. -/
def op3 (a b : Nat) : Nat := (a * b + 1) % 3

/-- Билинейный оператор эволюции счётчиков `T(A, B)`. -/
def step (A B : Cnt) : Cnt :=
  { c0 := A.c1 * B.c2 + A.c2 * B.c1
    c1 := A.c0 * B.c0 + A.c0 * B.c1 + A.c0 * B.c2 + A.c1 * B.c0 + A.c2 * B.c0
    c2 := A.c1 * B.c1 + A.c2 * B.c2 }

/-! #### 1. Плоские бинарные деревья Каталана и их троичный заряд -/

/-- Плоское бинарное дерево с немаркированными листьями. -/
inductive CatTree where
  | leaf : CatTree
  | node : CatTree → CatTree → CatTree
  deriving DecidableEq, Repr

/-- Число листьев в дереве. -/
def CatTree.leafCount : CatTree → Nat
  | .leaf => 1
  | .node l r => l.leafCount + r.leafCount

theorem CatTree.leafCount_pos : ∀ t : CatTree, 1 ≤ t.leafCount
  | .leaf => Nat.le_refl 1
  | .node l r => by
    simp only [CatTree.leafCount]
    have hl := l.leafCount_pos
    have hr := r.leafCount_pos
    omega

/-- Троичный заряд дерева: лист имеет заряд 1, узел вычисляется по `op3`. -/
def CatTree.charge : CatTree → Nat
  | .leaf => 1
  | .node l r => op3 l.charge r.charge

theorem op3_lt_three (a b : Nat) : op3 a b < 3 :=
  Nat.mod_lt _ (by decide)

theorem CatTree.charge_lt_three : ∀ t : CatTree, t.charge < 3
  | .leaf => by decide
  | .node l r => op3_lt_three l.charge r.charge

/-- Единичный вектор счётчика для одного заряда `r`. -/
def unitChargeCnt (r : Nat) : Cnt :=
  match r % 3 with
  | 0 => ⟨1, 0, 0⟩
  | 1 => ⟨0, 1, 0⟩
  | _ => ⟨0, 0, 1⟩

theorem unitChargeCnt_eq_of_lt {r : Nat} (hr : r < 3) :
    (r = 0 ∧ unitChargeCnt r = ⟨1, 0, 0⟩) ∨
    (r = 1 ∧ unitChargeCnt r = ⟨0, 1, 0⟩) ∨
    (r = 2 ∧ unitChargeCnt r = ⟨0, 0, 1⟩) := by
  match r with
  | 0 => left; exact ⟨rfl, rfl⟩
  | 1 => right; left; exact ⟨rfl, rfl⟩
  | 2 => right; right; exact ⟨rfl, rfl⟩
  | n + 3 => omega

theorem unitChargeCnt_op3 {a b : Nat} (ha : a < 3) (hb : b < 3) :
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
  | n + 3, _ => omega
  | _, m + 3 => omega

/-! #### 2. Счётчик зарядов списка деревьев и билинейность `step` -/

/-- Подсчёт вектора зарядов по произвольному списку деревьев. -/
def countCharges : List CatTree → Cnt
  | [] => zeroCnt
  | t :: ts => addCnt (unitChargeCnt t.charge) (countCharges ts)

theorem countCharges_append : ∀ xs ys : List CatTree,
    countCharges (xs ++ ys) = addCnt (countCharges xs) (countCharges ys)
  | [], ys => by
    simp only [List.nil_append, countCharges, addCnt, zeroCnt, Nat.zero_add]
  | x :: xs, ys => by
    simp only [List.cons_append, countCharges, countCharges_append xs ys, addCnt]
    congr 1 <;> omega

theorem countCharges_sum_eq_length : ∀ xs : List CatTree,
    cntSum (countCharges xs) = xs.length
  | [] => rfl
  | x :: xs => by
    have ih := countCharges_sum_eq_length xs
    simp only [countCharges, List.length_cons]
    have hcases := unitChargeCnt_eq_of_lt x.charge_lt_three
    rcases hcases with ⟨_, h0⟩ | ⟨_, h1⟩ | ⟨_, h2⟩
    · rw [h0]
      unfold cntSum addCnt
      dsimp only
      unfold cntSum at ih
      omega
    · rw [h1]
      unfold cntSum addCnt
      dsimp only
      unfold cntSum at ih
      omega
    · rw [h2]
      unfold cntSum addCnt
      dsimp only
      unfold cntSum at ih
      omega

theorem addCnt_zero_right (A : Cnt) : addCnt A zeroCnt = A := by
  unfold addCnt zeroCnt
  simp only [Nat.add_zero]

theorem addCnt_zero_left (A : Cnt) : addCnt zeroCnt A = A := by
  unfold addCnt zeroCnt
  simp only [Nat.zero_add]

theorem addCnt_comm (A B : Cnt) : addCnt A B = addCnt B A := by
  unfold addCnt
  congr 1 <;> omega

theorem addCnt_assoc (A B C : Cnt) :
    addCnt (addCnt A B) C = addCnt A (addCnt B C) := by
  unfold addCnt
  congr 1 <;> omega

theorem step_zero_left (B : Cnt) : step zeroCnt B = zeroCnt := by
  unfold step zeroCnt
  simp only [Nat.zero_mul, Nat.add_zero]

theorem step_zero_right (A : Cnt) : step A zeroCnt = zeroCnt := by
  unfold step zeroCnt
  simp only [Nat.mul_zero, Nat.add_zero]

theorem step_add_left (A₁ A₂ B : Cnt) :
    step (addCnt A₁ A₂) B = addCnt (step A₁ B) (step A₂ B) := by
  unfold step addCnt
  dsimp only
  congr 1 <;> simp only [Nat.add_mul] <;> omega

theorem step_add_right (A B₁ B₂ : Cnt) :
    step A (addCnt B₁ B₂) = addCnt (step A B₁) (step A B₂) := by
  unfold step addCnt
  dsimp only
  congr 1 <;> simp only [Nat.mul_add] <;> omega

/-- Декартово произведение двух списков деревьев через конструктор `.node`. -/
def combineTrees (ls rs : List CatTree) : List CatTree :=
  match ls with
  | [] => []
  | l :: ls' => (rs.map (fun r => CatTree.node l r)) ++ combineTrees ls' rs

theorem countCharges_map_node (l : CatTree) : ∀ rs : List CatTree,
    countCharges (rs.map (fun r => CatTree.node l r)) =
      step (unitChargeCnt l.charge) (countCharges rs)
  | [] => by
    simp only [List.map_nil, countCharges, step_zero_right]
  | r :: rs => by
    simp only [List.map_cons, countCharges, CatTree.charge]
    rw [unitChargeCnt_op3 l.charge_lt_three r.charge_lt_three]
    rw [countCharges_map_node l rs]
    rw [step_add_right]

theorem countCharges_combineTrees : ∀ (ls rs : List CatTree),
    countCharges (combineTrees ls rs) = step (countCharges ls) (countCharges rs)
  | [], rs => by
    simp only [combineTrees, countCharges, step_zero_left]
  | l :: ls', rs => by
    simp only [combineTrees, countCharges]
    rw [countCharges_append, countCharges_map_node, countCharges_combineTrees ls' rs]
    rw [step_add_left]

/-! #### 3. Конструктивный генератор деревьев Каталана и рекуррентность `cnt` -/

/-- Вспомогательная свёртка списков деревьев по паре историй `fwd` и `rev`. -/
def buildLevelAux : List (List CatTree) → List (List CatTree) → List CatTree
  | [], _ => []
  | _, [] => []
  | ls :: lrest, rs :: rrest => combineTrees ls rs ++ buildLevelAux lrest rrest

/-- История списков всех деревьев Каталана `[allTrees n, ..., allTrees 1]`. -/
def allTreesHist : Nat → List (List CatTree)
  | 0 => []
  | 1 => [[.leaf]]
  | k + 2 =>
    let prev := allTreesHist (k + 1)
    let cur := buildLevelAux prev prev.reverse
    cur :: prev

/-- Список всех плоских бинарных деревьев с `n` листьями. -/
def allTrees (n : Nat) : List CatTree :=
  match n with
  | 0 => []
  | m + 1 => (allTreesHist (m + 1)).headD []

/-- Вспомогательная целочисленная свёртка счётчиков по паре историй. -/
def convolveAux : List Cnt → List Cnt → Cnt
  | [], _ => zeroCnt
  | _, [] => zeroCnt
  | a :: arest, b :: brest => addCnt (step a b) (convolveAux arest brest)

/-- История векторов счётчиков `[cnt n, ..., cnt 1]`. -/
def cntHist : Nat → List Cnt
  | 0 => []
  | 1 => [⟨0, 1, 0⟩]
  | k + 2 =>
    let prev := cntHist (k + 1)
    let cur := convolveAux prev prev.reverse
    cur :: prev

/-- Рекуррентный счётчик зарядов уровня `n`. -/
def cnt (n : Nat) : Cnt :=
  match n with
  | 0 => zeroCnt
  | m + 1 => (cntHist (m + 1)).headD zeroCnt

/-! #### 4. Комбинаторная корректность и полнота `allTrees` -/

theorem mem_combineTrees_iff {t : CatTree} {ls rs : List CatTree} :
    t ∈ combineTrees ls rs ↔ ∃ l r, l ∈ ls ∧ r ∈ rs ∧ t = .node l r := by
  induction ls with
  | nil =>
    simp only [combineTrees, List.not_mem_nil, false_and, exists_false]
  | cons l ls' ih =>
    simp only [combineTrees, List.mem_append, List.mem_map, List.mem_cons]
    constructor
    · rintro (⟨r, hr, rfl⟩ | hmem)
      · exact ⟨l, r, Or.inl rfl, hr, rfl⟩
      · obtain ⟨l', r', hl', hr', rfl⟩ := ih.mp hmem
        exact ⟨l', r', Or.inr hl', hr', rfl⟩
    · rintro ⟨l', r', rfl | hl', hr', rfl⟩
      · exact Or.inl ⟨r', hr', rfl⟩
      · exact Or.inr (ih.mpr ⟨l', r', hl', hr', rfl⟩)

theorem buildLevelAux_leafCount :
    ∀ (fwd rev : List (List CatTree)) (n : Nat),
      (∀ i (ls : List CatTree), fwd[i]? = some ls → ∀ t ∈ ls, t.leafCount = i + 1) →
      (∀ j (rs : List CatTree), rev[j]? = some rs → ∀ t ∈ rs, t.leafCount = n - (j + 1)) →
      (∀ k, k < fwd.length → k + 1 < n) →
      ∀ t ∈ buildLevelAux fwd rev, t.leafCount = n
  | [], _, _, _, _, _, _, ht => by
    simp only [buildLevelAux, List.not_mem_nil] at ht
  | _ :: _, [], _, _, _, _, _, ht => by
    simp only [buildLevelAux, List.not_mem_nil] at ht
  | ls :: lrest, rs :: rrest, n, hfwd, hrev, hlt, t, ht => by
    simp only [buildLevelAux, List.mem_append] at ht
    rcases ht with h1 | h2
    · obtain ⟨l, r, hl, hr, rfl⟩ := mem_combineTrees_iff.mp h1
      have hlc := hfwd 0 ls rfl l hl
      have hrc := hrev 0 rs rfl r hr
      have hn : 1 < n := hlt 0 (Nat.zero_lt_succ _)
      simp only [CatTree.leafCount]
      omega
    · refine buildLevelAux_leafCount lrest rrest n ?_ ?_ ?_ t h2
      · intro i ls' hi
        exact hfwd (i + 1) ls' hi
      · intro j rs' hj
        exact hrev (j + 1) rs' hj
      · intro k hk
        exact hlt (k + 1) (Nat.succ_lt_succ hk)

theorem allTreesHist_length : ∀ n : Nat, (allTreesHist n).length = n
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    simp only [allTreesHist, List.length_cons, allTreesHist_length (k + 1)]

theorem allTreesHist_getElem? :
    ∀ (n i : Nat) (ls : List CatTree),
      (allTreesHist n)[i]? = some ls → i < n ∧ ls = allTrees (n - i)
  | 0, _, _, h => by simp only [allTreesHist, List.getElem?_nil] at h; cases h
  | 1, 0, ls, h => by
    simp only [allTreesHist, List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨Nat.zero_lt_one, rfl⟩
  | 1, i + 1, _, h => by
    simp only [allTreesHist, List.getElem?_cons_succ, List.getElem?_nil] at h
    cases h
  | k + 2, 0, ls, h => by
    simp only [allTreesHist, List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    refine ⟨Nat.zero_lt_succ _, ?_⟩
    simp only [Nat.sub_zero, allTrees, allTreesHist, List.headD_cons]
  | k + 2, i + 1, ls, h => by
    simp only [allTreesHist, List.getElem?_cons_succ] at h
    obtain ⟨hi, hls⟩ := allTreesHist_getElem? (k + 1) i ls h
    refine ⟨Nat.succ_lt_succ hi, ?_⟩
    have hsub : k + 2 - (i + 1) = k + 1 - i := by omega
    rw [hsub]
    exact hls

theorem allTreesHist_reverse_getElem? :
    ∀ (n j : Nat) (rs : List CatTree),
      (allTreesHist n).reverse[j]? = some rs → j < n ∧ rs = allTrees (j + 1)
  | n, j, rs, h => by
    have hlen : (allTreesHist n).length = n := allTreesHist_length n
    have hj : j < (allTreesHist n).reverse.length := by
      cases hopt : (allTreesHist n).reverse[j]? with
      | none => rw [hopt] at h; cases h
      | some _ => exact List.lt_of_getElem?_eq_some hopt
    rw [List.length_reverse, hlen] at hj
    have hrev_eq : (allTreesHist n).reverse[j]? = (allTreesHist n)[n - 1 - j]? := by
      rw [List.getElem?_reverse (by omega)]
      simp only [hlen]
    rw [hrev_eq] at h
    obtain ⟨_, hrs⟩ := allTreesHist_getElem? n (n - 1 - j) rs h
    have hsub : n - (n - 1 - j) = j + 1 := by omega
    rw [hsub] at hrs
    exact ⟨hj, hrs⟩

/-- Инвариант: каждое дерево, сгенерированное в `allTrees n`, имеет ровно `n` листьев. -/
theorem allTrees_leafCount_invariant :
    ∀ (n : Nat) (t : CatTree), t ∈ allTrees n → t.leafCount = n
  | 0, _, ht => by simp only [allTrees, List.not_mem_nil] at ht
  | 1, t, ht => by
    simp only [allTrees, allTreesHist, List.headD_cons, List.mem_singleton] at ht
    subst ht
    rfl
  | k + 2, t, ht => by
    simp only [allTrees, allTreesHist, List.headD_cons] at ht
    refine buildLevelAux_leafCount (allTreesHist (k + 1)) (allTreesHist (k + 1)).reverse (k + 2)
      ?_ ?_ ?_ t ht
    · intro i ls hi
      obtain ⟨_, rfl⟩ := allTreesHist_getElem? (k + 1) i ls hi
      exact allTrees_leafCount_invariant (k + 1 - i)
    · intro j rs hj
      obtain ⟨_, rfl⟩ := allTreesHist_reverse_getElem? (k + 1) j rs hj
      exact allTrees_leafCount_invariant (j + 1)
    · intro idx hidx
      rw [allTreesHist_length] at hidx
      omega

theorem mem_buildLevelAux_of_getElem? :
    ∀ (fwd rev : List (List CatTree)) (idx : Nat) (ls rs : List CatTree) (t : CatTree),
      fwd[idx]? = some ls →
      rev[idx]? = some rs →
      t ∈ combineTrees ls rs →
      t ∈ buildLevelAux fwd rev
  | [], _, idx, _, _, _, hfwd, _, _ => by simp only [List.getElem?_nil] at hfwd; cases hfwd
  | _ :: _, [], idx, _, _, _, _, hrev, _ => by simp only [List.getElem?_nil] at hrev; cases hrev
  | ls :: _, rs :: _, 0, ls', rs', t, hfwd, hrev, ht => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hfwd hrev
    subst hfwd; subst hrev
    simp only [buildLevelAux, List.mem_append]
    exact Or.inl ht
  | _ :: lrest, _ :: rrest, idx + 1, ls', rs', t, hfwd, hrev, ht => by
    simp only [List.getElem?_cons_succ] at hfwd hrev
    simp only [buildLevelAux, List.mem_append]
    exact Or.inr (mem_buildLevelAux_of_getElem? lrest rrest idx ls' rs' t hfwd hrev ht)

theorem allTreesHist_getElem?_exact :
    ∀ (n idx : Nat), idx < n → (allTreesHist n)[idx]? = some (allTrees (n - idx))
  | 0, _, h => by omega
  | 1, 0, _ => rfl
  | 1, idx + 1, h => by omega
  | k + 2, 0, _ => by
    simp only [allTreesHist, List.getElem?_cons_zero, Nat.sub_zero, allTrees, List.headD_cons]
  | k + 2, idx + 1, h => by
    simp only [allTreesHist, List.getElem?_cons_succ]
    have hsub : k + 2 - (idx + 1) = k + 1 - idx := by omega
    rw [hsub]
    exact allTreesHist_getElem?_exact (k + 1) idx (by omega)

theorem allTreesHist_reverse_getElem?_exact :
    ∀ (n idx : Nat), idx < n → (allTreesHist n).reverse[idx]? = some (allTrees (idx + 1))
  | n, idx, h => by
    have hlen : (allTreesHist n).length = n := allTreesHist_length n
    have hrev : (allTreesHist n).reverse[idx]? = (allTreesHist n)[n - 1 - idx]? := by
      rw [List.getElem?_reverse (by omega)]
      simp only [hlen]
    rw [hrev, allTreesHist_getElem?_exact n (n - 1 - idx) (by omega)]
    have hsub : n - (n - 1 - idx) = idx + 1 := by omega
    rw [hsub]

/-- Полнота генератора: любое бинарное дерево `t` с `n` листьями содержится в `allTrees n`. -/
theorem mem_allTrees_of_leafCount :
    ∀ (n : Nat) (t : CatTree), t.leafCount = n → t ∈ allTrees n
  | 0, t, ht => by
    have hpos := t.leafCount_pos
    omega
  | 1, .leaf, _ => by
    simp only [allTrees, allTreesHist, List.headD_cons, List.mem_singleton]
  | 1, .node l r, ht => by
    simp only [CatTree.leafCount] at ht
    have hl := l.leafCount_pos
    have hr := r.leafCount_pos
    omega
  | k + 2, .leaf, ht => by
    simp only [CatTree.leafCount] at ht
    omega
  | k + 2, .node l r, ht => by
    simp only [CatTree.leafCount] at ht
    have hl_pos := l.leafCount_pos
    have hr_pos := r.leafCount_pos
    have hl_mem := mem_allTrees_of_leafCount l.leafCount l rfl
    have hr_mem := mem_allTrees_of_leafCount r.leafCount r rfl
    let idx := r.leafCount - 1
    have hidx : idx < k + 1 := by omega
    have hsub_l : k + 1 - idx = l.leafCount := by omega
    have hadd_r : idx + 1 = r.leafCount := by omega
    have hfwd := allTreesHist_getElem?_exact (k + 1) idx hidx
    rw [hsub_l] at hfwd
    have hrev := allTreesHist_reverse_getElem?_exact (k + 1) idx hidx
    rw [hadd_r] at hrev
    have hcomb : CatTree.node l r ∈ combineTrees (allTrees l.leafCount) (allTrees r.leafCount) :=
      mem_combineTrees_iff.mpr ⟨l, r, hl_mem, hr_mem, rfl⟩
    simp only [allTrees, allTreesHist, List.headD_cons]
    exact mem_buildLevelAux_of_getElem? (allTreesHist (k + 1)) (allTreesHist (k + 1)).reverse
      idx (allTrees l.leafCount) (allTrees r.leafCount) (.node l r) hfwd hrev hcomb

/-! #### 5. Главная теорема соответствия: `countCharges (allTrees n) = cnt n` -/

theorem countCharges_buildLevelAux :
    ∀ (fwd rev : List (List CatTree)),
      countCharges (buildLevelAux fwd rev) =
        convolveAux (fwd.map countCharges) (rev.map countCharges)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | ls :: lrest, rs :: rrest => by
    simp only [buildLevelAux, List.map_cons, convolveAux]
    rw [countCharges_append, countCharges_combineTrees, countCharges_buildLevelAux lrest rrest]

theorem map_countCharges_reverse :
    ∀ xss : List (List CatTree),
      (xss.reverse).map countCharges = (xss.map countCharges).reverse :=
  List.map_reverse

theorem allTreesHist_charges_eq_cntHist :
    ∀ n : Nat, (allTreesHist n).map countCharges = cntHist n
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    have ih := allTreesHist_charges_eq_cntHist (k + 1)
    dsimp only [allTreesHist, cntHist]
    rw [List.map_cons, List.cons.injEq]
    refine ⟨?_, ih⟩
    rw [countCharges_buildLevelAux, map_countCharges_reverse, ih]

/-- ГЛАВНАЯ ТЕОРЕМА СООТВЕТСТВИЯ: для любого натурального `n` вектор троичных
    зарядов всех деревьев Каталана уровня `n` в точности равен `cnt n`. -/
theorem countTreeCharges_eq_cnt :
    ∀ n : Nat, countCharges (allTrees n) = cnt n
  | 0 => rfl
  | m + 1 => by
    have h := allTreesHist_charges_eq_cntHist (m + 1)
    simp only [allTrees, cnt]
    rw [← h]
    cases allTreesHist (m + 1) with
    | nil =>
      simp only [List.map_nil, List.headD_nil]
      rfl
    | cons hd tl =>
      simp only [List.map_cons, List.headD_cons]

/-- СЛЕДСТВИЕ О ЧИСЛЕ ДЕРЕВЬЕВ: сумма счётчиков уровня `n` в точности равна
    числу плоских бинарных деревьев с `n` листьями (числу Каталана C_{n-1}). -/
theorem cntSum_eq_allTrees_length (n : Nat) :
    cntSum (cnt n) = (allTrees n).length := by
  rw [← countTreeCharges_eq_cnt n]
  exact countCharges_sum_eq_length (allTrees n)

/-! #### 6. Расширенные сертификаты уровней n = 15..18 (вплоть до C₁₇) -/

/-- Уровень n = 15: сумма = C₁₄ = 2 674 440. -/
theorem cnt_15 :
    cnt 15 = ⟨696504, 1020264, 957672⟩ ∧ cntSum (cnt 15) = 2674440 := by
  refine ⟨?_, ?_⟩ <;> decide

/-- Уровень n = 16: сумма = C₁₅ = 9 694 845. -/
theorem cnt_16 :
    cnt 16 = ⟨2467960, 3602576, 3624309⟩ ∧ cntSum (cnt 16) = 9694845 := by
  refine ⟨?_, ?_⟩ <;> decide

/-- Уровень n = 17: сумма = C₁₆ = 35 357 670. -/
theorem cnt_17 :
    cnt 17 = ⟨8923890, 12953140, 13480640⟩ ∧ cntSum (cnt 17) = 35357670 := by
  refine ⟨?_, ?_⟩ <;> decide

/-- Уровень n = 18: сумма = C₁₇ = 129 644 790. -/
theorem cnt_18 :
    cnt 18 = ⟨32744104, 47177608, 49723078⟩ ∧ cntSum (cnt 18) = 129644790 := by
  refine ⟨?_, ?_⟩ <;> decide

end Chronogenesis.Sec44Quater

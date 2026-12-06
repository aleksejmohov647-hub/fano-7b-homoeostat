/-!
### 44-кватер. Теорема соответствия «Деревья Каталана → `cnt`»
    и расширенные сертификаты уровней n = 15..18
    Самодостаточный модуль на чистом Lean 4 (`Init`), без `Mathlib` и без `sorry`.

    Включает:
    • Индуктивный тип бинарных деревьев `CatTree` и функцию заряда `CatTree.charge` в `op3`;
    • Конструктивное порождение всех деревьев Каталана уровня `n` (`allTrees n`);
    • Доказательство комбинаторного инварианта `allTrees_leafCount_invariant`:
      каждое дерево `t ∈ allTrees n` имеет ровно `n` листьев;
    • Доказательство комбинаторной полноты `mem_allTrees_of_leafCount`:
      каждое дерево `t : CatTree` с `n` листьями содержится в `allTrees n`;
    • Доказательство билинейности оператора `step` по сложению счётчиков;
    • Главную теорему соответствия `countTreeCharges_eq_cnt`: для всех `n : Nat`
      вектор зарядов всех деревьев уровня `n` равен `cnt n`;
    • Следствие `cntSum_eq_allTrees_length`: сумма счётчиков равна числу деревьев `C_{n-1}`;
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

/-! #### Рекуррентность счётчиков (O(n²)) -/

def convolveRev : List Cnt → List Cnt → Cnt
  | [], _ => zeroCnt
  | _, [] => zeroCnt
  | x :: xs, y :: ys => addCnt (step x y) (convolveRev xs ys)

def cntHist : Nat → List Cnt
  | 0 => []
  | 1 => [⟨0, 1, 0⟩]
  | k + 2 =>
    let prev := cntHist (k + 1)
    let cur := convolveRev prev prev.reverse
    cur :: prev

def cnt (n : Nat) : Cnt :=
  match n with
  | 0 => zeroCnt
  | m + 1 => (cntHist (m + 1)).headD zeroCnt

/-! #### Плоские бинарные деревья Каталана и их заряды -/

inductive CatTree where
  | leaf : CatTree
  | node : CatTree → CatTree → CatTree
  deriving DecidableEq, Repr

def CatTree.leafCount : CatTree → Nat
  | .leaf => 1
  | .node l r => l.leafCount + r.leafCount

theorem CatTree.leafCount_pos (t : CatTree) : 1 ≤ t.leafCount := by
  induction t with
  | leaf => exact Nat.le_refl 1
  | node l r ihl ihr =>
    simp only [CatTree.leafCount]
    omega

def CatTree.charge : CatTree → Nat
  | .leaf => 1
  | .node l r => op3 l.charge r.charge

theorem CatTree.charge_lt_three (t : CatTree) : t.charge < 3 := by
  cases t with
  | leaf => decide
  | node l r =>
    simp only [CatTree.charge, op3]
    exact Nat.mod_lt _ (by decide)

def unitChargeCnt (r : Nat) : Cnt :=
  if r % 3 = 0 then ⟨1, 0, 0⟩
  else if r % 3 = 1 then ⟨0, 1, 0⟩
  else ⟨0, 0, 1⟩

theorem unitChargeCnt_op3 (a b : Nat) (ha : a < 3) (hb : b < 3) :
    unitChargeCnt (op3 a b) = step (unitChargeCnt a) (unitChargeCnt b) := by
  have h : ∀ x y : Nat, x < 3 → y < 3 →
      unitChargeCnt (op3 x y) = step (unitChargeCnt x) (unitChargeCnt y) := by
    decide
  exact h a b ha hb

def countCharges : List CatTree → Cnt
  | [] => zeroCnt
  | t :: ts => addCnt (unitChargeCnt t.charge) (countCharges ts)

theorem countCharges_append (xs ys : List CatTree) :
    countCharges (xs ++ ys) = addCnt (countCharges xs) (countCharges ys) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, countCharges, zeroCnt, addCnt, Nat.zero_add]
  | cons x xs ih =>
    simp only [List.cons_append, countCharges, ih, addCnt, Nat.add_assoc]

theorem countCharges_sum_eq_length (xs : List CatTree) :
    cntSum (countCharges xs) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hlt := x.charge_lt_three
    have hcases : x.charge % 3 = 0 ∨ x.charge % 3 = 1 ∨ x.charge % 3 = 2 := by omega
    simp only [countCharges, List.length_cons]
    rcases hcases with h0 | h1 | h2
    · have hu : unitChargeCnt x.charge = ⟨1, 0, 0⟩ := by simp [unitChargeCnt, h0]
      rw [hu]
      unfold cntSum addCnt
      dsimp only
      unfold cntSum at ih
      omega
    · have hu : unitChargeCnt x.charge = ⟨0, 1, 0⟩ := by simp [unitChargeCnt, h1]
      rw [hu]
      unfold cntSum addCnt
      dsimp only
      unfold cntSum at ih
      omega
    · have hu : unitChargeCnt x.charge = ⟨0, 0, 1⟩ := by simp [unitChargeCnt, h2]
      rw [hu]
      unfold cntSum addCnt
      dsimp only
      unfold cntSum at ih
      omega

/-! #### Алгебраические леммы дистрибутивности для `step` -/

theorem addCnt_zero_left (A : Cnt) : addCnt zeroCnt A = A := by
  simp only [addCnt, zeroCnt, Nat.zero_add]

theorem addCnt_zero_right (A : Cnt) : addCnt A zeroCnt = A := by
  simp only [addCnt, zeroCnt, Nat.add_zero]

theorem addCnt_assoc (A B C : Cnt) : addCnt (addCnt A B) C = addCnt A (addCnt B C) := by
  simp only [addCnt, Nat.add_assoc]

theorem step_zero_left (B : Cnt) : step zeroCnt B = zeroCnt := by
  simp only [step, zeroCnt, Nat.zero_mul, Nat.add_zero]

theorem step_zero_right (A : Cnt) : step A zeroCnt = zeroCnt := by
  simp only [step, zeroCnt, Nat.mul_zero, Nat.add_zero]

theorem step_add_left (A₁ A₂ B : Cnt) :
    step (addCnt A₁ A₂) B = addCnt (step A₁ B) (step A₂ B) := by
  simp only [step, addCnt, Nat.add_mul]
  congr 1 <;> omega

theorem step_add_right (A B₁ B₂ : Cnt) :
    step A (addCnt B₁ B₂) = addCnt (step A B₁) (step A B₂) := by
  simp only [step, addCnt, Nat.mul_add]
  congr 1 <;> omega

/-! #### Декартово произведение деревьев и билинейность -/

def pairWithLeft (l : CatTree) : List CatTree → List CatTree
  | [] => []
  | r :: rs => CatTree.node l r :: pairWithLeft l rs

def combineTrees : List CatTree → List CatTree → List CatTree
  | [], _ => []
  | l :: ls, rs => pairWithLeft l rs ++ combineTrees ls rs

theorem countCharges_pairWithLeft (l : CatTree) (rs : List CatTree) :
    countCharges (pairWithLeft l rs) = step (unitChargeCnt l.charge) (countCharges rs) := by
  induction rs with
  | nil =>
    simp only [pairWithLeft, countCharges, step_zero_right]
  | cons r rs ih =>
    simp only [pairWithLeft, countCharges, CatTree.charge]
    rw [unitChargeCnt_op3 l.charge r.charge l.charge_lt_three r.charge_lt_three]
    rw [ih, step_add_right]

theorem countCharges_combineTrees (ls rs : List CatTree) :
    countCharges (combineTrees ls rs) = step (countCharges ls) (countCharges rs) := by
  induction ls with
  | nil =>
    simp only [combineTrees, countCharges, step_zero_left]
  | cons l ls ih =>
    simp only [combineTrees, countCharges]
    rw [countCharges_append, countCharges_pairWithLeft, ih, step_add_left]

/-! #### Порождение всех деревьев Каталана уровня `n` -/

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

def allTrees (n : Nat) : List CatTree :=
  match n with
  | 0 => []
  | m + 1 => (allTreesHist (m + 1)).headD []

/-! #### Комбинаторная корректность и полнота `allTrees n` -/

theorem mem_pairWithLeft {l r : CatTree} {rs : List CatTree} (hr : r ∈ rs) :
    CatTree.node l r ∈ pairWithLeft l rs := by
  induction rs with
  | nil => cases hr
  | cons r₀ rs ih =>
    simp only [pairWithLeft, List.mem_cons] at hr ⊢
    rcases hr with rfl | hr
    · exact Or.inl rfl
    · exact Or.inr (ih hr)

theorem pairWithLeft_leafCount {l t : CatTree} {rs : List CatTree}
    (ht : t ∈ pairWithLeft l rs) : ∃ r ∈ rs, t = CatTree.node l r := by
  induction rs with
  | nil => simp [pairWithLeft] at ht
  | cons r₀ rs ih =>
    simp only [pairWithLeft, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact ⟨r₀, List.mem_cons_self, rfl⟩
    · rcases ih ht with ⟨r, hr, rfl⟩
      exact ⟨r, List.mem_cons_of_mem _ hr, rfl⟩

theorem mem_combineTrees {l r : CatTree} {ls rs : List CatTree}
    (hl : l ∈ ls) (hr : r ∈ rs) : CatTree.node l r ∈ combineTrees ls rs := by
  induction ls with
  | nil => cases hl
  | cons l₀ ls ih =>
    simp only [combineTrees, List.mem_append, List.mem_cons] at hl ⊢
    rcases hl with rfl | hl
    · exact Or.inl (mem_pairWithLeft hr)
    · exact Or.inr (ih hl)

theorem combineTrees_leafCount {t : CatTree} {ls rs : List CatTree}
    (ht : t ∈ combineTrees ls rs) :
    ∃ l ∈ ls, ∃ r ∈ rs, t = CatTree.node l r := by
  induction ls with
  | nil => simp [combineTrees] at ht
  | cons l₀ ls ih =>
    simp only [combineTrees, List.mem_append] at ht
    rcases ht with ht | ht
    · rcases pairWithLeft_leafCount ht with ⟨r, hr, rfl⟩
      exact ⟨l₀, List.mem_cons_self, r, hr, rfl⟩
    · rcases ih ht with ⟨l, hl, r, hr, rfl⟩
      exact ⟨l, List.mem_cons_of_mem _ hl, r, hr, rfl⟩

theorem buildLevelAux_leafCount :
    ∀ (k n : Nat) (fwd rev : List (List CatTree)),
      (∀ (i : Nat) (ls : List CatTree), fwd[i]? = some ls → ∀ t ∈ ls, t.leafCount = k + i) →
      (∀ (j : Nat) (rs : List CatTree), rev[j]? = some rs → ∀ t ∈ rs, t.leafCount = n - (k + j)) →
      (∀ (m : Nat), m < fwd.length → k + m < n) →
      ∀ t ∈ buildLevelAux fwd rev, t.leafCount = n := by
  intro k n fwd
  induction fwd generalizing k with
  | nil =>
    intro rev _ _ _ t ht
    simp [buildLevelAux] at ht
  | cons ls fwd' ih =>
    intro rev hfwd hrev hlt t ht
    cases rev with
    | nil => simp [buildLevelAux] at ht
    | cons rs rev' =>
      simp only [buildLevelAux, List.mem_append] at ht
      rcases ht with ht | ht
      · rcases combineTrees_leafCount ht with ⟨l, hl, r, hr, rfl⟩
        have hl_cnt : l.leafCount = k := by
          have h0 := hfwd 0 ls (by simp) l hl
          simpa using h0
        have hr_cnt : r.leafCount = n - k := by
          have h0 := hrev 0 rs (by simp) r hr
          simpa using h0
        have hk_lt : k < n := hlt 0 (by simp)
        simp only [CatTree.leafCount]
        omega
      · apply ih (k + 1) rev'
        · intro i ls' hi
          have hstep := hfwd (i + 1) ls' (by simpa using hi)
          intro u hu
          have hu' := hstep u hu
          omega
        · intro j rs' hj
          have hstep := hrev (j + 1) rs' (by simpa using hj)
          intro u hu
          have hu' := hstep u hu
          omega
        · intro m hm
          have hstep := hlt (m + 1) (by simpa using Nat.succ_lt_succ hm)
          omega
        · exact ht

theorem buildLevelAux_mem :
    ∀ (k idx : Nat) (fwd rev : List (List CatTree)) (ls rs : List CatTree) (l r : CatTree),
      fwd[idx]? = some ls →
      rev[idx]? = some rs →
      l ∈ ls →
      r ∈ rs →
      CatTree.node l r ∈ buildLevelAux fwd rev := by
  intro k idx fwd
  induction fwd generalizing idx with
  | nil =>
    intro rev ls rs l r hfwd
    simp at hfwd
  | cons ls₀ fwd' ih =>
    intro rev ls rs l r hfwd hrev hl hr
    cases rev with
    | nil => simp at hrev
    | cons rs₀ rev' =>
      cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hfwd hrev
        subst hfwd hrev
        simp only [buildLevelAux, List.mem_append]
        exact Or.inl (mem_combineTrees hl hr)
      | succ idx' =>
        simp only [List.getElem?_cons_succ] at hfwd hrev
        simp only [buildLevelAux, List.mem_append]
        exact Or.inr (ih idx' rev' ls rs l r hfwd hrev hl hr)

theorem allTreesHist_length (n : Nat) : (allTreesHist n).length = n := by
  cases n with
  | zero => rfl
  | succ k =>
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [allTreesHist, List.length_cons, ih]

theorem allTreesHist_getElem?_spec :
    ∀ (n i : Nat) (xs : List CatTree),
      (allTreesHist n)[i]? = some xs → i < n ∧ xs = allTrees (n - i) := by
  intro n
  induction n with
  | zero =>
    intro i xs h
    simp [allTreesHist] at h
  | succ k ih =>
    cases k with
    | zero =>
      intro i xs h
      cases i with
      | zero =>
        simp only [allTreesHist, List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        exact ⟨Nat.zero_lt_one, rfl⟩
      | succ i' =>
        simp [allTreesHist] at h
    | succ m =>
      intro i xs h
      cases i with
      | zero =>
        simp only [allTreesHist, List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        refine ⟨Nat.zero_lt_succ _, ?_⟩
        simp only [Nat.sub_zero, allTrees, allTreesHist, List.headD_cons]
      | succ i' =>
        simp only [allTreesHist, List.getElem?_cons_succ] at h
        rcases ih i' xs h with ⟨hlt, hxs⟩
        refine ⟨Nat.succ_lt_succ hlt, ?_⟩
        have hsub : m + 1 + 1 - (i' + 1) = m + 1 - i' := by omega
        rw [hsub]
        exact hxs

theorem allTreesHist_reverse_getElem?_spec :
    ∀ (n j : Nat) (ys : List CatTree),
      (allTreesHist n).reverse[j]? = some ys → j < n ∧ ys = allTrees (j + 1) := by
  intro n j ys h
  have hlen : (allTreesHist n).length = n := allTreesHist_length n
  by_cases hlt : j < n
  · have hlt' : j < (allTreesHist n).length := by omega
    rw [List.getElem?_reverse hlt'] at h
    rw [hlen] at h
    rcases allTreesHist_getElem?_spec n (n - 1 - j) ys h with ⟨_, hys⟩
    have hsub : n - (n - 1 - j) = j + 1 := by omega
    rw [hsub] at hys
    exact ⟨hlt, hys⟩
  · have hge : (allTreesHist n).reverse.length ≤ j := by
      rw [List.length_reverse, hlen]
      omega
    rw [List.getElem?_eq_none hge] at h
    cases h

/-- ИНВАРИАНТ ЧИСЛА ЛИСТЬЕВ: каждое дерево в `allTrees n` имеет ровно `n` листьев. -/
theorem allTrees_leafCount_invariant :
    ∀ (n : Nat) (t : CatTree), t ∈ allTrees n → t.leafCount = n := by
  intro n
  induction n with
  | zero =>
    intro t ht
    simp [allTrees] at ht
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
      apply buildLevelAux_leafCount 1 (m + 2) (allTreesHist (m + 1)) (allTreesHist (m + 1)).reverse
      · intro i ls hi u hu
        rcases allTreesHist_getElem?_spec (m + 1) i ls hi with ⟨hlt, hls⟩
        rw [hls] at hu
        have hu_cnt := ih (m + 1 - i) (by omega) u hu
        omega
      · intro j rs hj u hu
        rcases allTreesHist_reverse_getElem?_spec (m + 1) j rs hj with ⟨hlt, hrs⟩
        rw [hrs] at hu
        have hu_cnt := ih (j + 1) (by omega) u hu
        omega
      · intro idx hidx
        rw [allTreesHist_length] at hidx
        omega
      · exact ht

theorem allTrees_getElem?_self (n : Nat) (hn : 1 ≤ n) :
    (allTreesHist n)[0]? = some (allTrees n) := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => rfl
    | succ k => rfl

/-- КОМБИНАТОРНАЯ ПОЛНОТА: любое дерево Каталана с `n` листьями содержится в `allTrees n`. -/
theorem mem_allTrees_of_leafCount :
    ∀ (n : Nat) (t : CatTree), t.leafCount = n → t ∈ allTrees n := by
  intro n
  induction n with
  | zero =>
    intro t ht
    have hpos := t.leafCount_pos
    omega
  | succ k ih =>
    intro t ht
    cases t with
    | leaf =>
      simp only [CatTree.leafCount] at ht
      have hk0 : k = 0 := by omega
      subst hk0
      simp [allTrees, allTreesHist]
    | node l r =>
      simp only [CatTree.leafCount] at ht
      have hl_pos := l.leafCount_pos
      have hr_pos := r.leafCount_pos
      cases k with
      | zero => omega
      | succ m =>
        set a := l.leafCount
        set b := r.leafCount
        have hab : a + b = m + 2 := ht
        have ha_mem : l ∈ allTrees a := ih a (by omega) l rfl
        have hb_mem : r ∈ allTrees b := ih b (by omega) r rfl
        have hlen : (allTreesHist (m + 1)).length = m + 1 := allTreesHist_length (m + 1)
        have hidx_lt : m + 1 - a < (allTreesHist (m + 1)).length := by omega
        have hfwd_eq : (allTreesHist (m + 1))[m + 1 - a]? = some (allTrees a) := by
          have hex : ∃ xs, (allTreesHist (m + 1))[m + 1 - a]? = some xs :=
            List.getElem?_eq_some.mpr ⟨hidx_lt, rfl⟩
          rcases hex with ⟨xs, hxs⟩
          rcases allTreesHist_getElem?_spec (m + 1) (m + 1 - a) xs hxs with ⟨_, hxs_eq⟩
          have hsub : m + 1 - (m + 1 - a) = a := by omega
          rw [hsub] at hxs_eq
          rw [hxs, hxs_eq]
        have hrev_eq : (allTreesHist (m + 1)).reverse[m + 1 - a]? = some (allTrees b) := by
          rw [List.getElem?_reverse hidx_lt, hlen]
          have hidx2 : m + 1 - 1 - (m + 1 - a) = m + 1 - b := by omega
          rw [hidx2]
          have hidx2_lt : m + 1 - b < (allTreesHist (m + 1)).length := by omega
          have hex : ∃ ys, (allTreesHist (m + 1))[m + 1 - b]? = some ys :=
            List.getElem?_eq_some.mpr ⟨hidx2_lt, rfl⟩
          rcases hex with ⟨ys, hys⟩
          rcases allTreesHist_getElem?_spec (m + 1) (m + 1 - b) ys hys with ⟨_, hys_eq⟩
          have hsub : m + 1 - (m + 1 - b) = b := by omega
          rw [hsub] at hys_eq
          rw [hys, hys_eq]
        simp only [allTrees, allTreesHist, List.headD_cons]
        exact buildLevelAux_mem 1 (m + 1 - a) (allTreesHist (m + 1)) (allTreesHist (m + 1)).reverse
          (allTrees a) (allTrees b) l r hfwd_eq hrev_eq ha_mem hb_mem

/-! #### Главная теорема соответствия: деревья Каталана → `cnt` -/

theorem countCharges_buildLevelAux (lss rss : List (List CatTree)) :
    countCharges (buildLevelAux lss rss) =
    convolveRev (lss.map countCharges) (rss.map countCharges) := by
  induction lss generalizing rss with
  | nil => rfl
  | cons ls lss ih =>
    cases rss with
    | nil => rfl
    | cons rs rss =>
      simp only [buildLevelAux, List.map_cons, convolveRev]
      rw [countCharges_append, countCharges_combineTrees, ih]

theorem allTreesHist_charges_eq_cntHist (n : Nat) :
    (allTreesHist n).map countCharges = cntHist n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      dsimp only [allTreesHist, cntHist]
      rw [List.map_cons, ih, countCharges_buildLevelAux, List.map_reverse, ih]

/-- ГЛАВНАЯ ТЕОРЕМА СООТВЕТСТВИЯ: для любого уровня `n` вектор счётчиков зарядов
    всех реальных деревьев Каталана `allTrees n` равен `cnt n`. -/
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

/-- СЛЕДСТВИЕ О НОРМЕ: сумма счётчиков `cnt n` равна числу деревьев Каталана уровня `n`. -/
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

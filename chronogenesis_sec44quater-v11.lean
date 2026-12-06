/-!
### 44-кватер. Теорема соответствия «Деревья Каталана → cnt» и сертификаты n = 15..18
    Самодостаточный модуль на чистом Lean 4 (`Init`), без `Mathlib` и без `sorry`.
    Отдельный файл `chronogenesis_sec44quater.lean` в корень репозитория.

    Включает:
    • Конструктивный тип плоских бинарных деревьев `CatTree`, число листьев `leafCount`
      и вычисление троичного заряда `charge` в магме `op3`;
    • Генератор всех деревьев Каталана `allTrees n` (мощности `C_{n-1}`);
    • Инвариант числа листьев `allTrees_leafCount_invariant` и теорему полноты
      порождения `mem_allTrees_of_leafCount`;
    • Главную теорему соответствия `countTreeCharges_eq_cnt`: распределение
      зарядов по всем деревьям уровня `n` в точности равно `cnt n` для всех `n`;
    • Расширенные точные сертификаты уровней n = 15..18 (до C₁₇ = 129 644 790).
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
  match r % 3 with
  | 0 => ⟨1, 0, 0⟩
  | 1 => ⟨0, 1, 0⟩
  | _ => ⟨0, 0, 1⟩

theorem op3_lt_three (a b : Nat) : op3 a b < 3 := by
  unfold op3
  exact Nat.mod_lt _ (by decide)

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

/-! #### Билинейность оператора `step` -/

theorem addCnt_zero_left (A : Cnt) : addCnt zeroCnt A = A := by
  cases A; simp [addCnt, zeroCnt]

theorem addCnt_zero_right (A : Cnt) : addCnt A zeroCnt = A := by
  cases A; simp [addCnt, zeroCnt]

theorem addCnt_assoc (A B C : Cnt) : addCnt (addCnt A B) C = addCnt A (addCnt B C) := by
  cases A; cases B; cases C
  simp only [addCnt, Nat.add_assoc]

theorem step_zero_left (B : Cnt) : step zeroCnt B = zeroCnt := by
  simp [step, zeroCnt]

theorem step_zero_right (A : Cnt) : step A zeroCnt = zeroCnt := by
  simp [step, zeroCnt]

theorem step_add_left (A1 A2 B : Cnt) :
    step (addCnt A1 A2) B = addCnt (step A1 B) (step A2 B) := by
  cases A1; cases A2; cases B
  simp only [step, addCnt]
  congr 1 <;> simp only [Nat.add_mul, Nat.mul_add] <;> omega

theorem step_add_right (A B1 B2 : Cnt) :
    step A (addCnt B1 B2) = addCnt (step A B1) (step A B2) := by
  cases A; cases B1; cases B2
  simp only [step, addCnt]
  congr 1 <;> simp only [Nat.add_mul, Nat.mul_add] <;> omega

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
  | leaf => decide
  | node l r ihl ihr =>
    simp only [CatTree.leafCount]
    omega

def CatTree.charge : CatTree → Nat
  | .leaf => 1
  | .node l r => op3 l.charge r.charge

theorem CatTree.charge_lt_three (t : CatTree) : t.charge < 3 := by
  cases t with
  | leaf => decide
  | node l r => exact op3_lt_three l.charge r.charge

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
  | nil => simp [countCharges, cntSum, zeroCnt]
  | cons x xs ih =>
    simp only [countCharges, List.length_cons]
    have hlt := x.charge_lt_three
    have hcases : x.charge % 3 = 0 ∨ x.charge % 3 = 1 ∨ x.charge % 3 = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · unfold cntSum addCnt unitChargeCnt
      rw [h0]
      dsimp only
      unfold cntSum at ih
      omega
    · unfold cntSum addCnt unitChargeCnt
      rw [h1]
      dsimp only
      unfold cntSum at ih
      omega
    · unfold cntSum addCnt unitChargeCnt
      rw [h2]
      dsimp only
      unfold cntSum at ih
      omega

/-! #### Декартово произведение деревьев и его заряды -/

def pairWithLeft (l : CatTree) : List CatTree → List CatTree
  | [] => []
  | r :: rs => (.node l r) :: pairWithLeft l rs

def combineTrees : List CatTree → List CatTree → List CatTree
  | [], _ => []
  | l :: ls, rs => pairWithLeft l rs ++ combineTrees ls rs

theorem countCharges_pairWithLeft (l : CatTree) (rs : List CatTree) :
    countCharges (pairWithLeft l rs) = step (unitChargeCnt l.charge) (countCharges rs) := by
  induction rs with
  | nil => simp [pairWithLeft, countCharges, step_zero_right]
  | cons r rs ih =>
    simp only [pairWithLeft, countCharges, ih, CatTree.charge]
    rw [unitChargeCnt_op3 l.charge r.charge l.charge_lt_three r.charge_lt_three]
    rw [step_add_right]

theorem countCharges_combineTrees (ls rs : List CatTree) :
    countCharges (combineTrees ls rs) = step (countCharges ls) (countCharges rs) := by
  induction ls with
  | nil => simp [combineTrees, countCharges, step_zero_left]
  | cons l ls ih =>
    simp only [combineTrees, countCharges_append, countCharges_pairWithLeft, ih, countCharges]
    rw [step_add_left]

/-! #### Рекуррентная генерация деревьев и счётчиков по уровням -/

def buildLevelAux : List CatTree → List CatTree → List CatTree
  | [], _ => []
  | _, [] => []
  | l :: ls, r :: rs => combineTrees l r ++ buildLevelAux ls rs

def allTreesHist : Nat → List (List CatTree)
  | 0 => []
  | 1 => [[.leaf]]
  | k + 2 =>
    let prev := allTreesHist (k + 1)
    let cur := buildLevelAux prev prev.reverse
    cur :: prev

def allTrees (n : Nat) : List CatTree :=
  match n with
  | 0 => []
  | k + 1 => (allTreesHist (k + 1)).headD []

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
  | k + 1 => (cntHist (k + 1)).headD zeroCnt

/-! #### Комбинаторная корректность и полнота `allTrees` -/

theorem pairWithLeft_leafCount (l : CatTree) (rs : List CatTree) (nl nr : Nat)
    (hl : l.leafCount = nl) (hrs : ∀ r ∈ rs, r.leafCount = nr) :
    ∀ t ∈ pairWithLeft l rs, t.leafCount = nl + nr := by
  induction rs with
  | nil => intro t ht; cases ht
  | cons r rs ih =>
    intro t ht
    simp only [pairWithLeft, List.mem_cons] at ht
    rcases ht with rfl | ht
    · simp only [CatTree.leafCount, hl, hrs r (List.mem_cons_self ..)]
    · exact ih (fun x hx => hrs x (List.mem_cons_of_mem _ hx)) t ht

theorem combineTrees_leafCount (ls rs : List CatTree) (nl nr : Nat)
    (hls : ∀ l ∈ ls, l.leafCount = nl) (hrs : ∀ r ∈ rs, r.leafCount = nr) :
    ∀ t ∈ combineTrees ls rs, t.leafCount = nl + nr := by
  induction ls with
  | nil => intro t ht; cases ht
  | cons l ls ih =>
    intro t ht
    simp only [combineTrees, List.mem_append] at ht
    rcases ht with ht | ht
    · exact pairWithLeft_leafCount l rs nl nr (hls l (List.mem_cons_self ..)) hrs t ht
    · exact ih (fun x hx => hls x (List.mem_cons_of_mem _ hx)) t ht

theorem mem_pairWithLeft {l r : CatTree} {rs : List CatTree} (hr : r ∈ rs) :
    CatTree.node l r ∈ pairWithLeft l rs := by
  induction rs with
  | nil => cases hr
  | cons r' rs ih =>
    simp only [pairWithLeft, List.mem_cons] at hr ⊢
    rcases hr with rfl | hr
    · exact Or.inl rfl
    · exact Or.inr (ih hr)

theorem mem_combineTrees {l r : CatTree} {ls rs : List CatTree}
    (hl : l ∈ ls) (hr : r ∈ rs) :
    CatTree.node l r ∈ combineTrees ls rs := by
  induction ls with
  | nil => cases hl
  | cons l' ls ih =>
    simp only [combineTrees, List.mem_append, List.mem_cons] at hl ⊢
    rcases hl with rfl | hl
    · exact Or.inl (mem_pairWithLeft hr)
    · exact Or.inr (ih hl)

theorem allTreesHist_length (n : Nat) : (allTreesHist n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ m =>
      simp only [allTreesHist, List.length_cons] at ih ⊢
      omega

theorem buildLevelAux_leafCount (fwd rev : List (List CatTree)) (n off : Nat)
    (hfwd : ∀ i (ls : List CatTree), fwd[i]? = some ls → ∀ t ∈ ls, t.leafCount = n - (off + i))
    (hrev : ∀ i (rs : List CatTree), rev[i]? = some rs → ∀ t ∈ rs, t.leafCount = off + i)
    (hoff : ∀ i (ls : List CatTree), fwd[i]? = some ls → off + i < n) :
    ∀ t ∈ buildLevelAux fwd rev, t.leafCount = n := by
  induction fwd generalizing rev off with
  | nil => intro t ht; cases ht
  | cons ls fwd ih =>
    cases rev with
    | nil => intro t ht; cases ht
    | cons rs rev =>
      intro t ht
      simp only [buildLevelAux, List.mem_append] at ht
      rcases ht with ht | ht
      · have h1 := hfwd 0 ls rfl
        have h2 := hrev 0 rs rfl
        have hlt := hoff 0 ls rfl
        have hlc := combineTrees_leafCount ls rs (n - (off + 0)) (off + 0) h1 h2 t ht
        omega
      · apply ih rev (off + 1)
        · intro i ls' hi
          have h := hfwd (i + 1) ls' hi
          have heq : off + (i + 1) = off + 1 + i := by omega
          rw [← heq]; exact h
        · intro i rs' hi
          have h := hrev (i + 1) rs' hi
          have heq : off + (i + 1) = off + 1 + i := by omega
          rw [← heq]; exact h
        · intro i ls' hi
          have h := hoff (i + 1) ls' hi
          omega
        · exact ht

theorem allTreesHist_spec (n : Nat) :
    ∀ i (ls : List CatTree), (allTreesHist n)[i]? = some ls →
      i < n ∧ ∀ t ∈ ls, t.leafCount = n - i := by
  induction n with
  | zero =>
    intro i ls hi
    simp [allTreesHist] at hi
  | succ k ih =>
    cases k with
    | zero =>
      intro i ls hi
      cases i with
      | zero =>
        simp [allTreesHist] at hi
        subst hi
        refine ⟨by decide, ?_⟩
        intro t ht
        simp at ht
        subst ht
        rfl
      | succ j =>
        simp [allTreesHist] at hi
    | succ m =>
      intro i ls hi
      cases i with
      | zero =>
        simp only [allTreesHist, List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        refine ⟨by omega, ?_⟩
        intro t ht
        have hlen := allTreesHist_length (m + 1)
        apply buildLevelAux_leafCount (allTreesHist (m + 1)) (allTreesHist (m + 1)).reverse (m + 2) 1
        · intro j ls' hj
          have ⟨hjlt, hjt⟩ := ih j ls' hj
          have heq : m + 2 - (1 + j) = m + 1 - j := by omega
          rw [heq]; exact hjt
        · intro j rs' hj
          by_cases hjlt : j < (allTreesHist (m + 1)).length
          · rw [List.getElem?_reverse hjlt] at hj
            have hidx : (allTreesHist (m + 1)).length - 1 - j = m - j := by omega
            rw [hidx] at hj
            have ⟨hlt2, hjt⟩ := ih (m - j) rs' hj
            have heq : 1 + j = m + 1 - (m - j) := by omega
            rw [heq]; exact hjt
          · rw [List.getElem?_eq_none (Nat.not_lt.mp hjlt)] at hj
            cases hj
        · intro j ls' hj
          have ⟨hjlt, _⟩ := ih j ls' hj
          omega
        · exact ht
      | succ j =>
        simp only [allTreesHist, List.getElem?_cons_succ] at hi
        have ⟨hjlt, hjt⟩ := ih j ls hi
        refine ⟨by omega, ?_⟩
        have heq : m + 1 + 1 - (j + 1) = m + 1 - j := by omega
        rw [heq]; exact hjt

theorem allTrees_leafCount_invariant (n : Nat) (hn : 1 ≤ n) :
    ∀ t ∈ allTrees n, t.leafCount = n := by
  cases n with
  | zero => omega
  | succ k =>
    intro t ht
    simp only [allTrees] at ht
    have hlen := allTreesHist_length (k + 1)
    have h0 : (allTreesHist (k + 1))[0]? = some ((allTreesHist (k + 1)).headD []) := by
      cases h : allTreesHist (k + 1) with
      | nil => rw [h] at hlen; simp at hlen
      | cons hd tl => rfl
    have ⟨_, hspec⟩ := allTreesHist_spec (k + 1) 0 ((allTreesHist (k + 1)).headD []) h0
    simpa using hspec t ht

theorem mem_buildLevelAux {l r : CatTree} {fwd rev : List (List CatTree)} (idx : Nat)
    (ls rs : List CatTree)
    (hfwd : fwd[idx]? = some ls) (hrev : rev[idx]? = some rs)
    (hl : l ∈ ls) (hr : r ∈ rs) :
    CatTree.node l r ∈ buildLevelAux fwd rev := by
  induction fwd generalizing rev idx with
  | nil => simp at hfwd
  | cons l0 fwd ih =>
    cases rev with
    | nil => simp at hrev
    | cons r0 rev =>
      cases idx with
      | zero =>
        simp at hfwd hrev
        subst hfwd; subst hrev
        simp only [buildLevelAux, List.mem_append]
        exact Or.inl (mem_combineTrees hl hr)
      | succ j =>
        simp at hfwd hrev
        simp only [buildLevelAux, List.mem_append]
        exact Or.inr (ih j hfwd hrev)

theorem mem_allTrees_of_leafCount_strong :
    ∀ (n : Nat) (t : CatTree), t.leafCount = n → t ∈ allTrees n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t ht
    cases t with
    | leaf =>
      simp only [CatTree.leafCount] at ht
      subst ht
      decide
    | node l r =>
      have hl_pos := l.leafCount_pos
      have hr_pos := r.leafCount_pos
      simp only [CatTree.leafCount] at ht
      have hnl : l.leafCount < n := by omega
      have hnr : r.leafCount < n := by omega
      have hl_mem : l ∈ allTrees l.leafCount := ih l.leafCount hnl l rfl
      have hr_mem : r ∈ allTrees r.leafCount := ih r.leafCount hnr r rfl
      cases n with
      | zero => omega
      | succ k =>
        cases k with
        | zero => omega
        | succ m =>
          simp only [allTrees, allTreesHist, List.headD_cons]
          have hlen := allTreesHist_length (m + 1)
          have hidxl : m + 1 - l.leafCount < m + 1 := by omega
          have hidxr : r.leafCount - 1 < m + 1 := by omega
          have heq_idx : m + 1 - l.leafCount = r.leafCount - 1 := by omega
          have hget_l : (allTreesHist (m + 1))[m + 1 - l.leafCount]? = some (allTrees l.leafCount) := by
            cases hnl_eq : l.leafCount with
            | zero => omega
            | succ a =>
              have hlen_a : a + 1 ≤ m + 1 := by omega
              have h_eq_form : ∀ (u idx : Nat), idx < u →
                  (allTreesHist u)[idx]? = some (allTrees (u - idx)) := by
                intro u
                induction u with
                | zero => intro idx hlt; omega
                | succ u' ihu =>
                  intro idx hlt
                  cases u' with
                  | zero =>
                    cases idx with
                    | zero => rfl
                    | succ _ => omega
                  | succ u'' =>
                    cases idx with
                    | zero => rfl
                    | succ idx' =>
                      simp only [allTreesHist, List.getElem?_cons_succ]
                      have hrec := ihu idx' (by omega)
                      have hsub : u'' + 1 + 1 - (idx' + 1) = u'' + 1 - idx' := by omega
                      rw [hsub]; exact hrec
              have hres := h_eq_form (m + 1) (m + 1 - (a + 1)) (by omega)
              have hsub2 : m + 1 - (m + 1 - (a + 1)) = a + 1 := by omega
              rw [hsub2] at hres
              exact hres
          have hget_r : (allTreesHist (m + 1)).reverse[m + 1 - l.leafCount]? = some (allTrees r.leafCount) := by
            have hlt_rev : m + 1 - l.leafCount < (allTreesHist (m + 1)).length := by omega
            rw [List.getElem?_reverse hlt_rev]
            have hidx2 : (allTreesHist (m + 1)).length - 1 - (m + 1 - l.leafCount) = m + 1 - r.leafCount := by omega
            rw [hidx2]
            have h_eq_form : ∀ (u idx : Nat), idx < u →
                (allTreesHist u)[idx]? = some (allTrees (u - idx)) := by
              intro u
              induction u with
              | zero => intro idx hlt; omega
              | succ u' ihu =>
                intro idx hlt
                cases u' with
                | zero =>
                  cases idx with
                  | zero => rfl
                  | succ _ => omega
                | succ u'' =>
                  cases idx with
                  | zero => rfl
                  | succ idx' =>
                    simp only [allTreesHist, List.getElem?_cons_succ]
                    have hrec := ihu idx' (by omega)
                    have hsub : u'' + 1 + 1 - (idx' + 1) = u'' + 1 - idx' := by omega
                    rw [hsub]; exact hrec
            have hres := h_eq_form (m + 1) (m + 1 - r.leafCount) (by omega)
            have hsub2 : m + 1 - (m + 1 - r.leafCount) = r.leafCount := by omega
            rw [hsub2] at hres
            exact hres
          exact mem_buildLevelAux (m + 1 - l.leafCount)
            (allTrees l.leafCount) (allTrees r.leafCount) hget_l hget_r hl_mem hr_mem

theorem mem_allTrees_of_leafCount (n : Nat) (t : CatTree) (ht : t.leafCount = n) :
    t ∈ allTrees n :=
  mem_allTrees_of_leafCount_strong n t ht

/-! #### Главная теорема соответствия «Деревья Каталана → cnt» -/

theorem countCharges_buildLevelAux (ls rs : List (List CatTree)) :
    countCharges (buildLevelAux ls rs) =
      convolveRev (ls.map countCharges) (rs.map countCharges) := by
  induction ls generalizing rs with
  | nil => simp [buildLevelAux, countCharges, convolveRev]
  | cons l ls ih =>
    cases rs with
    | nil => simp [buildLevelAux, countCharges, convolveRev]
    | cons r rs =>
      simp only [buildLevelAux, List.map_cons, convolveRev]
      rw [countCharges_append, countCharges_combineTrees, ih]

theorem allTreesHist_charges_eq_cntHist (n : Nat) :
    (allTreesHist n).map countCharges = cntHist n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      dsimp only [allTreesHist, cntHist]
      rw [List.map_cons, List.cons.injEq]
      refine ⟨?_, ih⟩
      rw [countCharges_buildLevelAux, List.map_reverse, ih]

/-- ГЛАВНАЯ ТЕОРЕМА СООТВЕТСТВИЯ:
    Для любого натурального `n` вектор троичных зарядов всех плоских бинарных
    деревьев Каталана с `n` листьями в точности равен рекуррентности `cnt n`. -/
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

/-- СЛЕДСТВИЕ О НОРМЕ (ЧИСЛА КАТАЛАНА):
    Сумма счётчиков `cnt n` равна общему количеству деревьев Каталана уровня `n`. -/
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

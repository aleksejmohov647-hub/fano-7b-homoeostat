set_option maxRecDepth 2000000
set_option maxHeartbeats 4000000

/-!
# CyclotomicMagmaDynamics.lean
Арифметическая динамика аффинных коммутативных магм над циклическими кольцами
вычетов по модулю третьего кругового многочлена Φ₃(q) = q² + q + 1.

Среда: Standalone Lean 4 (чистый `Init`, 0 внешних зависимостей, 0 `sorry`).
-/

namespace CyclotomicMagmaDynamics

/-! ### 1. Базовые алгебраические определения над Z / Φ₃(q)Z -/

/-- Третий круговой многочлен Φ₃(q) = q² + q + 1. -/
def phi3 (q : Nat) : Nat := q * q + q + 1

theorem phi3_pos (q : Nat) : 0 < phi3 q := by
  unfold phi3; omega

/-- Операция аффинной магмы: `a ⊙_ε b = a * b + ε`. -/
def affineMagmaOp (ε a b : Nat) : Nat := a * b + ε

/-- Коммутативность аффинной магмы. -/
theorem affineMagmaOp_comm (ε a b : Nat) :
    affineMagmaOp ε a b = affineMagmaOp ε b a := by
  simp only [affineMagmaOp, Nat.mul_comm]

/-- Вырождение в стандартное ассоциативное умножение при ε = 0. -/
theorem affineMagmaOp_zero_limit (a b : Nat) :
    affineMagmaOp 0 a b = a * b := by
  simp [affineMagmaOp]

/-- Дефект неассоциативности (ассоциатор): зависит только от ε и граничных аргументов. -/
theorem affineMagmaOp_associator (ε a b c : Nat) (hac : a ≤ c) :
    affineMagmaOp ε (affineMagmaOp ε a b) c =
    affineMagmaOp ε a (affineMagmaOp ε b c) + ε * (c - a) := by
  simp only [affineMagmaOp]
  have hl : (a * b + ε) * c + ε = a * b * c + ε * c + ε := by rw [Nat.add_mul]
  have hr : a * (b * c + ε) + ε = a * (b * c) + a * ε + ε := by rw [Nat.mul_add]
  have hsub : ε * (c - a) + ε * a = ε * c := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hac]
  have hassoc : a * b * c = a * (b * c) := Nat.mul_assoc a b c
  have hcomm : a * ε = ε * a := Nat.mul_comm a ε
  omega

/-- Свободная магма на одном образующем (бинарные деревья Каталана). -/
inductive FreeMagma : Type
  | gen : FreeMagma
  | mul : FreeMagma → FreeMagma → FreeMagma
  deriving DecidableEq, Repr

/-- Число внутренних узлов (количество применений операции магмы). -/
def FreeMagma.size : FreeMagma → Nat
  | .gen => 0
  | .mul l r => l.size + r.size + 1

/-- Глубина дерева (максимальная длина пути от корня до листа). -/
def FreeMagma.depth : FreeMagma → Nat
  | .gen => 0
  | .mul l r => max l.depth r.depth + 1

/-- Вычисление терма свободной магмы в кольце вычетов `Fin (phi3 q)` при подстановке `gen ↦ q`. -/
def FreeMagma.evalMod (q : Nat) : FreeMagma → Fin (phi3 q)
  | .gen => ⟨q % phi3 q, Nat.mod_lt q (phi3_pos q)⟩
  | .mul l r =>
    let a := (l.evalMod q).val
    let b := (r.evalMod q).val
    ⟨(a * b + q) % phi3 q, Nat.mod_lt _ (phi3_pos q)⟩

/-- Натуральнозначное вычисление терма без редукции по модулю. -/
def FreeMagma.evalNat (q : Nat) : FreeMagma → Nat
  | .gen => q
  | .mul l r => affineMagmaOp q (l.evalNat q) (r.evalNat q)

/-- Вспомогательная лемма редукции операции по модулю. -/
theorem mod_op_mod (a b q N : Nat) :
    ((a % N) * (b % N) + q) % N = (a * b + q) % N := by
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

/-- Эквивалентность модулярной редукции на каждом шаге и в конце вычисления. -/
theorem FreeMagma.evalMod_eq_evalNat_mod (q : Nat) (t : FreeMagma) :
    (t.evalMod q).val = t.evalNat q % phi3 q := by
  induction t with
  | gen => rfl
  | mul l r ihl ihr =>
    simp only [FreeMagma.evalMod, FreeMagma.evalNat, affineMagmaOp]
    rw [ihl, ihr]
    exact mod_op_mod (l.evalNat q) (r.evalNat q) q (phi3 q)

/-! ### 2. Модулярная структура Φ₃(q) и вырождение линейных орбит -/

/-- Алгебраическое тождество `(q - 1) * Φ₃(q) + 1 = q³` при `q ≥ 1`. -/
theorem pred_mul_phi3 (q : Nat) (hq : 1 ≤ q) :
    (q - 1) * phi3 q + 1 = q * q * q := by
  unfold phi3
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0) with ⟨m, rfl⟩
  simp only [Nat.succ_sub_one, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
  have hL : m * ((m + 1) * (m + 1)) = m * (m * (m + 1)) + m * (m + 1) := by
    calc
      m * ((m + 1) * (m + 1))
        = m * (m * (m + 1) + 1 * (m + 1)) := by rw [Nat.add_mul]
      _ = m * (m * (m + 1) + (m + 1)) := by rw [Nat.one_mul]
      _ = m * (m * (m + 1)) + m * (m + 1) := by rw [Nat.mul_add]
  have hR : (m + 1) * ((m + 1) * (m + 1)) =
      (m * (m * (m + 1)) + m * (m + 1)) + (m * (m + 1) + (m + 1)) := by
    calc
      (m + 1) * ((m + 1) * (m + 1))
        = m * ((m + 1) * (m + 1)) + 1 * ((m + 1) * (m + 1)) := by rw [Nat.add_mul]
      _ = m * ((m + 1) * (m + 1)) + (m + 1) * (m + 1) := by rw [Nat.one_mul]
      _ = (m * (m * (m + 1)) + m * (m + 1)) + (m * (m + 1) + (m + 1)) := by
          rw [hL]
          have h1 : (m + 1) * (m + 1) = m * (m + 1) + (m + 1) := by
            rw [Nat.add_mul, Nat.one_mul]
          rw [h1]
  rw [hL, hR]
  simp only [Nat.add_assoc]

/-- Первообразность корня 3-й степени: `q³ ≡ 1 (mod Φ₃(q))` для `q ≥ 1`. -/
theorem q_cubed_mod_phi3 (q : Nat) (hq : 1 ≤ q) :
    (q * q * q) % phi3 q = 1 := by
  have h1 : 1 < phi3 q := by
    have : 1 ≤ q * q := Nat.mul_pos hq hq
    unfold phi3; omega
  have hexp : q * q * q = 1 + (q - 1) * phi3 q := by
    have h := (pred_mul_phi3 q hq).symm
    omega
  rw [hexp, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt h1

/-- Тождество `q² + q ≡ -1 (mod Φ₃(q))`. -/
theorem q_sq_plus_q_mod_phi3 (q : Nat) (hq : 1 ≤ q) :
    (q * q + q) % phi3 q = phi3 q - 1 := by
  have hq2 : 1 ≤ q * q := Nat.mul_pos hq hq
  have hN : 3 ≤ phi3 q := by unfold phi3; omega
  have hrel : q * q + q = phi3 q - 1 := by unfold phi3; omega
  rw [hrel]
  exact Nat.mod_eq_of_lt (by omega)

/-- Линейная (правоассоциативная) последовательность вычислений `x_{k+1} = q * x_k + q`. -/
def linearOrbit (q : Nat) : Nat → Fin (phi3 q)
  | 0 => ⟨q % phi3 q, Nat.mod_lt q (phi3_pos q)⟩
  | k + 1 =>
    let prev := (linearOrbit q k).val
    ⟨(q * prev + q) % phi3 q, Nat.mod_lt _ (phi3_pos q)⟩

/-- Теорема о вырождении линейной орбиты:
    При любом `q ≥ 1` линейная итерация заперта в инвариантном подмножестве
    из 3 элементов `{q mod N, N - 1, 0}` и не является транзитивной при `q ≥ 2`. -/
theorem linearOrbit_period_three (q : Nat) (hq : 1 ≤ q) : ∀ k : Nat,
    (linearOrbit q k).val = q % phi3 q ∨
    (linearOrbit q k).val = phi3 q - 1 ∨
    (linearOrbit q k).val = 0
  | 0 => Or.inl rfl
  | k + 1 => by
    have ih := linearOrbit_period_three q hq k
    simp only [linearOrbit]
    rcases ih with h_q | h_m1 | h_0
    · right; left
      rw [h_q]
      have hmod_q : (q * (q % phi3 q) + q) % phi3 q = (q * q + q) % phi3 q := by
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      rw [hmod_q]
      exact q_sq_plus_q_mod_phi3 q hq
    · right; right
      rw [h_m1]
      have hq2 : 1 ≤ q * q := Nat.mul_pos hq hq
      have hN : 3 ≤ phi3 q := by unfold phi3; omega
      have hexp : q * (phi3 q - 1) + q = q * phi3 q := by
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : phi3 q ≠ 0) with ⟨m, hm⟩
        rw [hm]
        simp only [Nat.succ_sub_one, Nat.mul_succ]
      rw [hexp, Nat.mul_mod_left]
    · left
      rw [h_0]
      simp

/-! ### 3. Дедуплицированные спектры орбит свободной магмы -/

def mergeSorted : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if y < x then y :: mergeSorted (x :: xs) ys
    else x :: mergeSorted xs (y :: ys)

def sortNat : List Nat → List Nat
  | [] => []
  | [x] => [x]
  | a :: b :: tl =>
    let xs := a :: b :: tl
    let mid := xs.length / 2
    mergeSorted (sortNat (xs.take mid)) (sortNat (xs.drop mid))
termination_by xs => xs.length
decreasing_by
  · simp [List.length_take]
    omega
  · simp [List.length_drop]
    omega

def dedupSortedAux (curr : Nat) : List Nat → List Nat
  | [] => [curr]
  | x :: xs =>
    if x == curr then dedupSortedAux curr xs
    else curr :: dedupSortedAux x xs

def uniqueSorted (xs : List Nat) : List Nat :=
  match sortNat xs with
  | [] => []
  | y :: ys => dedupSortedAux y ys

/-- Принцип сильной индукции по длине списка в чистом `Init`. -/
theorem list_length_ind {P : List Nat → Prop}
    (h : ∀ xs : List Nat, (∀ ys : List Nat, ys.length < xs.length → P ys) → P xs) :
    ∀ xs : List Nat, P xs := by
  have haux : ∀ (n : Nat) (xs : List Nat), xs.length ≤ n → P xs := by
    intro n
    induction n with
    | zero =>
      intro xs hlen
      apply h
      intro ys hlt
      omega
    | succ n ih =>
      intro xs hlen
      apply h
      intro ys hlt
      exact ih ys (by omega)
  intro xs
  exact haux xs.length xs (Nat.le_refl _)

theorem mem_mergeSorted (z : Nat) : ∀ (u v : List Nat),
    z ∈ u ∨ z ∈ v → z ∈ mergeSorted u v := by
  intro u
  induction u with
  | nil =>
    intro v h
    rcases h with h1 | h2
    · cases h1
    · simp [mergeSorted, h2]
  | cons u1 us ihu =>
    intro v
    induction v with
    | nil =>
      intro h
      rcases h with h1 | h2
      · simp [mergeSorted, h1]
      · cases h2
    | cons v1 vs ihv =>
      intro h
      simp only [mergeSorted]
      split
      · rcases h with h1 | h2
        · exact List.mem_cons_of_mem _ (ihu (v1 :: vs) (Or.inl h1))
        · simp only [List.mem_cons] at h2
          rcases h2 with rfl | h2'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ihv (Or.inr h2'))
      · rcases h with h1 | h2
        · simp only [List.mem_cons] at h1
          rcases h1 with rfl | h1'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ihu (v1 :: vs) (Or.inl h1'))
        · exact List.mem_cons_of_mem _ (ihv (Or.inr h2))

theorem mem_sortNat_of_mem (xs : List Nat) (z : Nat) (hz : z ∈ xs) : z ∈ sortNat xs := by
  revert hz
  refine list_length_ind (P := fun l => z ∈ l → z ∈ sortNat l) ?_ xs
  intro l ih hz
  cases l with
  | nil => cases hz
  | cons a tl =>
    cases tl with
    | nil => simp [sortNat] at hz ⊢; exact hz
    | cons b tl2 =>
      simp only [sortNat]
      have hlen1 : ((a :: b :: tl2).take ((a :: b :: tl2).length / 2)).length < (a :: b :: tl2).length := by
        simp [List.length_take]; omega
      have hlen2 : ((a :: b :: tl2).drop ((a :: b :: tl2).length / 2)).length < (a :: b :: tl2).length := by
        simp [List.length_drop]; omega
      have hsplit : z ∈ (a :: b :: tl2).take ((a :: b :: tl2).length / 2) ∨
                    z ∈ (a :: b :: tl2).drop ((a :: b :: tl2).length / 2) := by
        have hcat := List.take_append_drop ((a :: b :: tl2).length / 2) (a :: b :: tl2)
        rw [← hcat, List.mem_append] at hz
        exact hz
      rcases hsplit with h1 | h2
      · exact mem_mergeSorted z _ _ (Or.inl (ih _ hlen1 h1))
      · exact mem_mergeSorted z _ _ (Or.inr (ih _ hlen2 h2))

theorem mem_uniqueSorted_of_mem (xs : List Nat) (z : Nat) (hz : z ∈ xs) :
    z ∈ uniqueSorted xs := by
  have hsorted : z ∈ sortNat xs := mem_sortNat_of_mem xs z hz
  unfold uniqueSorted
  have hgrp : ∀ (ys : List Nat) (c : Nat),
      z = c ∨ z ∈ ys → z ∈ dedupSortedAux c ys := by
    intro ys
    induction ys with
    | nil =>
      intro c h
      rcases h with rfl | h'
      · simp [dedupSortedAux]
      · cases h'
    | cons y ys' ihy =>
      intro c h
      simp only [dedupSortedAux]
      split
      · rename_i heq
        have hyc : y = c := beq_iff_eq.mp heq
        apply ihy c
        rcases h with rfl | h'
        · exact Or.inl rfl
        · simp only [List.mem_cons] at h'
          rcases h' with rfl | h''
          · exact Or.inl hyc
          · exact Or.inr h''
      · simp only [List.mem_cons]
        rcases h with rfl | h'
        · exact Or.inl rfl
        · right
          apply ihy y
          simp only [List.mem_cons] at h'
          exact h'
  cases hsb : sortNat xs with
  | nil => rw [hsb] at hsorted; cases hsorted
  | cons y ys =>
    rw [hsb] at hsorted
    simp only [List.mem_cons] at hsorted
    exact hgrp ys y hsorted

/-- Вспомогательная функция на парах `(текущий спектр R_k, список всех спектров [R_0, ..., R_k])`
    позволяет определить `reachableResidues` и `reachableResiduesSeq` чистой структурной рекурсией,
    обеспечивая прямое вычисление в ядре (`decide`) без разворачивания well-founded рекурсии. -/
def reachableResiduesPair (q : Nat) : Nat → List Nat × List (List Nat)
  | 0 =>
    let r0 := [q % phi3 q]
    (r0, [r0])
  | k + 1 =>
    let (_, prev) := reachableResiduesPair q k
    let N := phi3 q
    let raw := (List.range (k + 1)).flatMap fun i =>
      let ri := prev.getD i []
      let rj := prev.getD (k - i) []
      ri.flatMap fun a =>
        rj.map fun b =>
          (a * b + q) % N
    let rk1 := uniqueSorted raw
    (rk1, prev ++ [rk1])

/-- Список спектров `[R_0(q), ..., R_k(q)]`. -/
def reachableResiduesSeq (q k : Nat) : List (List Nat) :=
  (reachableResiduesPair q k).2

/-- Спектр достижимых вычетов `R_k(q)` для термов свободной магмы размера `k`. -/
def reachableResidues (q k : Nat) : List Nat :=
  (reachableResiduesPair q k).1

theorem reachableResiduesSeq_length (q : Nat) : ∀ k : Nat,
    (reachableResiduesSeq q k).length = k + 1
  | 0 => rfl
  | k + 1 => by
    simp only [reachableResiduesSeq, reachableResiduesPair, List.length_append, List.length_singleton]
    have ih := reachableResiduesSeq_length q k
    simp only [reachableResiduesSeq] at ih
    omega

theorem reachableResiduesPair_snd_getD_lt (q : Nat) : ∀ (k i : Nat),
    i ≤ k → (reachableResiduesPair q (k + 1)).2.getD i [] = (reachableResiduesPair q k).2.getD i []
  | k, i, hi => by
    simp only [reachableResiduesPair]
    have hlen : i < (reachableResiduesPair q k).2.length := by
      have h := reachableResiduesSeq_length q k
      simp only [reachableResiduesSeq] at h
      omega
    induction (reachableResiduesPair q k).2 generalizing i with
    | nil => simp at hlen
    | cons hd tl ih =>
      cases i with
      | zero => rfl
      | succ i' =>
        simp only [List.cons_append, List.getD_cons_succ]
        apply ih
        simp at hlen
        omega

theorem reachableResiduesPair_snd_getD_eq (q : Nat) : ∀ (m j : Nat),
    j ≤ m → (reachableResiduesPair q m).2.getD j [] = reachableResidues q j
  | 0, j, hj => by
    have : j = 0 := by omega
    subst this; rfl
  | m + 1, j, hj => by
    by_cases hjm : j = m + 1
    · subst hjm
      unfold reachableResidues
      simp only [reachableResiduesPair]
      have hlen : (reachableResiduesPair q m).2.length = m + 1 := by
        have h := reachableResiduesSeq_length q m
        simp only [reachableResiduesSeq] at h
        exact h
      generalize (reachableResiduesPair q m).2 = xs at hlen ⊢
      generalize uniqueSorted _ = last
      induction xs generalizing m with
      | nil => simp at hlen
      | cons hd tl ih =>
        cases m with
        | zero =>
          simp at hlen
          subst hlen
          rfl
        | succ m' =>
          simp only [List.cons_append, List.getD_cons_succ]
          apply ih
          simp at hlen
          omega
    · rw [reachableResiduesPair_snd_getD_lt q m j (by omega)]
      exact reachableResiduesPair_snd_getD_eq q m j (by omega)

theorem reachableResidues_zero (q : Nat) :
    reachableResidues q 0 = [q % phi3 q] := rfl

theorem list_flatMap_ext {α β : Type} (l : List α) (f g : α → List β)
    (h : ∀ x, x ∈ l → f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    rw [h x List.mem_cons_self]
    congr 1
    apply ih
    intro y hy
    exact h y (List.mem_cons_of_mem x hy)

/-- Уравнение развёртывания спектра для `k + 1`. -/
theorem reachableResidues_succ (q k : Nat) :
    reachableResidues q (k + 1) =
    uniqueSorted ((List.range (k + 1)).flatMap fun i =>
      let ri := reachableResidues q i
      let rj := reachableResidues q (k - i)
      ri.flatMap fun a =>
        rj.map fun b =>
          (a * b + q) % phi3 q) := by
  simp only [reachableResidues, reachableResiduesPair]
  congr 1
  apply list_flatMap_ext
  intro i hi
  have hi_le : i ≤ k := by
    have := List.mem_range.mp hi
    omega
  rw [reachableResiduesPair_snd_getD_eq q k i hi_le,
      reachableResiduesPair_snd_getD_eq q k (k - i) (by omega)]
  rfl

/-- Замкнутость спектра относительно операции магмы. -/
theorem mem_reachableResidues_step (q i j a b : Nat)
    (ha : a ∈ reachableResidues q i)
    (hb : b ∈ reachableResidues q j) :
    (a * b + q) % phi3 q ∈ reachableResidues q (i + j + 1) := by
  have hk : i + j + 1 = (i + j) + 1 := rfl
  rw [hk, reachableResidues_succ]
  apply mem_uniqueSorted_of_mem
  rw [List.mem_flatMap]
  refine ⟨i, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_flatMap]
  refine ⟨a, ha, ?_⟩
  rw [List.mem_map]
  have hsub : i + j - i = j := by omega
  rw [hsub]
  exact ⟨b, hb, rfl⟩

/-- Связующая теорема: значение любого терма свободной магмы размера `t.size`
    принадлежит спектру `reachableResidues q t.size`. -/
theorem FreeMagma.evalMod_mem_reachable (q : Nat) (t : FreeMagma) :
    (t.evalMod q).val ∈ reachableResidues q t.size := by
  induction t with
  | gen =>
    simp only [FreeMagma.evalMod, FreeMagma.size, reachableResidues_zero, List.mem_singleton]
  | mul l r ihl ihr =>
    simp only [FreeMagma.evalMod, FreeMagma.size]
    exact mem_reachableResidues_step q l.size r.size
      (l.evalMod q).val (r.evalMod q).val ihl ihr

/-! ### 4. Транзитивность неассоциативной орбиты и верхняя оценка глубины насыщения -/

/-- Существование мультипликативного обратного сдвига: для любого `r < Φ₃(q)`
    существует `m < Φ₃(q)` такое, что `m * q ≡ r (mod Φ₃(q))`. -/
theorem exists_mul_q_mod_eq (q : Nat) (hq : 1 ≤ q) (r : Nat) (hr : r < phi3 q) :
    ∃ m : Nat, m < phi3 q ∧ (m * q) % phi3 q = r := by
  let N := phi3 q
  have hq2 : 1 ≤ q * q := Nat.mul_pos hq hq
  have hN : 1 < N := by unfold N phi3; omega
  let m := (r * (q * q)) % N
  refine ⟨m, Nat.mod_lt _ (by omega), ?_⟩
  have hmul : (m * q) % N = ((r * (q * q)) * q) % N := by
    dsimp only [m]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [hmul]
  have hassoc : r * (q * q) * q = r * (q * q * q) := by
    simp only [Nat.mul_assoc]
  rw [hassoc, Nat.mul_mod, q_cubed_mod_phi3 q hq, Nat.mul_one, Nat.mod_mod]
  exact Nat.mod_eq_of_lt hr

/-- Генерация мультипликативной единицы `1 ∈ R_{k₁}(q)` за `k₁ ≤ 5` шагов
    за счёт нелинейного взаимодействия ветвей `(-1) ⊙_q (-1) = q + 1`. -/
theorem exists_one_in_reachableResidues (q : Nat) (hq : 1 ≤ q) :
    ∃ k₁ : Nat, k₁ ≤ 5 ∧ 1 ∈ reachableResidues q k₁ := by
  by_cases hq1 : q = 1
  · subst hq1
    refine ⟨0, by omega, ?_⟩
    simp [reachableResidues_zero, phi3]
  · have hq2 : 2 ≤ q := by omega
    have hqq : 4 ≤ q * q := Nat.mul_le_mul hq2 hq2
    have hN : 7 ≤ phi3 q := by unfold phi3; omega
    have h0 : q ∈ reachableResidues q 0 := by
      simp only [reachableResidues_zero, List.mem_singleton]
      exact Nat.mod_eq_of_lt (by unfold phi3; omega)
    have h1 : (phi3 q - 1) ∈ reachableResidues q 1 := by
      have hs := mem_reachableResidues_step q 0 0 q q h0 h0
      rwa [q_sq_plus_q_mod_phi3 q hq] at hs
    have hqp1 : (q + 1) ∈ reachableResidues q 2 := by
      have hs0 := mem_reachableResidues_step q 1 1 (phi3 q - 1) (phi3 q - 1) h1 h1
      have hs : ((phi3 q - 1) * (phi3 q - 1) + q) % phi3 q ∈ reachableResidues q 2 := hs0
      have hmod : ((phi3 q - 1) * (phi3 q - 1) + q) % phi3 q = q + 1 := by
        have hN_sub1 : phi3 q - 1 = q * q + q := by unfold phi3; omega
        rw [hN_sub1]
        have hid : (q * q + q) * (q * q + q) + q =
            (q + 1) + (q * q + q - 1) * (q * q + q + 1) := by
          have hA : 6 ≤ q * q + q := by omega
          have hsplit : q * q + q = (q * q + q - 1) + 1 := by omega
          calc
            (q * q + q) * (q * q + q) + q
              = ((q * q + q - 1) + 1) * (q * q + q) + q := by
                  conv_lhs => rw [hsplit]
            _ = (q * q + q - 1) * (q * q + q) + 1 * (q * q + q) + q := by
                  rw [Nat.add_mul]
            _ = (q * q + q - 1) * (q * q + q + 1 - 1) + (q * q + q) + q := by
                  rw [Nat.one_mul]
                  have : q * q + q + 1 - 1 = q * q + q := by omega
                  rw [this]
            _ = ((q * q + q - 1) * (q * q + q + 1) - (q * q + q - 1) * 1) +
                  (q * q + q) + q := by
                  rw [Nat.mul_sub_left_distrib]
            _ = (q + 1) + (q * q + q - 1) * (q * q + q + 1) := by
                  rw [Nat.mul_one]
                  have hle : q * q + q - 1 ≤ (q * q + q - 1) * (q * q + q + 1) :=
                    Nat.le_mul_of_pos_right _ (by omega)
                  omega
        have hphi : q * q + q + 1 = phi3 q := rfl
        rw [hid, hphi, Nat.add_mul_mod_self_right]
        exact Nat.mod_eq_of_lt (by unfold phi3; omega)
      rwa [hmod] at hs
    have hqm1 : (q - 1) ∈ reachableResidues q 3 := by
      have hs0 := mem_reachableResidues_step q 2 0 (q + 1) q hqp1 h0
      have hs : ((q + 1) * q + q) % phi3 q ∈ reachableResidues q 3 := hs0
      have hmod : ((q + 1) * q + q) % phi3 q = q - 1 := by
        have hid : (q + 1) * q + q = (q - 1) + 1 * phi3 q := by
          rw [Nat.add_mul, Nat.one_mul, Nat.one_mul]
          unfold phi3; omega
        rw [hid, Nat.add_mul_mod_self_right]
        exact Nat.mod_eq_of_lt (by unfold phi3; omega)
      rwa [hmod] at hs
    refine ⟨5, by omega, ?_⟩
    have hs0 := mem_reachableResidues_step q 3 1 (q - 1) (phi3 q - 1) hqm1 h1
    have hs : ((q - 1) * (phi3 q - 1) + q) % phi3 q ∈ reachableResidues q 5 := hs0
    have hmod : ((q - 1) * (phi3 q - 1) + q) % phi3 q = 1 := by
      have hN_sub1 : phi3 q - 1 = q * q + q := by unfold phi3; omega
      rw [hN_sub1]
      have hid : (q - 1) * (q * q + q) + q = 1 + (q - 2) * (q * q + q + 1) := by
        have hq_split : q - 1 = (q - 2) + 1 := by omega
        rw [hq_split, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
        omega
      have hphi : q * q + q + 1 = phi3 q := rfl
      rw [hid, hphi, Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt (by unfold phi3; omega)
    rwa [hmod] at hs

/-- Теорема о полной транзитивности и конструктивной верхней оценке порога насыщения:
    Для любого `q ≥ 1` каждый вычет `r < Φ₃(q)` достижим на некотором шаге
    `k ≤ 6 * Φ₃(q)`. -/
theorem full_saturation_with_explicit_bound (q : Nat) (hq : 1 ≤ q) :
    ∀ r : Nat, r < phi3 q → ∃ k : Nat, k ≤ 6 * phi3 q ∧ r ∈ reachableResidues q k := by
  obtain ⟨k₁, hk₁, hone⟩ := exists_one_in_reachableResidues q hq
  have hq2 : 1 ≤ q * q := Nat.mul_pos hq hq
  have hsteps : ∀ s : Nat, ∃ k : Nat,
      k ≤ k₁ + s * (k₁ + 1) ∧ (1 + s * q) % phi3 q ∈ reachableResidues q k := by
    intro s
    induction s with
    | zero =>
      refine ⟨k₁, by omega, ?_⟩
      simp only [Nat.zero_mul, Nat.add_zero]
      have h1lt : 1 < phi3 q := by unfold phi3; omega
      rw [Nat.mod_eq_of_lt h1lt]
      exact hone
    | succ s ih =>
      obtain ⟨ks, hks_le, hks⟩ := ih
      refine ⟨ks + k₁ + 1, ?_, ?_⟩
      · have hmul_succ : (s + 1) * (k₁ + 1) = s * (k₁ + 1) + (k₁ + 1) := Nat.succ_mul s (k₁ + 1)
        omega
      · have hcomp := mem_reachableResidues_step q ks k₁ ((1 + s * q) % phi3 q) 1 hks hone
        have hmod : (((1 + s * q) % phi3 q) * 1 + q) % phi3 q =
                    (1 + (s + 1) * q) % phi3 q := by
          rw [Nat.mul_one, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1
          simp only [Nat.succ_mul, Nat.add_assoc]
        rwa [hmod] at hcomp
  intro r hr
  let N := phi3 q
  have hN : 1 < N := by unfold N phi3; omega
  let r' := (r + (N - 1)) % N
  have hr' : r' < N := Nat.mod_lt _ (by omega)
  obtain ⟨m, hm_lt, hm_eq⟩ := exists_mul_q_mod_eq q hq r' hr'
  obtain ⟨k, hk_le, hk⟩ := hsteps m
  refine ⟨k, ?_, ?_⟩
  · have hk_bound : k₁ + m * (k₁ + 1) ≤ 5 + (N - 1) * 6 := by
      have h1 : m ≤ N - 1 := by omega
      have h2 : m * (k₁ + 1) ≤ (N - 1) * 6 := Nat.mul_le_mul h1 (by omega)
      omega
    have hN_bound : 5 + (N - 1) * 6 ≤ 6 * N := by omega
    exact Nat.le_trans hk_le (Nat.le_trans hk_bound hN_bound)
  · have hfinal : (1 + m * q) % phi3 q = r := by
      change (1 + m * q) % N = r
      rw [Nat.add_mod, hm_eq]
      dsimp only [r']
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hshift : 1 + (r + (N - 1)) = r + N := by omega
      dsimp only [N] at hshift ⊢
      rw [hshift, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt hr
    rwa [hfinal] at hk

/-! ### 5. Эмпирический порог полного насыщения (логарифмический масштаб) и отсутствие неподвижных точек -/

/-- Диагональные неподвижные точки `a² + q ≡ a (mod Φ₃(q))`. -/
def diagonalFixedPoints (q : Nat) : List Nat :=
  (List.range (phi3 q)).filter (fun a => (a * a + q) % phi3 q == a)

/-- Верификация для `q = 2` (`Φ₃(2) = 7`):
    Полное покрытие всех 7 вычетов достигается уже на шаге `k = 4` (при верхней оценке `6 * 7 = 42`). -/
theorem exact_saturation_q2 :
    phi3 2 = 7 ∧
    (reachableResidues 2 4).length = 7 := by
  decide

/-- Верификация для `q = 3` (`Φ₃(3) = 13`):
    Полное покрытие всех 13 вычетов достигается на шаге `k = 5`. -/
theorem exact_saturation_q3 :
    phi3 3 = 13 ∧
    (reachableResidues 3 5).length = 13 := by
  decide

/-- Верификация для `q = 13` (`Φ₃(13) = 183 = 3 * 61`):
    Дискриминант `D = 1 - 4*13 = -51` является квадратичным невычетом по модулю 61,
    поэтому `a² - a + 13 ≡ 0 (mod 183)` не имеет решений (`diagonalFixedPoints 13 = []`),
    однако неассоциативная орбита транзитивна на всех 183 элементах. -/
theorem no_diagonal_fixed_points_but_transitive_q13 :
    phi3 13 = 183 ∧
    diagonalFixedPoints 13 = [] ∧
    (∀ r : Nat, r < 183 → ∃ k : Nat, k ≤ 6 * 183 ∧ r ∈ reachableResidues 13 k) := by
  refine ⟨rfl, by decide, ?_⟩
  intro r hr
  exact full_saturation_with_explicit_bound 13 (by omega) r hr

end CyclotomicMagmaDynamics

/-!
================================================================================
SECTION 10: KRITOV'S THEOREMS & FULL RECONSTRUCTION ON W_+ ⊕ W_- (STANDALONE)
Pure Lean 4 (no Mathlib, no custom axioms)
================================================================================
-/

namespace Cl40CompressedFano

abbrev Mask := Fin 16
abbrev GenIdx := Fin 4
abbrev WIdx := Fin 14
abbrev FanoIdx := Fin 7

abbrev MonomialOp := WIdx → Option (WIdx × Int)

def popcount (x : Nat) : Nat :=
  (x &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1) + ((x >>> 3) &&& 1)

def swapCount (a b : Nat) : Nat :=
  let c0 := if (a &&& 1) != 0 then popcount (b &&& 0) else 0
  let c1 := if (a &&& 2) != 0 then popcount (b &&& 1) else 0
  let c2 := if (a &&& 4) != 0 then popcount (b &&& 3) else 0
  let c3 := if (a &&& 8) != 0 then popcount (b &&& 7) else 0
  c0 + c1 + c2 + c3

def clMul (a b : Mask) : Mask × Int :=
  let s := if swapCount a.val b.val % 2 == 0 then (1 : Int) else -1
  (⟨(a.val ^^^ b.val) % 16, Nat.mod_lt _ (by decide)⟩, s)

def wToMask (w : WIdx) : Mask :=
  ⟨w.val + 1, by omega⟩

def maskToW (m : Mask) : Option WIdx :=
  if h1 : m.val ≥ 1 then
    if h2 : m.val ≤ 14 then
      some ⟨m.val - 1, by omega⟩
    else none
  else none

def genMask (j : GenIdx) : Mask :=
  ⟨1 <<< j.val, by
    fin_cases j <;> decide⟩

def omegaMask : Mask := ⟨15, by decide⟩

def opL (j : GenIdx) : MonomialOp := fun w =>
  let (res, s) := clMul (genMask j) (wToMask w)
  match maskToW res with
  | some w' => some (w', s)
  | none => none

def opR (j : GenIdx) : MonomialOp := fun w =>
  let (res, s) := clMul (wToMask w) (genMask j)
  match maskToW res with
  | some w' => some (w', s)
  | none => none

def opT : MonomialOp := fun w =>
  let (res, s) := clMul omegaMask (wToMask w)
  match maskToW res with
  | some w' => some (w', s)
  | none => none

def opToMat (O : MonomialOp) (row col : WIdx) : Int :=
  match O col with
  | some (r, s) => if r == row then s else 0
  | none => 0

def idMat14 (row col : WIdx) : Int :=
  if row == col then 1 else 0

def sum14 (f : WIdx → Int) : Int :=
  f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
  f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ +
  f ⟨8, by decide⟩ + f ⟨9, by decide⟩ + f ⟨10, by decide⟩ + f ⟨11, by decide⟩ +
  f ⟨12, by decide⟩ + f ⟨13, by decide⟩

def matMul (A B : WIdx → WIdx → Int) (row col : WIdx) : Int :=
  sum14 (fun k => A row k * B k col)

/-- Проекция масок W на 7 точек плоскости Фано PG(2,2) через фактор по ω (m ~ 15 ⊕ m). -/
def fanoPointOf (m : Mask) : FanoIdx :=
  let canon := if m.val ≤ 7 then m.val else 15 ^^^ m.val
  ⟨(canon - 1) % 7, Nat.mod_lt _ (by decide)⟩

/-- Вложение 4 генераторов Cl(4,0) во внешние точки плоскости Фано {0, 3, 5, 6}. -/
def genToFano (j : GenIdx) : FanoIdx :=
  match j.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨3, by decide⟩
  | 2 => ⟨5, by decide⟩
  | _ => ⟨6, by decide⟩

/-- Стандартная ориентированная таблица умножения мнимых единиц октонионов (знаки). -/
def octSign (a b : FanoIdx) : Int :=
  if a == b then -1
  else
    let d := (b.val + 7 - a.val) % 7
    if d == 1 || d == 2 || d == 4 then 1 else -1

/-- Z_2-коцикл η(j, col) ∈ {+1, -1} на расслоении W_+ ⊕ W_- → PG(2,2). -/
def etaCocycle (j : GenIdx) (col : WIdx) : Int :=
  match opR j col with
  | some (_, sR) => sR * octSign (genToFano j) (fanoPointOf (wToMask col))
  | none => 1

/-- 10.1. Инволютивность оператора объёма T и его коммутационные соотношения
    со сжатыми правыми (R̂_j) и левыми (L̂_j) умножениями на 14-мерном W. -/
theorem kritov_T_commutation_laws :
    (∀ row col : WIdx, matMul (opToMat opT) (opToMat opT) row col = idMat14 row col) ∧
    (∀ (j : GenIdx) (row col : WIdx),
      matMul (opToMat opT) (opToMat (opR j)) row col =
      matMul (opToMat (opR j)) (opToMat opT) row col) ∧
    (∀ (j : GenIdx) (row col : WIdx),
      matMul (opToMat opT) (opToMat (opL j)) row col =
      - matMul (opToMat (opL j)) (opToMat opT) row col) := by
  refine ⟨?_, ?_, ?_⟩
  · intro row col
    revert row col
    decide
  · intro j row col
    revert j row col
    decide
  · intro j row col
    revert j row col
    decide

/-- Вспомогательный предикат коммутирования матрицы M (14×14) с оператором O. -/
def CommutesWithOp (M : WIdx → WIdx → Int) (O : MonomialOp) : Prop :=
  ∀ row col : WIdx,
    matMul M (opToMat O) row col = matMul (opToMat O) M row col

/-- 10.2 (Полная версия). Теорема единственности на всём 14-мерном пространстве W:
    Любая матрица M, коммутирующая со всеми правыми и левыми сжатыми умножениями
    (R̂_j и L̂_j), строго пропорциональна единичной матрице: M = a·I₁₄. -/
theorem kritov_full_uniqueness_on_W (M : WIdx → WIdx → Int)
    (hR : ∀ j : GenIdx, CommutesWithOp M (opR j))
    (hL : ∀ j : GenIdx, CommutesWithOp M (opL j)) :
    ∃ a : Int, ∀ row col : WIdx, M row col = a * idMat14 row col := by
  refine ⟨M ⟨0, by decide⟩ ⟨0, by decide⟩, ?_⟩
  have eqR0 := hR ⟨0, by decide⟩
  have eqR1 := hR ⟨1, by decide⟩
  have eqR2 := hR ⟨2, by decide⟩
  have eqR3 := hR ⟨3, by decide⟩
  have eqL0 := hL ⟨0, by decide⟩
  have eqL1 := hL ⟨1, by decide⟩
  have eqL2 := hL ⟨2, by decide⟩
  have eqL3 := hL ⟨3, by decide⟩
  intro row col
  simp only [CommutesWithOp, matMul, sum14, opToMat, idMat14] at eqR0 eqR1 eqR2 eqR3 eqL0 eqL1 eqL2 eqL3 ⊢
  fin_cases row <;> fin_cases col <;>
    simp_all only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      beq_self_eq_true, beq_iff_eq, ↓reduceIte,
      Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add,
      Int.mul_one, Int.one_mul, Int.mul_neg, Int.neg_mul] <;>
    omega

/-- 10.3. Полная реконструкция знаков обоих семейств сжатых умножений (R̂_j, L̂_j)
    из ориентированной таблицы октонионов (octSign), коцикла η и чётности мультииндекса. -/
theorem reconstruct_both_compressed_actions (j : GenIdx) (col : WIdx) :
    let m := wToMask col
    let g := genMask j
    let p := fanoPointOf m
    (∀ (tR : WIdx) (sR : Int),
      opR j col = some (tR, sR) →
      sR = octSign (genToFano j) p * etaCocycle j col) ∧
    (∀ (tL : WIdx) (sL : Int),
      opL j col = some (tL, sL) →
      let orthCount := popcount (m.val &&& (15 ^^^ g.val))
      let paritySign : Int := if orthCount % 2 == 0 then 1 else -1
      sL = paritySign * (octSign (genToFano j) p * etaCocycle j col)) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro tR sR hR
    fin_cases j <;> fin_cases col <;> simp_all [opR, opL, clMul, wToMask, maskToW, genMask,
      omegaMask, fanoPointOf, genToFano, octSign, etaCocycle, popcount, swapCount]
  · intro tL sL hL
    fin_cases j <;> fin_cases col <;> simp_all [opR, opL, clMul, wToMask, maskToW, genMask,
      omegaMask, fanoPointOf, genToFano, octSign, etaCocycle, popcount, swapCount]

end Cl40CompressedFano

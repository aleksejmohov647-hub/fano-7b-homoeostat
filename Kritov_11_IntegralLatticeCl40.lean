/-
  Kritov_11_IntegralLatticeCl40.lean — Step 1.1
  Base matrices on Fin 14, O(1) Grid14 cache, and Cl(4, 0) generators A_j, B_j.
-/

namespace IntegralLatticeCl40

abbrev Idx := Fin 14
abbrev Mat14 := Idx → Idx → Int

def matAdd (X Y : Mat14) : Mat14 := fun i j => X i j + Y i j
def matSub (X Y : Mat14) : Mat14 := fun i j => X i j - Y i j
def matSmul (c : Int) (X : Mat14) : Mat14 := fun i j => c * X i j

def sum14 (f : Idx → Int) : Int :=
  f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
  f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ +
  f ⟨8, by decide⟩ + f ⟨9, by decide⟩ + f ⟨10, by decide⟩ + f ⟨11, by decide⟩ +
  f ⟨12, by decide⟩ + f ⟨13, by decide⟩

def matMul (X Y : Mat14) : Mat14 := fun i j =>
  sum14 (fun k => X i k * Y k j)

def matComm (X Y : Mat14) : Mat14 :=
  matSub (matMul X Y) (matMul Y X)

def F (u v : Idx) : Mat14 := fun i j =>
  if u = v then 0
  else if i = u && j = v then 1
  else if i = v && j = u then -1
  else 0

structure Row14 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
  c7 : Int
  c8 : Int
  c9 : Int
  c10 : Int
  c11 : Int
  c12 : Int
  c13 : Int

def Row14.get (r : Row14) (j : Idx) : Int :=
  match j.val with
  | 0 => r.c0
  | 1 => r.c1
  | 2 => r.c2
  | 3 => r.c3
  | 4 => r.c4
  | 5 => r.c5
  | 6 => r.c6
  | 7 => r.c7
  | 8 => r.c8
  | 9 => r.c9
  | 10 => r.c10
  | 11 => r.c11
  | 12 => r.c12
  | _ => r.c13

structure Grid14 where
  r0 : Row14
  r1 : Row14
  r2 : Row14
  r3 : Row14
  r4 : Row14
  r5 : Row14
  r6 : Row14
  r7 : Row14
  r8 : Row14
  r9 : Row14
  r10 : Row14
  r11 : Row14
  r12 : Row14
  r13 : Row14

def Grid14.get (g : Grid14) (i j : Idx) : Int :=
  let row := match i.val with
    | 0 => g.r0
    | 1 => g.r1
    | 2 => g.r2
    | 3 => g.r3
    | 4 => g.r4
    | 5 => g.r5
    | 6 => g.r6
    | 7 => g.r7
    | 8 => g.r8
    | 9 => g.r9
    | 10 => g.r10
    | 11 => g.r11
    | 12 => g.r12
    | _ => g.r13
  row.get j

def packRow (M : Mat14) (i : Idx) : Row14 :=
  { c0 := M i ⟨0, by decide⟩, c1 := M i ⟨1, by decide⟩, c2 := M i ⟨2, by decide⟩,
    c3 := M i ⟨3, by decide⟩, c4 := M i ⟨4, by decide⟩, c5 := M i ⟨5, by decide⟩,
    c6 := M i ⟨6, by decide⟩, c7 := M i ⟨7, by decide⟩, c8 := M i ⟨8, by decide⟩,
    c9 := M i ⟨9, by decide⟩, c10 := M i ⟨10, by decide⟩, c11 := M i ⟨11, by decide⟩,
    c12 := M i ⟨12, by decide⟩, c13 := M i ⟨13, by decide⟩ }

def packGrid (M : Mat14) : Grid14 :=
  { r0 := packRow M ⟨0, by decide⟩, r1 := packRow M ⟨1, by decide⟩,
    r2 := packRow M ⟨2, by decide⟩, r3 := packRow M ⟨3, by decide⟩,
    r4 := packRow M ⟨4, by decide⟩, r5 := packRow M ⟨5, by decide⟩,
    r6 := packRow M ⟨6, by decide⟩, r7 := packRow M ⟨7, by decide⟩,
    r8 := packRow M ⟨8, by decide⟩, r9 := packRow M ⟨9, by decide⟩,
    r10 := packRow M ⟨10, by decide⟩, r11 := packRow M ⟨11, by decide⟩,
    r12 := packRow M ⟨12, by decide⟩, r13 := packRow M ⟨13, by decide⟩ }

def popcount4 (m : Nat) : Nat :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) + ((m >>> 3) &&& 1)

def clSign (a b : Nat) : Int :=
  let inv :=
    (((a >>> 1) &&& 1) * (b &&& 1)) +
    (((a >>> 2) &&& 1) * (b &&& 3)) +
    (((a >>> 3) &&& 1) * (b &&& 7))
  if inv % 2 == 0 then 1 else -1

def phaseFactor (m : Nat) : Int :=
  if (popcount4 m + 1) % 2 == 0 then 1 else -1

def genA_raw (j : Fin 4) : Mat14 := fun row col =>
  let bCol := col.val + 1
  let bRow := row.val + 1
  let bitJ := 1 <<< j.val
  let bProd := bitJ ^^^ bCol
  if bProd == bRow then phaseFactor bCol * clSign bitJ bCol else 0

def genB_raw (j : Fin 4) : Mat14 := fun row col =>
  let bCol := col.val + 1
  let bRow := row.val + 1
  let bitJ := 1 <<< j.val
  let bProd := bCol ^^^ bitJ
  if bProd == bRow then phaseFactor bCol * clSign bCol bitJ else 0

def A0_grid : Grid14 := packGrid (genA_raw ⟨0, by decide⟩)
def A1_grid : Grid14 := packGrid (genA_raw ⟨1, by decide⟩)
def A2_grid : Grid14 := packGrid (genA_raw ⟨2, by decide⟩)
def A3_grid : Grid14 := packGrid (genA_raw ⟨3, by decide⟩)

def B0_grid : Grid14 := packGrid (genB_raw ⟨0, by decide⟩)
def B1_grid : Grid14 := packGrid (genB_raw ⟨1, by decide⟩)
def B2_grid : Grid14 := packGrid (genB_raw ⟨2, by decide⟩)
def B3_grid : Grid14 := packGrid (genB_raw ⟨3, by decide⟩)

def A0 : Mat14 := A0_grid.get
def A1 : Mat14 := A1_grid.get
def A2 : Mat14 := A2_grid.get
def A3 : Mat14 := A3_grid.get

def B0 : Mat14 := B0_grid.get
def B1 : Mat14 := B1_grid.get
def B2 : Mat14 := B2_grid.get
def B3 : Mat14 := B3_grid.get
/-! ### Step 1.2: 5-Generator Reduction & Short 4*F(0,13) in InLieSpan5 -/

inductive InLieSpan5 : Mat14 → Prop where
  | genA0 : InLieSpan5 A0
  | genA1 : InLieSpan5 A1
  | genA2 : InLieSpan5 A2
  | genA3 : InLieSpan5 A3
  | genB0 : InLieSpan5 B0
  | add {X Y : Mat14} : InLieSpan5 X → InLieSpan5 Y → InLieSpan5 (matAdd X Y)
  | sub {X Y : Mat14} : InLieSpan5 X → InLieSpan5 Y → InLieSpan5 (matSub X Y)
  | smul (c : Int) {X : Mat14} : InLieSpan5 X → InLieSpan5 (matSmul c X)
  | comm {X Y : Mat14} : InLieSpan5 X → InLieSpan5 Y → InLieSpan5 (matComm X Y)
  | congr {X Y : Mat14} : (∀ i j, X i j = Y i j) → InLieSpan5 X → InLieSpan5 Y

def D1_g : Grid14 := packGrid (matComm A1 A0)
def D2_g : Grid14 := packGrid (matComm A2 A0)
def D3_g : Grid14 := packGrid (matComm A3 A0)
def D1 : Mat14 := D1_g.get
def D2 : Mat14 := D2_g.get
def D3 : Mat14 := D3_g.get

def B0D1_g : Grid14 := packGrid (matComm B0 D1)
def B0D2_g : Grid14 := packGrid (matComm B0 D2)
def B0D3_g : Grid14 := packGrid (matComm B0 D3)
def B0D1 : Mat14 := B0D1_g.get
def B0D2 : Mat14 := B0D2_g.get
def B0D3 : Mat14 := B0D3_g.get

def nested (Ak Dj : Mat14) : Mat14 :=
  matComm Ak (matComm B0 (matComm Ak Dj))

def rhs_B1_g : Grid14 := packGrid (matAdd B0D1 (matAdd (nested A2 D1) (nested A3 D1)))
def rhs_B2_g : Grid14 := packGrid (matAdd B0D2 (matAdd (nested A1 D2) (nested A3 D2)))
def rhs_B3_g : Grid14 := packGrid (matAdd B0D3 (matAdd (nested A1 D3) (nested A2 D3)))

def rhs_B1 : Mat14 := rhs_B1_g.get
def rhs_B2 : Mat14 := rhs_B2_g.get
def rhs_B3 : Mat14 := rhs_B3_g.get

theorem D1_eq : ∀ i j : Idx, matComm A1 A0 i j = D1 i j := by decide
theorem D2_eq : ∀ i j : Idx, matComm A2 A0 i j = D2 i j := by decide
theorem D3_eq : ∀ i j : Idx, matComm A3 A0 i j = D3 i j := by decide

theorem B0D1_eq : ∀ i j : Idx, matComm B0 D1 i j = B0D1 i j := by decide
theorem B0D2_eq : ∀ i j : Idx, matComm B0 D2 i j = B0D2 i j := by decide
theorem B0D3_eq : ∀ i j : Idx, matComm B0 D3 i j = B0D3 i j := by decide

theorem rhs_B1_eq_def : ∀ i j : Idx, matAdd B0D1 (matAdd (nested A2 D1) (nested A3 D1)) i j = rhs_B1 i j := by decide
theorem rhs_B2_eq_def : ∀ i j : Idx, matAdd B0D2 (matAdd (nested A1 D2) (nested A3 D2)) i j = rhs_B2 i j := by decide
theorem rhs_B3_eq_def : ∀ i j : Idx, matAdd B0D3 (matAdd (nested A1 D3) (nested A2 D3)) i j = rhs_B3 i j := by decide

theorem B1_from_5gen : ∀ i j : Idx, rhs_B1 i j = B1 i j := by decide
theorem B2_from_5gen : ∀ i j : Idx, rhs_B2 i j = B2 i j := by decide
theorem B3_from_5gen : ∀ i j : Idx, rhs_B3 i j = B3 i j := by decide

theorem B1_in_L5 : InLieSpan5 B1 := by
  have hD1 : InLieSpan5 D1 := InLieSpan5.congr D1_eq (InLieSpan5.comm InLieSpan5.genA1 InLieSpan5.genA0)
  have hB0D1 : InLieSpan5 B0D1 := InLieSpan5.congr B0D1_eq (InLieSpan5.comm InLieSpan5.genB0 hD1)
  have hN2 : InLieSpan5 (nested A2 D1) := InLieSpan5.comm InLieSpan5.genA2 (InLieSpan5.comm InLieSpan5.genB0 (InLieSpan5.comm InLieSpan5.genA2 hD1))
  have hN3 : InLieSpan5 (nested A3 D1) := InLieSpan5.comm InLieSpan5.genA3 (InLieSpan5.comm InLieSpan5.genB0 (InLieSpan5.comm InLieSpan5.genA3 hD1))
  have hRhs : InLieSpan5 rhs_B1 := InLieSpan5.congr rhs_B1_eq_def (InLieSpan5.add hB0D1 (InLieSpan5.add hN2 hN3))
  exact InLieSpan5.congr B1_from_5gen hRhs

theorem B2_in_L5 : InLieSpan5 B2 := by
  have hD2 : InLieSpan5 D2 := InLieSpan5.congr D2_eq (InLieSpan5.comm InLieSpan5.genA2 InLieSpan5.genA0)
  have hB0D2 : InLieSpan5 B0D2 := InLieSpan5.congr B0D2_eq (InLieSpan5.comm InLieSpan5.genB0 hD2)
  have hN1 : InLieSpan5 (nested A1 D2) := InLieSpan5.comm InLieSpan5.genA1 (InLieSpan5.comm InLieSpan5.genB0 (InLieSpan5.comm InLieSpan5.genA1 hD2))
  have hN3 : InLieSpan5 (nested A3 D2) := InLieSpan5.comm InLieSpan5.genA3 (InLieSpan5.comm InLieSpan5.genB0 (InLieSpan5.comm InLieSpan5.genA3 hD2))
  have hRhs : InLieSpan5 rhs_B2 := InLieSpan5.congr rhs_B2_eq_def (InLieSpan5.add hB0D2 (InLieSpan5.add hN1 hN3))
  exact InLieSpan5.congr B2_from_5gen hRhs

theorem B3_in_L5 : InLieSpan5 B3 := by
  have hD3 : InLieSpan5 D3 := InLieSpan5.congr D3_eq (InLieSpan5.comm InLieSpan5.genA3 InLieSpan5.genA0)
  have hB0D3 : InLieSpan5 B0D3 := InLieSpan5.congr B0D3_eq (InLieSpan5.comm InLieSpan5.genB0 hD3)
  have hN1 : InLieSpan5 (nested A1 D3) := InLieSpan5.comm InLieSpan5.genA1 (InLieSpan5.comm InLieSpan5.genB0 (InLieSpan5.comm InLieSpan5.genA1 hD3))
  have hN2 : InLieSpan5 (nested A2 D3) := InLieSpan5.comm InLieSpan5.genA2 (InLieSpan5.comm InLieSpan5.genB0 (InLieSpan5.comm InLieSpan5.genA2 hD3))
  have hRhs : InLieSpan5 rhs_B3 := InLieSpan5.congr rhs_B3_eq_def (InLieSpan5.add hB0D3 (InLieSpan5.add hN1 hN2))
  exact InLieSpan5.congr B3_from_5gen hRhs

-- Short 4 * F(0, 13) construction: X = [B1, [A3, [A2, A1]]]
def X_21_g : Grid14 := packGrid (matComm A2 A1)
def X_21 : Mat14 := X_21_g.get

def X_321_g : Grid14 := packGrid (matComm A3 X_21)
def X_321 : Mat14 := X_321_g.get

def X_ctrl_g : Grid14 := packGrid (matComm B1 X_321)
def X_ctrl : Mat14 := X_ctrl_g.get

def termA_g : Grid14 := packGrid (matComm A1 (matComm A0 X_ctrl))
def termB_g : Grid14 := packGrid (matComm B1 (matComm B0 X_ctrl))
def termA : Mat14 := termA_g.get
def termB : Mat14 := termB_g.get

def lhs_short_g : Grid14 := packGrid (matSub (matSmul (-1) termA) termB)
def lhs_short : Mat14 := lhs_short_g.get

theorem X_21_eq : ∀ i j : Idx, matComm A2 A1 i j = X_21 i j := by decide
theorem X_321_eq : ∀ i j : Idx, matComm A3 X_21 i j = X_321 i j := by decide
theorem X_ctrl_eq : ∀ i j : Idx, matComm B1 X_321 i j = X_ctrl i j := by decide
theorem termA_eq : ∀ i j : Idx, matComm A1 (matComm A0 X_ctrl) i j = termA i j := by decide
theorem termB_eq : ∀ i j : Idx, matComm B1 (matComm B0 X_ctrl) i j = termB i j := by decide
theorem lhs_short_eq : ∀ i j : Idx, matSub (matSmul (-1) termA) termB i j = lhs_short i j := by decide

theorem short_formula_F013 :
    ∀ i j : Idx, lhs_short i j = matSmul 4 (F ⟨0, by decide⟩ ⟨13, by decide⟩) i j := by
  decide

theorem four_F013_in_L5 :
    InLieSpan5 (matSmul 4 (F ⟨0, by decide⟩ ⟨13, by decide⟩)) := by
  have hX21 : InLieSpan5 X_21 := InLieSpan5.congr X_21_eq (InLieSpan5.comm InLieSpan5.genA2 InLieSpan5.genA1)
  have hX321 : InLieSpan5 X_321 := InLieSpan5.congr X_321_eq (InLieSpan5.comm InLieSpan5.genA3 hX21)
  have hX : InLieSpan5 X_ctrl := InLieSpan5.congr X_ctrl_eq (InLieSpan5.comm B1_in_L5 hX321)
  have hA : InLieSpan5 termA := InLieSpan5.congr termA_eq (InLieSpan5.comm InLieSpan5.genA1 (InLieSpan5.comm InLieSpan5.genA0 hX))
  have hB : InLieSpan5 termB := InLieSpan5.congr termB_eq (InLieSpan5.comm B1_in_L5 (InLieSpan5.comm InLieSpan5.genB0 hX))
  have hLhs : InLieSpan5 lhs_short := InLieSpan5.congr lhs_short_eq (InLieSpan5.sub (InLieSpan5.smul (-1) hA) hB)
  exact InLieSpan5.congr short_formula_F013 hLhs

end IntegralLatticeCl40

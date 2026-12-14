/-
  Kritov_11_IntegralLatticeCl40.lean — Stage 1 / 3
  Base matrices on Fin 14, Cl(4, 0) generators A_j, B_j,
  and Upper Bound proof: 4 * F_{0, 13} ∈ L_4.
-/

namespace IntegralLatticeCl40

abbrev Idx := Fin 14
abbrev Mat14 := Idx → Idx → Int

/-! ### 1. Matrix Operations on Fin 14 -/

def matAdd (X Y : Mat14) : Mat14 := fun i j => X i j + Y i j
def matSub (X Y : Mat14) : Mat14 := fun i j => X i j - Y i j
def matSmul (c : Int) (X : Mat14) : Mat14 := fun i j => c * X i j

def sum14 (f : Idx → Int) : Int :=
  (List.finRange 14).foldl (fun acc k => acc + f k) 0

def matMul (X Y : Mat14) : Mat14 := fun i j =>
  sum14 (fun k => X i k * Y k j)

def matComm (X Y : Mat14) : Mat14 :=
  matSub (matMul X Y) (matMul Y X)

def F (u v : Idx) : Mat14 := fun i j =>
  if u = v then 0
  else if i = u && j = v then 1
  else if i = v && j = u then -1
  else 0

/-! ### 2. Fast Table Lookup -/

def tabulate (M : Mat14) : Array Int :=
  (List.finRange 14).foldl (fun acc i =>
    (List.finRange 14).foldl (fun acc2 j => acc2.push (M i j)) acc
  ) #[]

def lookup (arr : Array Int) (i j : Idx) : Int :=
  arr.getD (i.val * 14 + j.val) 0

theorem lookup_tabulate (M : Mat14) (i j : Idx) :
    lookup (tabulate M) i j = M i j := by
  revert i j
  decide

/-! ### 3. Cl(4, 0) Compressed Generators A_j, B_j -/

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
  if bProd == bRow then
    phaseFactor bCol * clSign bitJ bCol
  else 0

def genB_raw (j : Fin 4) : Mat14 := fun row col =>
  let bCol := col.val + 1
  let bRow := row.val + 1
  let bitJ := 1 <<< j.val
  let bProd := bCol ^^^ bitJ
  if bProd == bRow then
    phaseFactor bCol * clSign bCol bitJ
  else 0

def A0 : Mat14 := lookup (tabulate (genA_raw ⟨0, by decide⟩))
def A1 : Mat14 := lookup (tabulate (genA_raw ⟨1, by decide⟩))
def A2 : Mat14 := lookup (tabulate (genA_raw ⟨2, by decide⟩))
def A3 : Mat14 := lookup (tabulate (genA_raw ⟨3, by decide⟩))

def B0 : Mat14 := lookup (tabulate (genB_raw ⟨0, by decide⟩))
def B1 : Mat14 := lookup (tabulate (genB_raw ⟨1, by decide⟩))
def B2 : Mat14 := lookup (tabulate (genB_raw ⟨2, by decide⟩))
def B3 : Mat14 := lookup (tabulate (genB_raw ⟨3, by decide⟩))

/-! ### 4. Inductive Lie Lattice L_4 -/

inductive InLieSpan : Mat14 → Prop where
  | genA (j : Fin 4) : InLieSpan (genA_raw j)
  | genB (j : Fin 4) : InLieSpan (genB_raw j)
  | add {X Y : Mat14} : InLieSpan X → InLieSpan Y → InLieSpan (matAdd X Y)
  | sub {X Y : Mat14} : InLieSpan X → InLieSpan Y → InLieSpan (matSub X Y)
  | smul (c : Int) {X : Mat14} : InLieSpan X → InLieSpan (matSmul c X)
  | comm {X Y : Mat14} : InLieSpan X → InLieSpan Y → InLieSpan (matComm X Y)
  | congr {X Y : Mat14} : (∀ i j, X i j = Y i j) → InLieSpan X → InLieSpan Y

theorem A0_in : InLieSpan A0 := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.genA ⟨0, by decide⟩)
theorem A1_in : InLieSpan A1 := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.genA ⟨1, by decide⟩)
theorem A2_in : InLieSpan A2 := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.genA ⟨2, by decide⟩)
theorem A3_in : InLieSpan A3 := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.genA ⟨3, by decide⟩)

theorem B0_in : InLieSpan B0 := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.genB ⟨0, by decide⟩)
theorem B1_in : InLieSpan B1 := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.genB ⟨1, by decide⟩)
theorem B2_in : InLieSpan B2 := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.genB ⟨2, by decide⟩)
theorem B3_in : InLieSpan B3 := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.genB ⟨3, by decide⟩)

/-! ### 5. Stage 1 Target: Upper Bound 4 * F_{0, 13} ∈ L_4 -/

def D12 : Mat14 := lookup (tabulate (matComm A0 B1))
def D13 : Mat14 := lookup (tabulate (matComm A0 B2))
def D32 : Mat14 := lookup (tabulate (matComm A2 B1))
def D34 : Mat14 := lookup (tabulate (matComm A2 B3))
def D31 : Mat14 := lookup (tabulate (matComm A2 B0))
def D14 : Mat14 := lookup (tabulate (matComm A0 B3))

def Mm12 : Mat14 := lookup (tabulate (matComm D13 D32))
def Mm34 : Mat14 := lookup (tabulate (matComm D31 D14))

def Xp : Mat14 := lookup (tabulate (matComm A0 D12))
def Xm : Mat14 := lookup (tabulate (matComm A0 Mm12))

def Yp_inner : Mat14 := lookup (tabulate (matComm A2 D34))
def Ym_inner : Mat14 := lookup (tabulate (matComm A2 Mm34))

def Yp : Mat14 := lookup (tabulate (matComm D13 Yp_inner))
def Ym : Mat14 := lookup (tabulate (matComm D13 Ym_inner))

def comm_pm : Mat14 := lookup (tabulate (matComm Xp Ym))
def comm_mp : Mat14 := lookup (tabulate (matComm Xm Yp))
def lhs_F013 : Mat14 := lookup (tabulate (matSub comm_pm comm_mp))

theorem lhs_F013_in_L4 : InLieSpan lhs_F013 := by
  have hD12 : InLieSpan D12 := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.comm A0_in B1_in)
  have hD13 : InLieSpan D13 := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.comm A0_in B2_in)
  have hD32 : InLieSpan D32 := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.comm A2_in B1_in)
  have hD34 : InLieSpan D34 := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.comm A2_in B3_in)
  have hD31 : InLieSpan D31 := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.comm A2_in B0_in)
  have hD14 : InLieSpan D14 := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.comm A0_in B3_in)
  have hMm12 : InLieSpan Mm12 := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.comm hD13 hD32)
  have hMm34 : InLieSpan Mm34 := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.comm hD31 hD14)
  have hXp : InLieSpan Xp := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.comm A0_in hD12)
  have hXm : InLieSpan Xm := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.comm A0_in hMm12)
  have hYpi : InLieSpan Yp_inner := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.comm A2_in hD34)
  have hYmi : InLieSpan Ym_inner := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.comm A2_in hMm34)
  have hYp : InLieSpan Yp := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.comm hD13 hYpi)
  have hYm : InLieSpan Ym := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.comm hD13 hYmi)
  have hcpm : InLieSpan comm_pm := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.comm hXp hYm)
  have hcmp : InLieSpan comm_mp := InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.comm hXm hYp)
  exact InLieSpan.congr (fun i j => lookup_tabulate _ i j) (InLieSpan.sub hcpm hcmp)

theorem lhs_eq_four_F013 :
    ∀ i j : Idx, lhs_F013 i j = matSmul 4 (F ⟨0, by decide⟩ ⟨13, by decide⟩) i j := by
  decide

theorem four_F013_in_L4 :
    InLieSpan (matSmul 4 (F ⟨0, by decide⟩ ⟨13, by decide⟩)) :=
  InLieSpan.congr lhs_eq_four_F013 lhs_F013_in_L4

end IntegralLatticeCl40

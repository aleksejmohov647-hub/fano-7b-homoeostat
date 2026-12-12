set_option maxHeartbeats 8000000
set_option maxRecDepth 2000000

namespace ChronogenesisCoreV27_Part2

abbrev saturationDim : Nat := 3
abbrev stateSpaceCard : Nat := 2 ^ saturationDim
abbrev activeLogicValency : Nat := stateSpaceCard - 1
abbrev hurwitzSystemCount : Nat := saturationDim + 1
abbrev derivedFrictionQuantum : Nat := 2

namespace Level1_FanoLogic

abbrev FanoPoint := Fin activeLogicValency
abbrev FanoLine := FanoPoint × FanoPoint × FanoPoint

def fanoLines : List FanoLine :=
  [ (0, 1, 3), (1, 2, 4), (2, 3, 5), (3, 4, 6),
    (4, 5, 0), (5, 6, 1), (6, 0, 2) ]

def pointOnLine (p : FanoPoint) (l : FanoLine) : Bool :=
  p == l.1 || p == l.2.1 || p == l.2.2

def allFanoPoints : List FanoPoint := [0, 1, 2, 3, 4, 5, 6]

theorem fano_incidence_axioms :
    (allFanoPoints.length = 7) ∧
    (fanoLines.length = 7) ∧
    (∀ l ∈ fanoLines,
      l.1 ≠ l.2.1 ∧ l.2.1 ≠ l.2.2 ∧ l.1 ≠ l.2.2) ∧
    (∀ l ∈ fanoLines,
      (allFanoPoints.filter (fun p => pointOnLine p l)).length = 3) ∧
    (∀ p ∈ allFanoPoints,
      (fanoLines.filter (fun l => pointOnLine p l)).length = 3) ∧
    (∀ p ∈ allFanoPoints, ∀ q ∈ allFanoPoints, p ≠ q →
      (fanoLines.filter (fun l => pointOnLine p l && pointOnLine q l)).length = 1) ∧
    (∀ l1 ∈ fanoLines, ∀ l2 ∈ fanoLines, l1 ≠ l2 →
      (allFanoPoints.filter (fun p => pointOnLine p l1 && pointOnLine p l2)).length = 1) := by
  decide

abbrev Mat3F2 := Fin 8 × Fin 8 × Fin 8

def isInvertibleMat3F2 (m : Mat3F2) : Bool :=
  let c0 := m.1.val
  let c1 := m.2.1.val
  let c2 := m.2.2.val
  (c0 != 0) &&
  (c1 != 0) && (c1 != c0) &&
  (c2 != 0) && (c2 != c0) && (c2 != c1) && (c2 != (c0 ^^^ c1))

def psl27Elements : List Mat3F2 :=
  let f8 : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]
  f8.flatMap fun c0 => f8.flatMap fun c1 => f8.filterMap fun c2 =>
    let m : Mat3F2 := (c0, c1, c2)
    if isInvertibleMat3F2 m then some m else none

def fanoPointToVec : FanoPoint → Fin 8
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 4
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 6
  | ⟨5, _⟩ => 7
  | ⟨6, _⟩ => 5

def vecToFanoPoint (v : Fin 8) : FanoPoint :=
  match v.val with

  | 1 => 0 | 2 => 1 | 4 => 2 | 3 => 3
  | 6 => 4 | 7 => 5 | 5 => 6 | _ => 0

def applyMat3F2 (m : Mat3F2) (p : FanoPoint) : FanoPoint :=
  let v := (fanoPointToVec p).val
  let b0 := if (v &&& 1) != 0 then m.1.val else 0
  let b1 := if (v &&& 2) != 0 then m.2.1.val else 0
  let b2 := if (v &&& 4) != 0 then m.2.2.val else 0
  let res := (b0 ^^^ b1 ^^^ b2) % 8
  vecToFanoPoint ⟨res, Nat.mod_lt _ (by decide)⟩

def isCollinear (p q r : FanoPoint) : Bool :=
  fanoLines.any fun l => pointOnLine p l && pointOnLine q l && pointOnLine r l

theorem psl27_order_and_automorphisms :
    (psl27Elements.length = 168) ∧
    (psl27Elements.length = activeLogicValency * (activeLogicValency - 1) * (activeLogicValency - 3)) ∧
    (∀ m ∈ psl27Elements, ∀ p ∈ allFanoPoints, ∀ q ∈ allFanoPoints,
      p ≠ q → applyMat3F2 m p ≠ applyMat3F2 m q) ∧
    (∀ m ∈ psl27Elements, ∀ l ∈ fanoLines,
      isCollinear (applyMat3F2 m l.1) (applyMat3F2 m l.2.1) (applyMat3F2 m l.2.2) = true) := by
  native_decide

end Level1_FanoLogic

namespace Level2_OctonionsAndTamariTime

open Level1_FanoLogic

abbrev OctBasis := Fin stateSpaceCard

def octMulBasis (i j : OctBasis) : Int × OctBasis :=
  if i.val == 0 then (1, j)
  else if j.val == 0 then (1, i)
  else if i == j then (-1, 0)
  else
    let a := i.val - 1
    let b := j.val - 1
    let c := ((a + 1) ^^^ (b + 1)) - 1
    let sgn : Int :=
      if (b == (a + 1) % 7) || (b == (a + 2) % 7) || (b == (a + 4) % 7) then 1 else -1
    (sgn, ⟨(c + 1) % stateSpaceCard, Nat.mod_lt _ (by decide)⟩)

def octMulSigned (x y : Int × OctBasis) : Int × OctBasis :=
  let (s, k) := octMulBasis x.2 y.2
  (x.1 * y.1 * s, k)

def octAssociator (i j k : OctBasis) : Int × OctBasis :=
  let lhs := octMulSigned (octMulBasis i j) (1, k)
  let rhs := octMulSigned (1, i) (octMulBasis j k)
  (lhs.1 - rhs.1, lhs.2)

def pointToOct (p : FanoPoint) : OctBasis :=
  ⟨p.val + 1, by omega⟩

theorem octonion_fano_consistency :
    ∀ l ∈ fanoLines,
      let e1 := pointToOct l.1
      let e2 := pointToOct l.2.1
      let e3 := pointToOct l.2.2
      octMulBasis e1 e2 = (1, e3) ∧
      octMulBasis e2 e3 = (1, e1) ∧
      octMulBasis e3 e1 = (1, e2) ∧
      octMulBasis e2 e1 = (-1, e3) ∧
      octMulBasis e3 e2 = (-1, e1) ∧
      octMulBasis e1 e3 = (-1, e2) := by
  decide

theorem octonion_alternativity_and_moufang :
    (∀ i j : OctBasis,
      octMulSigned (octMulBasis i i) (1, j) = octMulSigned (1, i) (octMulBasis i j)) ∧
    (∀ i j : OctBasis,
      octMulSigned (octMulBasis j i) (1, i) = octMulSigned (1, j) (octMulBasis i i)) ∧
    (∀ i j : OctBasis,
      octMulSigned (octMulBasis i j) (1, i) = octMulSigned (1, i) (octMulBasis j i)) ∧
    (∀ i j k : OctBasis,
      octMulSigned (octMulSigned (1, i) (octMulBasis j i)) (1, k) =
      octMulSigned (1, i) (octMulSigned (1, j) (octMulBasis i k))) := by
  native_decide

theorem cayley_dickson_zero_divisor_witness :
    let hurwitzDims := (List.range hurwitzSystemCount).map (fun k => 2 ^ k)
    let e2 : OctBasis := 2
    let e3 : OctBasis := 3
    let e6 : OctBasis := 6
    let e7 : OctBasis := 7
    let p1a := octMulBasis e3 e6
    let p1b := octMulBasis e7 e2
    let p2a := octMulSigned (-1, e7) (1, e3)
    let p2b := octMulSigned (-1, e2) (1, e6)
    (hurwitzDims = 1 :: 2 :: 4 :: 8 :: []) ∧
    (hurwitzDims.length = 4) ∧
    (∀ i j : OctBasis, (octMulBasis i j).1 ≠ 0) ∧
    (p1a.2 = p1b.2 ∧ p1a.1 + p1b.1 = 0) ∧
    (p2a.2 = p2b.2 ∧ p2a.1 + p2b.1 = 0) := by
  decide

def allNonAssocTriples : List (OctBasis × OctBasis × OctBasis) :=
  let im : List OctBasis := [1, 2, 3, 4, 5, 6, 7]
  im.flatMap fun i => im.flatMap fun j => im.filterMap fun k =>
    if (octAssociator i j k).1 != 0 then some (i, j, k) else none

theorem tamari_associator_orientation :
    (allNonAssocTriples.length = 168) ∧
    (allNonAssocTriples.length = psl27Elements.length) ∧
    (∀ t ∈ allNonAssocTriples,
      let (i, j, k) := t
      let asc := octAssociator i j k
      (asc.1 = 2 ∨ asc.1 = -2) ∧
      (octAssociator k j i).1 = - asc.1 ∧
      (octAssociator k j i).2 = asc.2 ∧
      (octAssociator j i k).1 = - asc.1 ∧
      (octAssociator j i k).2 = asc.2) := by
  native_decide

end Level2_OctonionsAndTamariTime

namespace Level3_ObserverArithmetic

def absDiff (a b : Nat) : Nat :=
  if a ≥ b then a - b else b - a

def mulSym (eps a b : Nat) : Nat :=
  a * b + eps * absDiff a b

def obsMul (a b : Nat) : Nat :=
  mulSym derivedFrictionQuantum a b

theorem absDiff_comm (a b : Nat) : absDiff a b = absDiff b a := by
  dsimp [absDiff]; split <;> split <;> omega

theorem mulSym_comm (eps a b : Nat) : mulSym eps a b = mulSym eps b a := by
  dsimp [mulSym]; rw [Nat.mul_comm a b, absDiff_comm a b]

theorem mulSym_flexible (eps a b : Nat) :
    mulSym eps (mulSym eps a b) a = mulSym eps a (mulSym eps b a) := by
  rw [mulSym_comm eps b a, mulSym_comm eps (mulSym eps a b) a]

theorem mulSym_triple_mirror (eps a b c : Nat) :
    mulSym eps (mulSym eps c b) a = mulSym eps a (mulSym eps b c) := by
  rw [mulSym_comm eps c b, mulSym_comm eps (mulSym eps b c) a]

private theorem absDiff_of_ge {a b : Nat} (hab : a ≥ b) : absDiff a b = a - b := by
  dsimp [absDiff]; split <;> omega

theorem mulSym_shift_ge {eps a b : Nat} (hab : a ≥ b) (hae : a ≥ eps) :
    mulSym eps a b = (a - eps) * (b + eps) + eps * eps := by
  dsimp [mulSym]
  rw [absDiff_of_ge hab]
  have hge1 : eps * b ≤ a * eps := by
    calc eps * b ≤ eps * a := Nat.mul_le_mul_left eps hab
      _ = a * eps := Nat.mul_comm eps a
  have hge2 : eps * b + eps * eps ≤ a * b + a * eps := by
    have h0 : eps * (b + eps) ≤ a * (b + eps) := Nat.mul_le_mul_right (b + eps) hae
    rw [Nat.mul_add a b eps, Nat.mul_add eps b eps] at h0
    exact h0
  calc a * b + eps * (a - b)
      = a * b + (eps * a - eps * b) := by rw [Nat.mul_sub_left_distrib]
    _ = a * b + (a * eps - eps * b) := by rw [Nat.mul_comm eps a]
    _ = (a * b + a * eps) - eps * b := (Nat.add_sub_assoc hge1 (a * b)).symm
    _ = ((a * b + a * eps) + eps * eps) - (eps * b + eps * eps) :=
          (Nat.add_sub_add_right (a * b + a * eps) (eps * eps) (eps * b)).symm
    _ = ((a * b + a * eps) - (eps * b + eps * eps)) + eps * eps :=
          Nat.sub_add_comm hge2
    _ = (a * (b + eps) - eps * (b + eps)) + eps * eps := by
          rw [← Nat.mul_add a b eps, ← Nat.mul_add eps b eps]
    _ = (a - eps) * (b + eps) + eps * eps := by
          rw [← Nat.sub_mul a eps (b + eps)]

theorem unique_friction_quantum_threshold :
    (∀ eps : Nat, eps ≥ 1 → (mulSym eps eps eps = 4 ↔ eps = 2)) ∧
    (∀ u v : Nat, u ≥ v → obsMul (u + 2) (v + 2) = u * (v + 4) + 4) := by
  refine ⟨?_, ?_⟩
  · intro eps heps
    have hdiag : mulSym eps eps eps = eps * eps := by
      dsimp [mulSym, absDiff]
      rw [if_pos (Nat.le_refl eps), Nat.sub_self, Nat.mul_zero, Nat.add_zero]
    rw [hdiag]
    constructor
    · intro h
      rcases eps with _ | _ | _ | k
      · omega
      · omega
      · rfl
      · have hsq : (k + 3) * (k + 3) ≥ 3 * 3 := Nat.mul_le_mul (by omega) (by omega)
        omega
    · intro h
      rw [h]
      decide
  · intro u v huv
    change mulSym 2 (u + 2) (v + 2) = u * (v + 4) + 4
    have h := mulSym_shift_ge (eps := 2) (a := u + 2) (b := v + 2) (by omega) (by omega)
    have hsub : u + 2 - 2 = u := by omega
    have hadd : v + 2 + 2 = v + 4 := by omega
    rw [hsub, hadd] at h
    exact h

theorem mulSym2_of_ge {x y : Nat} (hxy : x ≥ y) :
    mulSym 2 x y = x * y + 2 * (x - y) := by
  dsimp [mulSym, absDiff]; split <;> omega

theorem mulSym2_of_lt {x y : Nat} (hxy : x < y) :
    mulSym 2 x y = x * y + 2 * (y - x) := by
  dsimp [mulSym, absDiff]; split <;> omega

theorem obsMul_non_associative_and_associator :
    (obsMul (obsMul 4 2) 2 ≠ obsMul 4 (obsMul 2 2)) ∧
    (obsMul (obsMul 4 2) 2 = 44) ∧
    (obsMul 4 (obsMul 2 2) = 16) := by
  decide

end Level3_ObserverArithmetic

end ChronogenesisCoreV27_Part2

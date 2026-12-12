namespace ChronogenesisCoreV27_Block4

def absDiff (a b : Nat) : Nat := if a ≥ b then a - b else b - a
def obsMul (a b : Nat) : Nat := a * b + 2 * absDiff a b

theorem obsMul_comm (a b : Nat) : obsMul a b = obsMul b a := by
  dsimp [obsMul, absDiff]
  rw [Nat.mul_comm a b]
  split <;> split <;> omega

def isComposite2 (n : Nat) : Bool :=
  (List.range (n + 1)).any fun a =>
    (List.range (n + 1)).any fun b =>
      a ≥ 2 && b ≥ 2 && obsMul a b == n

def isAtom2 (n : Nat) : Bool :=
  n ≥ 2 && !isComposite2 n

theorem small_atoms_classification :
    isAtom2 2 = true ∧ isAtom2 3 = true ∧ isAtom2 5 = true ∧
    isAtom2 6 = true ∧ isAtom2 7 = true ∧ isAtom2 10 = true ∧
    isAtom2 11 = true ∧ isAtom2 13 = true ∧ isAtom2 15 = true ∧
    isComposite2 4 = true ∧ isComposite2 8 = true ∧ isComposite2 9 = true ∧
    isComposite2 12 = true ∧ isComposite2 14 = true ∧ isComposite2 16 = true := by
  decide

def assocDefect (a b c : Nat) : Nat :=
  absDiff (obsMul (obsMul a b) c) (obsMul a (obsMul b c))

theorem associator_defect_witness :
    obsMul (obsMul 2 3) 5 = 46 ∧
    obsMul 2 (obsMul 3 5) = 72 ∧
    assocDefect 2 3 5 = 26 ∧
    assocDefect 2 3 5 > 0 := by
  decide

theorem self_sync_zero_defect (a : Nat) :
    obsMul a a = a * a ∧ assocDefect a a a = 0 := by
  have h1 : obsMul a a = a * a := by
    dsimp [obsMul, absDiff]
    split <;> omega
  have h2 : assocDefect a a a = 0 := by
    unfold assocDefect
    rw [obsMul_comm (obsMul a a) a]
    dsimp [absDiff]
    split <;> omega
  exact ⟨h1, h2⟩

theorem twin_shift_identity (p : Nat) (hp : p ≥ 2) :
    obsMul (p + 2) (p - 2) = p * p + 4 := by
  have hdiff : absDiff (p + 2) (p - 2) = 4 := by
    dsimp [absDiff]
    split <;> omega
  dsimp [obsMul]
  rw [hdiff]
  have h1 : (p + 2) * (p - 2) = p * (p - 2) + 2 * (p - 2) := Nat.add_mul p 2 (p - 2)
  rw [h1, Nat.mul_sub_left_distrib, Nat.mul_comm p 2]
  have hsq : p * p ≥ 2 * p := Nat.mul_le_mul_right p hp
  generalize p * p = q at hsq ⊢
  omega

end ChronogenesisCoreV27_Block4

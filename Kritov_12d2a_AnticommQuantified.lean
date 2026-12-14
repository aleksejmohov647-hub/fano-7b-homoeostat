/-
  Kritov_12d2a_AnticommQuantified.lean
  Micro-module 4a-2a (Pure Lean 4):
  Quantified off-diagonal anticommutators {A_p, A_q} and {B_p, B_q} (∀ p ≠ q : Fin 4)
  with formal exact non-zero count (nnz = 4) proving rank-4 compression boundary defect.
-/

namespace Cl40AnticommQuant

abbrev Idx := Fin 14
abbrev Mat14 := Idx → Idx → Int

def i0 : Idx := ⟨0, by decide⟩
def i1 : Idx := ⟨1, by decide⟩
def i2 : Idx := ⟨2, by decide⟩
def i3 : Idx := ⟨3, by decide⟩
def i4 : Idx := ⟨4, by decide⟩
def i5 : Idx := ⟨5, by decide⟩
def i6 : Idx := ⟨6, by decide⟩
def i7 : Idx := ⟨7, by decide⟩
def i8 : Idx := ⟨8, by decide⟩
def i9 : Idx := ⟨9, by decide⟩
def i10 : Idx := ⟨10, by decide⟩
def i11 : Idx := ⟨11, by decide⟩
def i12 : Idx := ⟨12, by decide⟩
def i13 : Idx := ⟨13, by decide⟩

def sum14 (f : Idx → Int) : Int :=
  f i0 + f i1 + f i2 + f i3 + f i4 + f i5 + f i6 +
  f i7 + f i8 + f i9 + f i10 + f i11 + f i12 + f i13

def matMul (X Y : Mat14) : Mat14 := fun i j => sum14 (fun k => X i k * Y k j)
def matAdd (X Y : Mat14) : Mat14 := fun i j => X i j + Y i j

def nnzMat (X : Mat14) : Int :=
  sum14 (fun i => sum14 (fun j => if X i j == 0 then 0 else 1))

def all14 (p : Idx → Bool) : Bool :=
  p i0 && p i1 && p i2 && p i3 && p i4 && p i5 && p i6 &&
  p i7 && p i8 && p i9 && p i10 && p i11 && p i12 && p i13

theorem forall_fin14 {p : Idx → Bool} (h : all14 p = true) : ∀ i : Idx, p i = true := by
  simp only [all14, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
  intro ⟨k, _⟩
  match k with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5
  | 6 => exact h6
  | 7 => exact h7
  | 8 => exact h8
  | 9 => exact h9
  | 10 => exact h10
  | 11 => exact h11
  | 12 => exact h12
  | 13 => exact h13

def all4 (p : Fin 4 → Bool) : Bool :=
  p ⟨0, by decide⟩ && p ⟨1, by decide⟩ && p ⟨2, by decide⟩ && p ⟨3, by decide⟩

theorem forall_fin4 {p : Fin 4 → Bool} (h : all4 p = true) : ∀ j : Fin 4, p j = true := by
  simp only [all4, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  intro ⟨k, _⟩
  match k with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3

def popcount4 (m : Nat) : Nat :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) + ((m >>> 3) &&& 1)

def clSign (a b : Nat) : Int :=
  let swaps := ((b &&& 1) * popcount4 (a >>> 1)) +
    (((b >>> 1) &&& 1) * popcount4 (a >>> 2)) + (((b >>> 2) &&& 1) * popcount4 (a >>> 3))
  if swaps % 2 == 0 then 1 else -1

def phaseFactor (mc : Nat) : Int := if popcount4 mc % 2 == 1 then 1 else -1

def genA (j : Fin 4) : Mat14 := fun r c =>
  let bc := c.val + 1
  let br := r.val + 1
  let bj := 1 <<< j.val
  if (bj ^^^ bc) == br then phaseFactor bc * clSign bj bc else 0

def genB (j : Fin 4) : Mat14 := fun r c =>
  let bc := c.val + 1
  let br := r.val + 1
  let bj := 1 <<< j.val
  if (bc ^^^ bj) == br then phaseFactor bc * clSign bc bj else 0

def anticommA (p q : Fin 4) : Mat14 := matAdd (matMul (genA p) (genA q)) (matMul (genA q) (genA p))
def anticommB (p q : Fin 4) : Mat14 := matAdd (matMul (genB p) (genB q)) (matMul (genB q) (genB p))

def checkAnticommNnz4 : Bool :=
  all4 (fun p => all4 (fun q =>
    if p == q then true
    else (nnzMat (anticommA p q) == 4) && (nnzMat (anticommB p q) == 4) &&
         all14 (fun r => all14 (fun c =>
           let bc := c.val + 1
           let bp := 1 <<< p.val
           let bq := 1 <<< q.val
           let isBoundary := bc == bp || bc == bq || bc == (15 ^^^ bp) || bc == (15 ^^^ bq)
           if !isBoundary then (anticommA p q r c == 0) && (anticommB p q r c == 0) else true))))

theorem anticomm_exact_boundary_nnz4 :
    ∀ p q : Fin 4, p ≠ q →
      nnzMat (anticommA p q) = 4 ∧ nnzMat (anticommB p q) = 4 := by
  have h : checkAnticommNnz4 = true := by decide +kernel
  intro p q hpq
  have hp := forall_fin4 (forall_fin4 h p) q
  have hne : (p == q) = false := beq_eq_false_iff_ne.mpr hpq
  simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨hp.1.1, hp.1.2⟩

end Cl40AnticommQuant

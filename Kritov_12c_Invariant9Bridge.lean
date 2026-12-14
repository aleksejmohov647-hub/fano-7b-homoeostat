/-
  Kritov_12c_Invariant9Bridge.lean (Part 1: Soundness Bridge & 2*F(0,13) Exclusion)
-/

namespace IntegralLatticeCl40Inv9Def

abbrev Idx := Fin 14
abbrev Mat14 := Idx → Idx → Int

def matSmul (c : Int) (X : Mat14) : Mat14 := fun i j => c * X i j
def E (u v : Idx) : Mat14 := fun i j => if i = u ∧ j = v then 1 else 0
def F (u v : Idx) : Mat14 := fun i j => E u v i j - E v u i j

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

def F013 : Mat14 := F i0 i13

def compIdx (u : Idx) : Idx := ⟨13 - u.val, by omega⟩

def tau (X : Mat14) : Int :=
  X i0 i13 + X i1 i12 + X i2 i11 + X i3 i10 + X i4 i9 + X i5 i8 + X i6 i7

def Invariant9 (X : Mat14) : Prop :=
  (∀ i j, X i j = - X j i) ∧
  (∀ u v, (X u v - X (compIdx u) (compIdx v)) % 2 = 0) ∧
  (∀ u, X u (compIdx u) % 2 = 0) ∧
  (tau X % 4 = 0)

def all14 (p : Idx → Bool) : Bool :=
  p i0 && p i1 && p i2 && p i3 && p i4 && p i5 && p i6 &&
  p i7 && p i8 && p i9 && p i10 && p i11 && p i12 && p i13

theorem forall_fin14 {p : Idx → Bool} (h : all14 p = true) : ∀ i : Idx, p i = true := by
  simp only [all14, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
  intro ⟨k, hk⟩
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

def checkInv9 (X : Mat14) : Bool :=
  all14 (fun i => all14 (fun j => decide (X i j = - X j i))) &&
  all14 (fun u => all14 (fun v => decide ((X u v - X (compIdx u) (compIdx v)) % 2 = 0))) &&
  all14 (fun u => decide (X u (compIdx u) % 2 = 0)) &&
  decide (tau X % 4 = 0)

theorem inv9_of_checkInv9 {X : Mat14} (h : checkInv9 X = true) : Invariant9 X := by
  simp only [checkInv9, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hskew, hcomp⟩, hanti⟩, htau⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    exact of_decide_eq_true (forall_fin14 (forall_fin14 hskew i) j)
  · intro u v
    exact of_decide_eq_true (forall_fin14 (forall_fin14 hcomp u) v)
  · intro u
    exact of_decide_eq_true (forall_fin14 hanti u)
  · exact of_decide_eq_true htau

theorem not_inv9_two_F013 : ¬ Invariant9 (matSmul 2 F013) := by
  intro h
  rcases h with ⟨_, _, _, htau⟩
  have hval : tau (matSmul 2 F013) % 4 = 2 := by decide +kernel
  omega

end IntegralLatticeCl40Inv9Def

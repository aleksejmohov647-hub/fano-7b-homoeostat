/-
  Kritov_12c_Invariant9Bridge.lean
  Micro-module 3: Soundness bridge checkInv9 X = true -> Invariant9 X,
  verification of all 5 generators, and exclusion of 2 * F(0,13).
-/

namespace IntegralLatticeCl40Inv9Bridge

abbrev Idx := Fin 14
abbrev Mat14 := Idx → Idx → Int

def matSmul (c : Int) (X : Mat14) : Mat14 := fun i j => c * X i j
def E (u v : Idx) : Mat14 := fun i j => if i = u ∧ j = v then 1 else 0
def F (u v : Idx) : Mat14 := fun i j => E u v i j - E v u i j
def F013 : Mat14 := F ⟨0, by decide⟩ ⟨13, by decide⟩

def compIdx (u : Idx) : Idx := ⟨13 - u.val, by omega⟩

def tau (X : Mat14) : Int :=
  X ⟨0, by decide⟩ ⟨13, by decide⟩ + X ⟨1, by decide⟩ ⟨12, by decide⟩ +
  X ⟨2, by decide⟩ ⟨11, by decide⟩ + X ⟨3, by decide⟩ ⟨10, by decide⟩ +
  X ⟨4, by decide⟩ ⟨9, by decide⟩ + X ⟨5, by decide⟩ ⟨8, by decide⟩ +
  X ⟨6, by decide⟩ ⟨7, by decide⟩

def Invariant9 (X : Mat14) : Prop :=
  (∀ i j, X i j = - X j i) ∧
  (∀ u v, (X u v - X (compIdx u) (compIdx v)) % 2 = 0) ∧
  (∀ u, X u (compIdx u) % 2 = 0) ∧
  (tau X % 4 = 0)

def all14 (p : Idx → Bool) : Bool :=
  p ⟨0, by decide⟩ && p ⟨1, by decide⟩ && p ⟨2, by decide⟩ && p ⟨3, by decide⟩ &&
  p ⟨4, by decide⟩ && p ⟨5, by decide⟩ && p ⟨6, by decide⟩ && p ⟨7, by decide⟩ &&
  p ⟨8, by decide⟩ && p ⟨9, by decide⟩ && p ⟨10, by decide⟩ && p ⟨11, by decide⟩ &&
  p ⟨12, by decide⟩ && p ⟨13, by decide⟩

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

def zRow : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0]

def ofList14 (rows : List (List Int)) : Mat14 :=
  fun i j => ((rows.getD i.val []).getD j.val 0)

def A0 : Mat14 := ofList14 [
  zRow,
,
  [0,-1,0,0,0,0,0,0,0,0,0,0,0,0],
,
  [0,0,0,-1,0,0,0,0,0,0,0,0,0,0],
,
  [0,0,0,0,0,-1,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,-1,0,0,0,0,0],
,
  [0,0,0,0,0,0,0,0,0,0,-1,0,0,0],
,
  [0,0,0,0,0,0,0,0,0,0,0,0,-1,0],
,
  zRow
]

def A1 : Mat14 := ofList14 [
  [0,0,0,0,0,0,0,0,0,0,0,-1,0,0],
,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,-1],
,
  [0,0,0,0,0,0,0,0,-1,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,-1,0,0,0,0],
  zRow,
  [0,0,0,-1,0,0,0,0,0,0,0,0,0,0],
,
 ,
  zRow,
,
  [0,-1,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,1,0,0,0,0,0,0,0,0,0,0,0]
]

def A2 : Mat14 := ofList14 [,
  [0,0,0,0,0,0,0,0,0,0,-1,0,0,0],
  [0,0,0,0,0,0,-1,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,-1,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,-1],
  zRow,
,
  zRow,
,
  [-1,0,0,0,0,0,0,0,0,0,0,0,0,0],
,
  [0,0,0,0,0,0,0,0,-1,0,0,0,0,0],
,
  [0,0,0,0,1,0,0,0,0,0,0,0,0,0]
]

def A3 : Mat14 := ofList14 [
  [0,0,0,0,0,-1,0,0,0,0,0,0,0,0],
,
  [0,0,0,0,0,0,0,0,0,0,-1,0,0,0],
,
  [0,0,0,0,0,0,0,-1,0,0,0,0,0,0],
,
  [0,-1,0,0,0,0,0,0,0,0,0,0,0,0],
,
  [0,0,0,0,0,0,0,0,0,0,0,0,0,-1],
,
 ,
  [0,0,0,-1,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,-1,0,0,0,0],
  [0,0,0,0,0,0,0,0,1,0,0,0,0,0]
]

def B0 : Mat14 := ofList14 [
  zRow,
  [0,0,-1,0,0,0,0,0,0,0,0,0,0,0],
,
  [0,0,0,0,-1,0,0,0,0,0,0,0,0,0],
,
  [0,0,0,0,0,0,-1,0,0,0,0,0,0,0],
,
  [0,0,0,0,0,0,0,0,-1,0,0,0,0,0],
,
  [0,0,0,0,0,0,0,0,0,0,-1,0,0,0],
,
  [0,0,0,0,0,0,0,0,0,0,0,0,-1,0],
,
  zRow
]

theorem inv9_A0 : Invariant9 A0 := inv9_of_checkInv9 (by decide)
theorem inv9_A1 : Invariant9 A1 := inv9_of_checkInv9 (by decide)
theorem inv9_A2 : Invariant9 A2 := inv9_of_checkInv9 (by decide)
theorem inv9_A3 : Invariant9 A3 := inv9_of_checkInv9 (by decide)
theorem inv9_B0 : Invariant9 B0 := inv9_of_checkInv9 (by decide)

theorem not_inv9_two_F013 : ¬ Invariant9 (matSmul 2 F013) := by
  intro h
  rcases h with ⟨_, _, _, htau⟩
  have hval : tau (matSmul 2 F013) % 4 = 2 := by decide
  omega

end IntegralLatticeCl40Inv9Bridge

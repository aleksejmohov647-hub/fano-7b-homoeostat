/-
  Kritov_12a_Invariant9Base.lean
  Exact Formula 9 Lie-closed invariant (dim mod 2 = 42, zero anti-diagonal mod 2):
  verified on the 5 generators, violated on 2*F(0,13), and closed under Z-linear ops.
-/

namespace IntegralLatticeCl40Inv9Base

abbrev Idx := Fin 14
abbrev Mat14 := Idx → Idx → Int

def matAdd (X Y : Mat14) : Mat14 := fun i j => X i j + Y i j
def matSub (X Y : Mat14) : Mat14 := fun i j => X i j - Y i j
def matSmul (c : Int) (X : Mat14) : Mat14 := fun i j => c * X i j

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
  let swaps :=
    ((b &&& 1) * popcount4 (a >>> 1)) +
    (((b >>> 1) &&& 1) * popcount4 (a >>> 2)) +
    (((b >>> 2) &&& 1) * popcount4 (a >>> 3))
  if swaps % 2 == 0 then 1 else -1

def phaseFactor (mc : Nat) : Int :=
  if popcount4 mc % 2 == 1 then 1 else -1

def genA_raw (j : Fin 4) : Mat14 := fun row col =>
  let bCol := col.val + 1
  let bRow := row.val + 1
  let bitJ := 1 <<< j.val
  let bProd := bitJ ^^^ bCol
  if bProd == bRow then phaseFactor bCol * clSign bitJ bCol else 0

def genB0_raw : Mat14 := fun row col =>
  let bCol := col.val + 1
  let bRow := row.val + 1
  let bProd := bCol ^^^ 1
  if bProd == bRow then phaseFactor bCol * clSign bCol 1 else 0

def A0 : Mat14 := (packGrid (genA_raw ⟨0, by decide⟩)).get
def A1 : Mat14 := (packGrid (genA_raw ⟨1, by decide⟩)).get
def A2 : Mat14 := (packGrid (genA_raw ⟨2, by decide⟩)).get
def A3 : Mat14 := (packGrid (genA_raw ⟨3, by decide⟩)).get
def B0 : Mat14 := (packGrid genB0_raw).get

def F013 : Mat14 := fun r c =>
  if r.val == 0 && c.val == 13 then 1
  else if r.val == 13 && c.val == 0 then -1
  else 0

/-! ### Exact Lie-Closed Formula 9 Invariant -/

def compIdx (u : Idx) : Idx := ⟨13 - u.val, by omega⟩

def sum7 (f : Fin 7 → Int) : Int :=
  f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
  f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩

def tau (X : Mat14) : Int :=
  sum7 (fun u => X ⟨u.val, by omega⟩ ⟨13 - u.val, by omega⟩)

def Invariant9 (X : Mat14) : Prop :=
  (∀ i j, X i j = - X j i) ∧
  (∀ u v, (X u v - X (compIdx u) (compIdx v)) % 2 = 0) ∧
  (∀ u, X u (compIdx u) % 2 = 0) ∧
  (tau X % 4 = 0)

theorem inv9_gens :
    Invariant9 A0 ∧ Invariant9 A1 ∧ Invariant9 A2 ∧ Invariant9 A3 ∧ Invariant9 B0 := by
  decide

theorem two_F013_breaks_inv9 : ¬ Invariant9 (matSmul 2 F013) := by
  decide

theorem inv9_add {X Y : Mat14} (hX : Invariant9 X) (hY : Invariant9 Y) :
    Invariant9 (matAdd X Y) := by
  rcases hX with ⟨hXskew, hXcomp, hXanti, hXtau⟩
  rcases hY with ⟨hYskew, hYcomp, hYanti, hYtau⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j; simp only [matAdd]; have := hXskew i j; have := hYskew i j; omega
  · intro u v; simp only [matAdd]; have := hXcomp u v; have := hYcomp u v; omega
  · intro u; simp only [matAdd]; have := hXanti u; have := hYanti u; omega
  · simp only [tau, sum7, matAdd] at hXtau hYtau ⊢; omega

theorem inv9_sub {X Y : Mat14} (hX : Invariant9 X) (hY : Invariant9 Y) :
    Invariant9 (matSub X Y) := by
  rcases hX with ⟨hXskew, hXcomp, hXanti, hXtau⟩
  rcases hY with ⟨hYskew, hYcomp, hYanti, hYtau⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j; simp only [matSub]; have := hXskew i j; have := hYskew i j; omega
  · intro u v; simp only [matSub]; have := hXcomp u v; have := hYcomp u v; omega
  · intro u; simp only [matSub]; have := hXanti u; have := hYanti u; omega
  · simp only [tau, sum7, matSub] at hXtau hYtau ⊢; omega

theorem inv9_smul (c : Int) {X : Mat14} (hX : Invariant9 X) :
    Invariant9 (matSmul c X) := by
  rcases hX with ⟨hXskew, hXcomp, hXanti, hXtau⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j; simp only [matSmul]; rw [hXskew i j]; exact Int.mul_neg c (X j i)
  · intro u v
    simp only [matSmul]
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero (hXcomp u v)
    have h1 : c * X u v - c * X (compIdx u) (compIdx v) = 2 * (c * k) := by
      rw [← Int.mul_sub, hk, ← Int.mul_assoc, Int.mul_comm c 2, Int.mul_assoc]
    rw [h1]
    exact Int.mul_emod_right 2 (c * k)
  · intro u
    simp only [matSmul]
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero (hXanti u)
    have h1 : c * X u (compIdx u) = 2 * (c * k) := by
      rw [hk, ← Int.mul_assoc, Int.mul_comm c 2, Int.mul_assoc]
    rw [h1]
    exact Int.mul_emod_right 2 (c * k)
  · simp only [tau, sum7, matSmul] at hXtau ⊢
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hXtau
    have hsum :
        c * X ⟨0, by decide⟩ ⟨13, by decide⟩ + c * X ⟨1, by decide⟩ ⟨12, by decide⟩ +
        c * X ⟨2, by decide⟩ ⟨11, by decide⟩ + c * X ⟨3, by decide⟩ ⟨10, by decide⟩ +
        c * X ⟨4, by decide⟩ ⟨9, by decide⟩ + c * X ⟨5, by decide⟩ ⟨8, by decide⟩ +
        c * X ⟨6, by decide⟩ ⟨7, by decide⟩ = 4 * (c * k) := by
      repeat rw [← Int.mul_add]
      rw [hk, ← Int.mul_assoc, Int.mul_comm c 4, Int.mul_assoc]
    rw [hsum]
    exact Int.mul_emod_right 4 (c * k)

end IntegralLatticeCl40Inv9Base

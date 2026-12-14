/-
  Kritov_12b_Invariant9Linear.lean
  Micro-module 2: Propositional Formula 9 invariant and closure under Z-linear operations.
-/

namespace IntegralLatticeCl40Inv9Linear

abbrev Idx := Fin 14
abbrev Mat14 := Idx → Idx → Int

def matAdd (X Y : Mat14) : Mat14 := fun i j => X i j + Y i j
def matSub (X Y : Mat14) : Mat14 := fun i j => X i j - Y i j
def matSmul (c : Int) (X : Mat14) : Mat14 := fun i j => c * X i j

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

theorem inv9_add {X Y : Mat14} (hX : Invariant9 X) (hY : Invariant9 Y) :
    Invariant9 (matAdd X Y) := by
  rcases hX with ⟨hXskew, hXcomp, hXanti, hXtau⟩
  rcases hY with ⟨hYskew, hYcomp, hYanti, hYtau⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j; simp only [matAdd]; have := hXskew i j; have := hYskew i j; omega
  · intro u v; simp only [matAdd]; have := hXcomp u v; have := hYcomp u v; omega
  · intro u; simp only [matAdd]; have := hXanti u; have := hYanti u; omega
  · simp only [tau, matAdd] at hXtau hYtau ⊢; omega

theorem inv9_sub {X Y : Mat14} (hX : Invariant9 X) (hY : Invariant9 Y) :
    Invariant9 (matSub X Y) := by
  rcases hX with ⟨hXskew, hXcomp, hXanti, hXtau⟩
  rcases hY with ⟨hYskew, hYcomp, hYanti, hYtau⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j; simp only [matSub]; have := hXskew i j; have := hYskew i j; omega
  · intro u v; simp only [matSub]; have := hXcomp u v; have := hYcomp u v; omega
  · intro u; simp only [matSub]; have := hXanti u; have := hYanti u; omega
  · simp only [tau, matSub] at hXtau hYtau ⊢; omega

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
  · simp only [tau, matSmul] at hXtau ⊢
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

end IntegralLatticeCl40Inv9Linear

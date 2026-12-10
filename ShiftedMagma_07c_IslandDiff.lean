/-
  ShiftedMagma_07c_IslandDiff.lean
  Автономный модуль 07c: эквивалентность двух форм критерия острова,
  классификация ε = 1 и жесткость шага приращений.
  Без импортов, без Mathlib, без `sorry`.
-/

namespace ShiftedMagma07c

/-- Предикат ассоциативного острова при `a ≤ b ≤ c`:
    `c(2a + ε + 1) + a(ε − 1) = 2b(a + ε)`. -/
def assocIslandEq (eps a b c : Nat) : Prop :=
  c * (2 * a + eps + 1) + a * (eps - 1) = 2 * b * (a + eps)

/-- Форма острова в приращениях (`u = b - a`, `w = c - b`):
    `(ε − 1)(b − a) = (2a + ε + 1)(c − b)`. -/
def assocIslandDiffEq (eps a b c : Nat) : Prop :=
  (eps - 1) * (b - a) = (2 * a + eps + 1) * (c - b)

/-- Эквивалентность двух записей критерия острова (Парадокс 6). -/
theorem assocIslandEq_iff_diff (eps a b c : Nat) (heps : 1 ≤ eps)
    (hab : a ≤ b) (hbc : b ≤ c) :
    assocIslandEq eps a b c ↔ assocIslandDiffEq eps a b c := by
  unfold assocIslandEq assocIslandDiffEq
  obtain ⟨u, rfl⟩ : ∃ u, b = a + u := ⟨b - a, by omega⟩
  obtain ⟨w, rfl⟩ : ∃ w, c = (a + u) + w := ⟨c - (a + u), by omega⟩
  rw [Nat.add_sub_cancel_left a u, Nat.add_sub_cancel_left (a + u) w]
  obtain ⟨e, rfl⟩ : ∃ e, eps = e + 1 := ⟨eps - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hm1 : ((a + u) + w) * (2 * a + (e + 1) + 1) =
      (a + u) * (2 * a + (e + 1) + 1) + w * (2 * a + (e + 1) + 1) := Nat.add_mul _ _ _
  have hm2 : (a + u) * (2 * a + (e + 1) + 1) =
      a * (2 * a + (e + 1) + 1) + u * (2 * a + (e + 1) + 1) := Nat.add_mul _ _ _
  have hm3 : a * (2 * a + (e + 1) + 1) = 2 * (a * a) + a * e + 2 * a := by
    rw [Nat.mul_add a (2 * a + (e + 1)) 1, Nat.mul_add a (2 * a) (e + 1),
      Nat.mul_add a e 1, Nat.mul_one, Nat.mul_left_comm a 2 a]
    omega
  have hm4 : u * (2 * a + (e + 1) + 1) = 2 * (a * u) + e * u + 2 * u := by
    rw [Nat.mul_add u (2 * a + (e + 1)) 1, Nat.mul_add u (2 * a) (e + 1),
      Nat.mul_add u e 1, Nat.mul_one, Nat.mul_left_comm u 2 a, Nat.mul_comm u a, Nat.mul_comm u e]
    omega
  have hm5 : a * e = e * a := Nat.mul_comm a e
  have hm6 : 2 * (a + u) * (a + (e + 1)) =
      2 * (a * a) + 2 * (e * a) + 2 * a + 2 * (a * u) + 2 * (e * u) + 2 * u := by
    rw [Nat.mul_add 2 a u, Nat.add_mul (2 * a) (2 * u) (a + (e + 1)),
      Nat.mul_add (2 * a) a (e + 1), Nat.mul_add (2 * a) e 1, Nat.mul_one,
      Nat.mul_add (2 * u) a (e + 1), Nat.mul_add (2 * u) e 1, Nat.mul_one,
      Nat.mul_assoc 2 a a, Nat.mul_assoc 2 a e, Nat.mul_comm a e,
      Nat.mul_assoc 2 u a, Nat.mul_comm u a, Nat.mul_assoc 2 u e, Nat.mul_comm u e]
    omega
  have hc1 : w * (2 * a + (e + 1) + 1) = (2 * a + (e + 1) + 1) * w := Nat.mul_comm _ _
  rw [hm1, hm2, hm3, hm4, hm5, hm6, hc1]
  omega

/-- Новая теорема 1: При ε = 1 условие острова выполнено тогда и только тогда, когда `b = c`. -/
theorem island_eps1_iff_eq (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    assocIslandEq 1 a b c ↔ b = c := by
  rw [assocIslandEq_iff_diff 1 a b c (Nat.le_refl 1) hab hbc]
  unfold assocIslandDiffEq
  simp only [Nat.sub_self, Nat.zero_mul]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hne
    have hmul : 0 < (2 * a + 1 + 1) * (c - b) := Nat.mul_pos (by omega) (by omega)
    omega
  · intro heq
    subst heq
    simp only [Nat.sub_self, Nat.mul_zero]

/-- Новая теорема 2: Жесткость шага — на любом острове с `a < b` правый шаг строго меньше левого (`c - b < b - a`). -/
theorem island_step_strict_lt (eps a b c : Nat) (heps : 1 ≤ eps)
    (hab_lt : a < b) (hbc : b ≤ c) (hisland : assocIslandEq eps a b c) :
    c - b < b - a := by
  have hab : a ≤ b := by omega
  rw [assocIslandEq_iff_diff eps a b c heps hab hbc] at hisland
  unfold assocIslandDiffEq at hisland
  apply Classical.byContradiction
  intro hge
  have hle_diff : b - a ≤ c - b := by omega
  have hsplit : 2 * a + eps + 1 = (eps - 1) + (2 * a + 2) := by omega
  have h1 : (eps - 1) * (b - a) < (2 * a + eps + 1) * (b - a) := by
    rw [hsplit, Nat.add_mul]
    have hpos : 0 < (2 * a + 2) * (b - a) := Nat.mul_pos (by omega) (by omega)
    omega
  have h2 : (2 * a + eps + 1) * (b - a) ≤ (2 * a + eps + 1) * (c - b) :=
    Nat.mul_le_mul_left (2 * a + eps + 1) hle_diff
  omega

/-- Новая теорема 3: Если `a = b` на острове при `ε ≥ 1`, то обязательно `b = c` (точка вырождена). -/
theorem island_eq_left_imp_eq_right (eps a c : Nat) (heps : 1 ≤ eps)
    (hac : a ≤ c) (hisland : assocIslandEq eps a a c) :
    a = c := by
  rw [assocIslandEq_iff_diff eps a a c heps (Nat.le_refl a) hac] at hisland
  unfold assocIslandDiffEq at hisland
  simp only [Nat.sub_self, Nat.mul_zero] at hisland
  apply Classical.byContradiction
  intro hne
  have hmul : 0 < (2 * a + eps + 1) * (c - a) := Nat.mul_pos (by omega) (by omega)
  omega

/-- Новая теорема 4: При ε = 2 не существует строгих островов `a < b < c` с малым шагом `b - a ≤ 2a + 2`. -/
theorem no_strict_island_eps2_small_step (a b c : Nat)
    (hab_lt : a < b) (hbc_lt : b < c) (hstep : b - a ≤ 2 * a + 2) :
    ¬ assocIslandEq 2 a b c := by
  intro hisland
  have hab : a ≤ b := by omega
  have hbc : b ≤ c := by omega
  rw [assocIslandEq_iff_diff 2 a b c (by omega) hab hbc] at hisland
  unfold assocIslandDiffEq at hisland
  have hsub2 : 2 - 1 = 1 := rfl
  rw [hsub2, Nat.one_mul] at hisland
  have hmul : (2 * a + 2 + 1) * 1 ≤ (2 * a + 2 + 1) * (c - b) :=
    Nat.mul_le_mul_left (2 * a + 2 + 1) (by omega)
  omega

end ShiftedMagma07c

/-
  ShiftedMagma_07d_MirrorMagma.lean
  Автономный модуль 07d: зеркальная (знаковая) магма на ℤ, слепой ассоциатор (Парадокс 7),
  кососимметрия и ассоциативные граничные семейства.
  Без импортов, без Mathlib, без `sorry`.
-/

namespace ShiftedMagma07d

/-- Зеркальная (знаковая) магма на ℤ: `a ⋆_ε b = ab + ε(a − b)`. -/
def mirrorOp (eps a b : Int) : Int :=
  a * b + eps * (a - b)

/-- Ассоциатор зеркальной магмы: `(a ⋆_ε b) ⋆_ε c − a ⋆_ε (b ⋆_ε c)`. -/
def mirrorAssoc (eps a b c : Int) : Int :=
  mirrorOp eps (mirrorOp eps a b) c - mirrorOp eps a (mirrorOp eps b c)

/-- Слепой ассоциатор зеркальной магмы (Парадокс 7): не зависит от среднего аргумента `b`. -/
theorem mirror_blind_associator (eps a b c : Int) :
    mirrorAssoc eps a b c = eps * (eps * (a - c) + 2 * a * c - a - c) := by
  unfold mirrorAssoc mirrorOp
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
  have htwo : (2 : Int) = 1 + 1 := rfl
  have hc : eps * (2 * (a * c)) = eps * (a * c) + eps * (a * c) := by
    rw [htwo, Int.add_mul, Int.one_mul, Int.mul_add]
  have hc1 : eps * (a * c) = a * (eps * c) := Int.mul_left_comm eps a c
  have hc2 : eps * (a * b) = a * (eps * b) := Int.mul_left_comm eps a b
  rw [hc, hc1, hc2]
  omega

/-- Независимость ассоциатора от среднего элемента `b`. -/
theorem mirror_associator_independent_of_middle (eps a b b' c : Int) :
    mirrorAssoc eps a b c = mirrorAssoc eps a b' c := by
  rw [mirror_blind_associator, mirror_blind_associator]

/-- Новая теорема 1: Диагональ совпадает с квадратом: `a ⋆_ε a = a²`. -/
theorem mirrorOp_diag (eps a : Int) :
    mirrorOp eps a a = a * a := by
  unfold mirrorOp
  simp only [Int.sub_self, Int.mul_zero, Int.add_zero]

/-- Новая теорема 2: Кососимметричный дефект коммутативности: `a ⋆_ε b − b ⋆_ε a = 2ε(a − b)`. -/
theorem mirrorOp_skew (eps a b : Int) :
    mirrorOp eps a b - mirrorOp eps b a = 2 * eps * (a - b) := by
  unfold mirrorOp
  have hcomm : b * a = a * b := Int.mul_comm b a
  have htwo : (2 : Int) = 1 + 1 := rfl
  rw [htwo]
  simp only [Int.mul_sub, Int.sub_mul, Int.add_mul, Int.one_mul]
  rw [hcomm]
  omega

/-- Новая теорема 3: При ε = 1 число `0` является правой единицей: `a ⋆_1 0 = a`. -/
theorem mirrorOp_eps1_zero_right (a : Int) :
    mirrorOp 1 a 0 = a := by
  unfold mirrorOp
  simp only [Int.mul_zero, Int.zero_add, Int.sub_zero, Int.one_mul]

/-- Новая теорема 4: При ε = 0 операция вырождается в обычное произведение (`mirrorAssoc 0 a b c = 0`). -/
theorem mirrorAssoc_eps0 (a b c : Int) :
    mirrorAssoc 0 a b c = 0 := by
  rw [mirror_blind_associator]
  simp only [Int.zero_mul]

/-- Новая теорема 5: Тройка `(0, b, 0)` всегда ассоциативна для любого среднего элемента `b`. -/
theorem mirrorAssoc_zero_ends (eps b : Int) :
    mirrorAssoc eps 0 b 0 = 0 := by
  rw [mirror_blind_associator]
  simp only [Int.sub_self, Int.mul_zero, Int.zero_mul]
  have hbracket : (0 : Int) + 0 - 0 - 0 = 0 := by omega
  rw [hbracket, Int.mul_zero]

/-- Новая теорема 6: Тройка `(1, b, 1)` всегда ассоциативна для любого среднего элемента `b`. -/
theorem mirrorAssoc_one_ends (eps b : Int) :
    mirrorAssoc eps 1 b 1 = 0 := by
  rw [mirror_blind_associator]
  simp only [Int.sub_self, Int.mul_zero]
  have hbracket : (0 : Int) + 2 * 1 * 1 - 1 - 1 = 0 := by omega
  rw [hbracket, Int.mul_zero]

end ShiftedMagma07d

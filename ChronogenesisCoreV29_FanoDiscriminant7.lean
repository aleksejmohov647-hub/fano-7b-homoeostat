namespace ChronogenesisCoreV29_FanoDiscriminant7

def quadMagma (a b : Int) : Int :=
  a * b + 2 * (a - b) * (a - b)

theorem quadMagma_comm (a b : Int) :
    quadMagma a b = quadMagma b a := by
  dsimp [quadMagma]
  have hmul : a * b = b * a := Int.mul_comm a b
  have hsq : (a - b) * (a - b) = (b - a) * (b - a) := by
    have hneg : a - b = -(b - a) := by omega
    rw [hneg, Int.neg_mul_neg]
  rw [hmul, hsq]

theorem quadMagma_poly_form (a b : Int) :
    quadMagma a b = 2 * a * a - 3 * a * b + 2 * b * b := by
  dsimp [quadMagma]
  have hsq : (a - b) * (a - b) = a * a - 2 * a * b + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : a * b = b * a := Int.mul_comm a b
    have e2 : 2 * a * b = a * b + a * b := by
      have : (2 : Int) * a = a + a := by omega
      rw [this, Int.add_mul]
    omega
  rw [hsq]
  omega

-- Фундаментальное тождество дискриминанта -7 (порядок плоскости Фано PG(2,2)):
-- 2 * (a ⋄_2 b) = (2a - b)^2 + 7b^2
theorem fano_discriminant_seven_left (a b : Int) :
    2 * quadMagma a b = (2 * a - b) * (2 * a - b) + 7 * b * b := by
  rw [quadMagma_poly_form]
  have hsq : (2 * a - b) * (2 * a - b) = 4 * a * a - 4 * a * b + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : 2 * a * (2 * a) = 4 * a * a := by ac_rfl
    have e2 : 2 * a * b = b * (2 * a) := Int.mul_comm _ _
    have e3 : 4 * a * b = 2 * a * b + 2 * a * b := by
      have : (4 : Int) * a = 2 * a + 2 * a := by omega
      rw [this, Int.add_mul]
    omega
  rw [hsq]
  omega

theorem fano_discriminant_seven_right (a b : Int) :
    2 * quadMagma a b = (2 * b - a) * (2 * b - a) + 7 * a * a := by
  rw [quadMagma_comm, fano_discriminant_seven_left]

end ChronogenesisCoreV29_FanoDiscriminant7

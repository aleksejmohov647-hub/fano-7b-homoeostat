namespace ChronogenesisCoreV29_FanoDiscriminant7

def quadMagma (a b : Int) : Int :=
  a * b + 2 * ((a - b) * (a - b))

theorem quadMagma_comm (a b : Int) :
    quadMagma a b = quadMagma b a := by
  dsimp [quadMagma]
  have hmul : a * b = b * a := Int.mul_comm a b
  have hsq : (a - b) * (a - b) = (b - a) * (b - a) := by
    have hneg : a - b = -(b - a) := by omega
    rw [hneg, Int.neg_mul_neg]
  rw [hmul, hsq]

theorem quadMagma_poly_form (a b : Int) :
    quadMagma a b = 2 * (a * a) - 3 * (a * b) + 2 * (b * b) := by
  dsimp [quadMagma]
  have hsq : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : b * a = a * b := Int.mul_comm b a
    rw [e1]
    generalize a * a = AA
    generalize a * b = AB
    generalize b * b = BB
    omega
  rw [hsq]
  generalize a * a = AA
  generalize a * b = AB
  generalize b * b = BB
  omega

theorem fano_discriminant_seven_left (a b : Int) :
    2 * quadMagma a b = (2 * a - b) * (2 * a - b) + 7 * (b * b) := by
  rw [quadMagma_poly_form]
  have hsq : (2 * a - b) * (2 * a - b) = 4 * (a * a) - 4 * (a * b) + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : 2 * a * (2 * a) = 4 * (a * a) := by
      have : 2 * a * (2 * a) = (2 * 2) * (a * a) := by ac_rfl
      simpa using this
    have e2 : 2 * a * b = 2 * (a * b) := Int.mul_assoc 2 a b
    have e3 : b * (2 * a) = 2 * (a * b) := by ac_rfl
    rw [e1, e2, e3]
    generalize a * a = AA
    generalize a * b = AB
    generalize b * b = BB
    omega
  rw [hsq]
  have h2_lhs : 2 * (2 * (a * a) - 3 * (a * b) + 2 * (b * b)) =
      4 * (a * a) - 6 * (a * b) + 4 * (b * b) := by
    rw [Int.mul_add, Int.mul_sub]
    have k1 : 2 * (2 * (a * a)) = 4 * (a * a) := by
      have : 2 * (2 * (a * a)) = (2 * 2) * (a * a) := (Int.mul_assoc 2 2 _).symm
      simpa using this
    have k2 : 2 * (3 * (a * b)) = 6 * (a * b) := by
      have : 2 * (3 * (a * b)) = (2 * 3) * (a * b) := (Int.mul_assoc 2 3 _).symm
      simpa using this
    have k3 : 2 * (2 * (b * b)) = 4 * (b * b) := by
      have : 2 * (2 * (b * b)) = (2 * 2) * (b * b) := (Int.mul_assoc 2 2 _).symm
      simpa using this
    rw [k1, k2, k3]
  rw [h2_lhs]
  generalize a * a = AA
  generalize a * b = AB
  generalize b * b = BB
  omega

theorem fano_discriminant_seven_right (a b : Int) :
    2 * quadMagma a b = (2 * b - a) * (2 * b - a) + 7 * (a * a) := by
  rw [quadMagma_comm, fano_discriminant_seven_left]

end ChronogenesisCoreV29_FanoDiscriminant7

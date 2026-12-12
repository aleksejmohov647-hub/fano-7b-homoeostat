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
    8 * quadMagma a b = (4 * a - 3 * b) * (4 * a - 3 * b) + 7 * (b * b) := by
  rw [quadMagma_poly_form]
  have hsq : (4 * a - 3 * b) * (4 * a - 3 * b) = 16 * (a * a) - 24 * (a * b) + 9 * (b * b) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : 4 * a * (4 * a) = 16 * (a * a) := by
      have : 4 * a * (4 * a) = (4 * 4) * (a * a) := by ac_rfl
      simpa using this
    have e2 : 4 * a * (3 * b) = 12 * (a * b) := by
      have : 4 * a * (3 * b) = (4 * 3) * (a * b) := by ac_rfl
      simpa using this
    have e3 : 3 * b * (4 * a) = 12 * (a * b) := by
      have : 3 * b * (4 * a) = (3 * 4) * (a * b) := by ac_rfl
      simpa using this
    have e4 : 3 * b * (3 * b) = 9 * (b * b) := by
      have : 3 * b * (3 * b) = (3 * 3) * (b * b) := by ac_rfl
      simpa using this
    rw [e1, e2, e3, e4]
    generalize a * a = AA
    generalize a * b = AB
    generalize b * b = BB
    omega
  rw [hsq]
  have h8_lhs : 8 * (2 * (a * a) - 3 * (a * b) + 2 * (b * b)) =
      16 * (a * a) - 24 * (a * b) + 16 * (b * b) := by
    rw [Int.mul_add, Int.mul_sub]
    have k1 : 8 * (2 * (a * a)) = 16 * (a * a) := by
      have : 8 * (2 * (a * a)) = (8 * 2) * (a * a) := (Int.mul_assoc 8 2 _).symm
      simpa using this
    have k2 : 8 * (3 * (a * b)) = 24 * (a * b) := by
      have : 8 * (3 * (a * b)) = (8 * 3) * (a * b) := (Int.mul_assoc 8 3 _).symm
      simpa using this
    have k3 : 8 * (2 * (b * b)) = 16 * (b * b) := by
      have : 8 * (2 * (b * b)) = (8 * 2) * (b * b) := (Int.mul_assoc 8 2 _).symm
      simpa using this
    rw [k1, k2, k3]
  rw [h8_lhs]
  generalize a * a = AA
  generalize a * b = AB
  generalize b * b = BB
  omega

theorem fano_discriminant_seven_right (a b : Int) :
    8 * quadMagma a b = (4 * b - 3 * a) * (4 * b - 3 * a) + 7 * (a * a) := by
  rw [quadMagma_comm, fano_discriminant_seven_left]

end ChronogenesisCoreV29_FanoDiscriminant7

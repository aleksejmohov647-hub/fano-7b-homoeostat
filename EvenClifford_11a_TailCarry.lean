namespace EvenClifford11a

/-- Parity bit (`0` or `1`) of any integer via Euclidean remainder mod 2. -/
def parityNat (x : Int) : Nat :=
  (x % 2).natAbs

/-- Boolean parity flag matching `Bool`-indexed syndrome coordinates. -/
def parityBool (x : Int) : Bool :=
  decide (x % 2 ≠ 0)

/-- Linear (multiplication-free) carry in `{0, 2}` lifting `Z/2Z` to `Z/4Z`. -/
def bitCarryMod4 (x y : Int) : Nat :=
  if parityBool x && parityBool y then 2 else 0

/-- Lift of a parity bit to `Fin 4`. -/
def parityFin4 (x : Int) : Fin 4 :=
  ⟨parityNat x, by unfold parityNat; omega⟩

theorem parityNat_le_one (x : Int) : parityNat x ≤ 1 := by
  unfold parityNat; omega

theorem parityNat_neg (x : Int) : parityNat (-x) = parityNat x := by
  unfold parityNat; omega

theorem parityBool_eq_false_of_emod2_eq_zero {x : Int} (h : x % 2 = 0) :
    parityBool x = false := by
  unfold parityBool
  rw [h]
  rfl

theorem parityBool_eq_true_of_emod2_ne_zero {x : Int} (h : x % 2 ≠ 0) :
    parityBool x = true := by
  have h1 : x % 2 = 1 := by omega
  unfold parityBool
  rw [h1]
  rfl

theorem parityBool_neg (x : Int) : parityBool (-x) = parityBool x := by
  by_cases h : x % 2 = 0
  · have hneg : (-x) % 2 = 0 := by omega
    rw [parityBool_eq_false_of_emod2_eq_zero hneg, parityBool_eq_false_of_emod2_eq_zero h]
  · have hneg : (-x) % 2 ≠ 0 := by omega
    rw [parityBool_eq_true_of_emod2_ne_zero hneg, parityBool_eq_true_of_emod2_ne_zero h]

theorem parityBool_add (x y : Int) :
    parityBool (x + y) = xor (parityBool x) (parityBool y) := by
  by_cases hx : x % 2 = 0 <;> by_cases hy : y % 2 = 0
  · have hxy : (x + y) % 2 = 0 := by omega
    rw [parityBool_eq_false_of_emod2_eq_zero hxy,
        parityBool_eq_false_of_emod2_eq_zero hx,
        parityBool_eq_false_of_emod2_eq_zero hy]
    rfl
  · have hxy : (x + y) % 2 ≠ 0 := by omega
    rw [parityBool_eq_true_of_emod2_ne_zero hxy,
        parityBool_eq_false_of_emod2_eq_zero hx,
        parityBool_eq_true_of_emod2_ne_zero hy]
    rfl
  · have hxy : (x + y) % 2 ≠ 0 := by omega
    rw [parityBool_eq_true_of_emod2_ne_zero hxy,
        parityBool_eq_true_of_emod2_ne_zero hx,
        parityBool_eq_false_of_emod2_eq_zero hy]
    rfl
  · have hxy : (x + y) % 2 = 0 := by omega
    rw [parityBool_eq_false_of_emod2_eq_zero hxy,
        parityBool_eq_true_of_emod2_ne_zero hx,
        parityBool_eq_true_of_emod2_ne_zero hy]
    rfl

theorem parityNat_eq_toNat (x : Int) : parityNat x = (parityBool x).toNat := by
  by_cases h : x % 2 = 0
  · rw [parityBool_eq_false_of_emod2_eq_zero h]
    unfold parityNat; rw [h]; rfl
  · have h1 : x % 2 = 1 := by omega
    rw [parityBool_eq_true_of_emod2_ne_zero h]
    unfold parityNat; rw [h1]; rfl

/-- Exact lift identity from `Z / 2Z` to `Z` (and hence `Z / 4Z`). -/
theorem parityNat_add_lift (x y : Int) :
    parityNat x + parityNat y = parityNat (x + y) + bitCarryMod4 x y := by
  rw [parityNat_eq_toNat, parityNat_eq_toNat, parityNat_eq_toNat, parityBool_add]
  unfold bitCarryMod4
  cases parityBool x <;> cases parityBool y <;> rfl

/-- Normalized 2-cocycle identity mod 4 for `bitCarryMod4`. -/
theorem bitCarryMod4_cocycle_mod4 (x y z : Int) :
    (bitCarryMod4 x y + bitCarryMod4 (x + y) z) % 4 =
      (bitCarryMod4 y z + bitCarryMod4 x (y + z)) % 4 := by
  unfold bitCarryMod4
  rw [parityBool_add, parityBool_add]
  cases parityBool x <;> cases parityBool y <;> cases parityBool z <;> rfl

theorem bitCarryMod4_neg_self (x : Int) :
    bitCarryMod4 x (-x) = 2 * parityNat x := by
  rw [bitCarryMod4, parityBool_neg, parityNat_eq_toNat]
  cases parityBool x <;> rfl

end EvenClifford11a

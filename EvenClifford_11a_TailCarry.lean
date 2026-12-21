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

namespace EvenClifford11b

open EvenClifford11a

/-- Sum of parity bits `parityNat (f k)` over `k ∈ [lo, lo + len)`. -/
def tailParitySum (f : Nat → Int) : Nat → Nat → Nat
  | _, 0 => 0
  | lo, len + 1 => parityNat (f lo) + tailParitySum f (lo + 1) len

/-- Sum of binary carries `bitCarryMod4 (f k) (g k)` over `k ∈ [lo, lo + len)`. -/
def tailCarrySum (f g : Nat → Int) : Nat → Nat → Nat
  | _, 0 => 0
  | lo, len + 1 => bitCarryMod4 (f lo) (g lo) + tailCarrySum f g (lo + 1) len

/-- Exact lift identity summed over any finite tail window `[lo, lo + len)`. -/
theorem tailParitySum_add_lift (f g : Nat → Int) :
    ∀ lo len,
      tailParitySum f lo len + tailParitySum g lo len =
        tailParitySum (fun k => f k + g k) lo len + tailCarrySum f g lo len
  | _, 0 => rfl
  | lo, len + 1 => by
      simp only [tailParitySum, tailCarrySum]
      have hhead := parityNat_add_lift (f lo) (g lo)
      have htail := tailParitySum_add_lift f g (lo + 1) len
      omega

/-- Every tail carry lands in the order-2 subgroup `2Z / 4Z` (always even). -/
theorem tailCarrySum_even (f g : Nat → Int) :
    ∀ lo len, tailCarrySum f g lo len % 2 = 0
  | _, 0 => rfl
  | lo, len + 1 => by
      simp only [tailCarrySum]
      have hhead : bitCarryMod4 (f lo) (g lo) % 2 = 0 := by
        unfold bitCarryMod4
        cases parityBool (f lo) && parityBool (g lo) <;> rfl
      have htail := tailCarrySum_even f g (lo + 1) len
      omega

/-- Mod-2 additivity of `tailParitySum` across any finite tail window. -/
theorem tailParitySum_add_mod2 (f g : Nat → Int) (lo len : Nat) :
    tailParitySum (fun k => f k + g k) lo len % 2 =
      (tailParitySum f lo len + tailParitySum g lo len) % 2 := by
  have hlift := tailParitySum_add_lift f g lo len
  have heven := tailCarrySum_even f g lo len
  omega

/-- Symmetry of the tail carry sum. -/
theorem tailCarrySum_comm (f g : Nat → Int) :
    ∀ lo len, tailCarrySum f g lo len = tailCarrySum g f lo len
  | _, 0 => rfl
  | lo, len + 1 => by
      simp only [tailCarrySum]
      have hhead : bitCarryMod4 (f lo) (g lo) = bitCarryMod4 (g lo) (f lo) := by
        unfold bitCarryMod4
        cases parityBool (f lo) <;> cases parityBool (g lo) <;> rfl
      have htail := tailCarrySum_comm f g (lo + 1) len
      omega

/-- Self-negation carry identity across any tail window. -/
theorem tailCarrySum_neg_self (f : Nat → Int) :
    ∀ lo len, tailCarrySum f (fun k => -f k) lo len = 2 * tailParitySum f lo len
  | _, 0 => rfl
  | lo, len + 1 => by
      simp only [tailCarrySum, tailParitySum]
      have hhead := bitCarryMod4_neg_self (f lo)
      have htail := tailCarrySum_neg_self f (lo + 1) len
      omega

/-- Sum of normalized 2-cocycles satisfies the 2-cocycle identity mod 4. -/
theorem tailCarrySum_cocycle_mod4 (f g h : Nat → Int) :
    ∀ lo len,
      (tailCarrySum f g lo len + tailCarrySum (fun k => f k + g k) h lo len) % 4 =
        (tailCarrySum g h lo len + tailCarrySum f (fun k => g k + h k) lo len) % 4
  | _, 0 => rfl
  | lo, len + 1 => by
      simp only [tailCarrySum]
      have hhead := bitCarryMod4_cocycle_mod4 (f lo) (g lo) (h lo)
      have htail := tailCarrySum_cocycle_mod4 f g h (lo + 1) len
      omega

/-- Tail carry vanishes identically whenever `f` is even on `[lo, lo + len)`. -/
theorem tailCarrySum_eq_zero_of_even_left (f g : Nat → Int) :
    ∀ lo len,
      (∀ k, lo ≤ k → k < lo + len → f k % 2 = 0) →
      tailCarrySum f g lo len = 0
  | _, 0, _ => rfl
  | lo, len + 1, hf => by
      simp only [tailCarrySum]
      have h0 : f lo % 2 = 0 := hf lo (by omega) (by omega)
      have hfalse : parityBool (f lo) = false :=
        parityBool_eq_false_of_emod2_eq_zero h0
      have hhead : bitCarryMod4 (f lo) (g lo) = 0 := by
        unfold bitCarryMod4
        rw [hfalse]
        rfl
      have htail := tailCarrySum_eq_zero_of_even_left f g (lo + 1) len
        (fun k hk1 hk2 => hf k (by omega) (by omega))
      omega

end EvenClifford11b
namespace EvenClifford11c

open EvenClifford11a EvenClifford11b

/-- Upper bound `tailParitySum f lo len ≤ len` across any window. -/
theorem tailParitySum_le_len (f : Nat → Int) :
    ∀ lo len, tailParitySum f lo len ≤ len
  | _, 0 => Nat.le_refl 0
  | lo, len + 1 => by
      simp only [tailParitySum]
      have hhead := parityNat_le_one (f lo)
      have htail := tailParitySum_le_len f (lo + 1) len
      omega

/-- Upper bound `tailCarrySum f g lo len ≤ 2 * len` across any window. -/
theorem tailCarrySum_le_two_mul_len (f g : Nat → Int) :
    ∀ lo len, tailCarrySum f g lo len ≤ 2 * len
  | _, 0 => Nat.le_refl 0
  | lo, len + 1 => by
      simp only [tailCarrySum]
      have hhead : bitCarryMod4 (f lo) (g lo) ≤ 2 := by
        unfold bitCarryMod4
        cases parityBool (f lo) && parityBool (g lo) <;> decide
      have htail := tailCarrySum_le_two_mul_len f g (lo + 1) len
      omega

/-- Zero tail function has zero parity sum. -/
theorem tailParitySum_zero : ∀ lo len : Nat, tailParitySum (fun _ => 0) lo len = 0
  | _, 0 => rfl
  | lo, len + 1 => by
      simp only [tailParitySum]
      have h0 : parityNat 0 = 0 := rfl
      have htail := tailParitySum_zero (lo + 1) len
      omega

/-- Even function on `[lo, lo + len)` has zero parity sum. -/
theorem tailParitySum_eq_zero_of_even (h : Nat → Int) :
    ∀ lo len,
      (∀ k, lo ≤ k → k < lo + len → h k % 2 = 0) →
      tailParitySum h lo len = 0
  | _, 0, _ => rfl
  | lo, len + 1, hh => by
      simp only [tailParitySum]
      have h0 : h lo % 2 = 0 := hh lo (by omega) (by omega)
      have hp : parityNat (h lo) = 0 := by
        rw [parityNat_eq_toNat, parityBool_eq_false_of_emod2_eq_zero h0]
        rfl
      have ht := tailParitySum_eq_zero_of_even h (lo + 1) len
        (fun k hk1 hk2 => hh k (by omega) (by omega))
      omega

/-- Zero tail function produces zero carry on either side. -/
theorem tailCarrySum_zero_left (g : Nat → Int) (lo len : Nat) :
    tailCarrySum (fun _ => 0) g lo len = 0 :=
  tailCarrySum_eq_zero_of_even_left (fun _ => 0) g lo len (fun _ _ _ => rfl)

theorem tailCarrySum_zero_right (f : Nat → Int) (lo len : Nat) :
    tailCarrySum f (fun _ => 0) lo len = 0 := by
  rw [tailCarrySum_comm]
  exact tailCarrySum_zero_left f lo len

/-- Tail carry vanishes identically whenever `g` is even on `[lo, lo + len)`. -/
theorem tailCarrySum_eq_zero_of_even_right (f g : Nat → Int)
    (lo len : Nat)
    (hg : ∀ k, lo ≤ k → k < lo + len → g k % 2 = 0) :
    tailCarrySum f g lo len = 0 := by
  rw [tailCarrySum_comm]
  exact tailCarrySum_eq_zero_of_even_left g f lo len hg

/-- Congruence of `tailParitySum` under pointwise `parityBool` equality on `[lo, lo + len)`. -/
theorem tailParitySum_congr_parity (f₁ f₂ : Nat → Int) :
    ∀ lo len,
      (∀ k, lo ≤ k → k < lo + len → parityBool (f₁ k) = parityBool (f₂ k)) →
      tailParitySum f₁ lo len = tailParitySum f₂ lo len
  | _, 0, _ => rfl
  | lo, len + 1, hf => by
      simp only [tailParitySum]
      have hhead : parityNat (f₁ lo) = parityNat (f₂ lo) := by
        rw [parityNat_eq_toNat, parityNat_eq_toNat, hf lo (by omega) (by omega)]
      have htail := tailParitySum_congr_parity f₁ f₂ (lo + 1) len
        (fun k hk1 hk2 => hf k (by omega) (by omega))
      omega

/-- Congruence of `tailCarrySum` under pointwise `parityBool` equality on `[lo, lo + len)`. -/
theorem tailCarrySum_congr_parity (f₁ f₂ g₁ g₂ : Nat → Int) :
    ∀ lo len,
      (∀ k, lo ≤ k → k < lo + len → parityBool (f₁ k) = parityBool (f₂ k)) →
      (∀ k, lo ≤ k → k < lo + len → parityBool (g₁ k) = parityBool (g₂ k)) →
      tailCarrySum f₁ g₁ lo len = tailCarrySum f₂ g₂ lo len
  | _, 0, _, _ => rfl
  | lo, len + 1, hf, hg => by
      simp only [tailCarrySum]
      have hhead : bitCarryMod4 (f₁ lo) (g₁ lo) = bitCarryMod4 (f₂ lo) (g₂ lo) := by
        unfold bitCarryMod4
        rw [hf lo (by omega) (by omega), hg lo (by omega) (by omega)]
      have htail := tailCarrySum_congr_parity f₁ f₂ g₁ g₂ (lo + 1) len
        (fun k hk1 hk2 => hf k (by omega) (by omega))
        (fun k hk1 hk2 => hg k (by omega) (by omega))
      omega

/-- Window additivity of `tailParitySum` across `[lo, lo + len₁)` and `[lo + len₁, lo + len₁ + len₂)`. -/
theorem tailParitySum_append (f : Nat → Int) :
    ∀ lo len₁ len₂,
      tailParitySum f lo (len₁ + len₂) =
        tailParitySum f lo len₁ + tailParitySum f (lo + len₁) len₂
  | lo, 0, len₂ => by
      rw [Nat.zero_add, Nat.add_zero]
      simp only [tailParitySum]
      omega
  | lo, len₁ + 1, len₂ => by
      have hidx : lo + (len₁ + 1) = (lo + 1) + len₁ := by omega
      have hlen : len₁ + 1 + len₂ = (len₁ + len₂) + 1 := by omega
      rw [hlen]
      simp only [tailParitySum]
      rw [tailParitySum_append f (lo + 1) len₁ len₂, hidx]
      omega

/-- Window additivity of `tailCarrySum` across `[lo, lo + len₁)` and `[lo + len₁, lo + len₁ + len₂)`. -/
theorem tailCarrySum_append (f g : Nat → Int) :
    ∀ lo len₁ len₂,
      tailCarrySum f g lo (len₁ + len₂) =
        tailCarrySum f g lo len₁ + tailCarrySum f g (lo + len₁) len₂
  | lo, 0, len₂ => by
      rw [Nat.zero_add, Nat.add_zero]
      simp only [tailCarrySum]
      omega
  | lo, len₁ + 1, len₂ => by
      have hidx : lo + (len₁ + 1) = (lo + 1) + len₁ := by omega
      have hlen : len₁ + 1 + len₂ = (len₁ + len₂) + 1 := by omega
      rw [hlen]
      simp only [tailCarrySum]
      rw [tailCarrySum_append f g (lo + 1) len₁ len₂, hidx]
      omega

end EvenClifford11c

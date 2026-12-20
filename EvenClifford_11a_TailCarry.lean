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

theorem parityBool_neg (x : Int) : parityBool (-x) = parityBool x := by
  unfold parityBool
  by_cases h : x % 2 = 0
  · have hneg : (-x) % 2 = 0 := by omega
    simp [h, hneg]
  · have hneg : (-x) % 2 ≠ 0 := by omega
    simp [h, hneg]

theorem parityBool_add (x y : Int) :
    parityBool (x + y) = xor (parityBool x) (parityBool y) := by
  unfold parityBool
  by_cases hx : x % 2 = 0 <;> by_cases hy : y % 2 = 0
  · have hxy : (x + y) % 2 = 0 := by omega
    simp [hx, hy, hxy]
  · have hxy : (x + y) % 2 ≠ 0 := by omega
    simp [hx, hy, hxy]
  · have hxy : (x + y) % 2 ≠ 0 := by omega
    simp [hx, hy, hxy]
  · have hxy : (x + y) % 2 = 0 := by omega
    simp [hx, hy, hxy]

theorem parityNat_eq_toNat (x : Int) : parityNat x = (parityBool x).toNat := by
  unfold parityNat parityBool
  by_cases h : x % 2 = 0
  · rw [h]
    rfl
  · have h1 : x % 2 = 1 := by omega
    rw [h1]
    rfl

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

/-- Sum of raw integer entries `a k` over `0 ≤ k < r` (matches `tauM`). -/
def entrySum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | r + 1, a => entrySum r a + a r

/-- Sum of parity bits `parityNat (a k)` over `0 ≤ k < r`. -/
def paritySum : Nat → (Nat → Int) → Nat
  | 0, _ => 0
  | r + 1, a => paritySum r a + parityNat (a r)

/-- Sum of tail parity bits `parityNat (a k)` over `1 ≤ k ≤ n`. -/
def tailParitySum : Nat → (Nat → Int) → Nat
  | 0, _ => 0
  | n + 1, a => tailParitySum n a + parityNat (a (n + 1))

/-- Sum of Euclidean remainders `a k % 2` over `0 ≤ k < r` (matches `antiParitySum`). -/
def emod2Sum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | r + 1, a => emod2Sum r a + a r % 2

/-- Direct tail carry over `1 ≤ k ≤ n` (takes values in `2ℕ`). -/
def tailCarrySum : Nat → (Nat → Int) → (Nat → Int) → Nat
  | 0, _, _ => 0
  | n + 1, a, b => tailCarrySum n a b + bitCarryMod4 (a (n + 1)) (b (n + 1))

/-- True split projection onto the direct summand `Z / 4Z` of `Skew m / InGeneratedLattice m`. -/
def directZ4 (tau : Int) : Int :=
  tau % 4

/-- Bit-packing coordinate matching `phiZ4 (n + 1)` from module 08. -/
def z4Coord (n : Nat) (tau : Int) (a : Nat → Int) : Int :=
  (tau - Int.ofNat (paritySum (n + 1) a) + Int.ofNat (parityNat (a 0))) % 4

/-- Exact bridge between `parityNat` and Euclidean `Int.emod 2` used in `phiZ4`. -/
theorem parityNat_eq_emod2 (x : Int) : Int.ofNat (parityNat x) = x % 2 := by
  unfold parityNat
  omega

/-- Congruence of `parityNat` with respect to `parityBool`. -/
theorem parityNat_congr_parity {x y : Int} (h : parityBool x = parityBool y) :
    parityNat x = parityNat y := by
  rw [parityNat_eq_toNat x, parityNat_eq_toNat y, h]

/-- Global equality between `paritySum r a` and `emod2Sum r a`. -/
theorem paritySum_eq_emod2Sum (r : Nat) (a : Nat → Int) :
    Int.ofNat (paritySum r a) = emod2Sum r a := by
  induction r with
  | zero => rfl
  | succ k ih =>
    dsimp only [paritySum, emod2Sum]
    have hk := parityNat_eq_emod2 (a k)
    omega

/-- Automatic parity compatibility between `entrySum` (`tauM`) and `emod2Sum` (`antiParitySum`). -/
theorem entrySum_mod2_eq_emod2Sum (r : Nat) (a : Nat → Int) :
    entrySum r a % 2 = emod2Sum r a % 2 := by
  induction r with
  | zero => rfl
  | succ k ih =>
    dsimp only [entrySum, emod2Sum]
    omega

/-- Subtraction-free split of `paritySum (n + 1)` into head `k = 0` and tail `1 ≤ k ≤ n`. -/
theorem paritySum_succ_split (n : Nat) (a : Nat → Int) :
    paritySum (n + 1) a = parityNat (a 0) + tailParitySum n a := by
  induction n with
  | zero =>
    dsimp only [paritySum, tailParitySum]
    omega
  | succ k ih =>
    dsimp only [paritySum, tailParitySum]
    rw [ih]
    omega

/-- Neutral-element law for `tailParitySum` on the zero vector. -/
theorem tailParitySum_zero (n : Nat) :
    tailParitySum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [tailParitySum, parityNat]
    omega

/-- Quotient invariance of `tailParitySum` under `parityBool` on `1 ≤ k ≤ n`. -/
theorem tailParitySum_congr_parity (n : Nat) (a₁ a₂ : Nat → Int)
    (ha : ∀ k, 1 ≤ k → k ≤ n → parityBool (a₁ k) = parityBool (a₂ k)) :
    tailParitySum n a₁ = tailParitySum n a₂ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [tailParitySum]
    rw [ih (fun i h1 h2 => ha i h1 (by omega)),
        parityNat_congr_parity (ha (k + 1) (by omega) (by omega))]

/-- Exact recovery of the head parity bit `a 0 % 2` from `directZ4 tau` and the tail parities
    whenever `tau` matches the antidiagonal parity `tau % 2 = emod2Sum (n + 1) a % 2`. -/
theorem head_parity_from_directZ4_and_tail (n : Nat) (tau : Int) (a : Nat → Int)
    (hpar : tau % 2 = emod2Sum (n + 1) a % 2) :
    Int.ofNat (parityNat (a 0)) =
      (directZ4 tau + Int.ofNat (tailParitySum n a)) % 2 := by
  have heq := paritySum_eq_emod2Sum (n + 1) a
  have hsplit := paritySum_succ_split n a
  have hle := parityNat_le_one (a 0)
  unfold directZ4
  omega

/-- Direct specialization of `head_parity_from_directZ4_and_tail` for `tau = entrySum (n + 1) a`. -/
theorem head_parity_from_entrySum (n : Nat) (a : Nat → Int) :
    Int.ofNat (parityNat (a 0)) =
      (directZ4 (entrySum (n + 1) a) + Int.ofNat (tailParitySum n a)) % 2 :=
  head_parity_from_directZ4_and_tail n (entrySum (n + 1) a) a
    (entrySum_mod2_eq_emod2Sum (n + 1) a)

/-- Exact lift identity split directly into head `k = 0` and tail `1 ≤ k ≤ n`. -/
theorem paritySum_succ_add_lift (n : Nat) (a b : Nat → Int) :
    paritySum (n + 1) a + paritySum (n + 1) b =
      paritySum (n + 1) (fun k => a k + b k) +
        (bitCarryMod4 (a 0) (b 0) + tailCarrySum n a b) := by
  induction n with
  | zero =>
    dsimp only [paritySum, tailCarrySum]
    have h0 := parityNat_add_lift (a 0) (b 0)
    omega
  | succ k ih =>
    dsimp only [paritySum, tailCarrySum] at ih ⊢
    have hk := parityNat_add_lift (a (k + 1)) (b (k + 1))
    omega

/-- Every tail carry lies in `2ℕ` (order-2 subgroup `{0, 2}` modulo `4`). -/
theorem tailCarrySum_mod2_eq_zero (n : Nat) (a b : Nat → Int) :
    tailCarrySum n a b % 2 = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [tailCarrySum, bitCarryMod4]
    by_cases h : (parityBool (a (k + 1)) && parityBool (b (k + 1))) = true
    · rw [if_pos h]
      omega
    · rw [if_neg h]
      omega

/-- Exact lift identity restricted to the tail coordinates `1 ≤ k ≤ n`. -/
theorem tailParitySum_add_lift (n : Nat) (a b : Nat → Int) :
    tailParitySum n a + tailParitySum n b =
      tailParitySum n (fun k => a k + b k) + tailCarrySum n a b := by
  have hlift := paritySum_succ_add_lift n a b
  have hsA := paritySum_succ_split n a
  have hsB := paritySum_succ_split n b
  have hsAB := paritySum_succ_split n (fun k => a k + b k)
  have h0 := parityNat_add_lift (a 0) (b 0)
  omega

/-- Mod-2 additivity of `tailParitySum` (independent of index `0` and without case splits). -/
theorem tailParitySum_add_mod2 (n : Nat) (a b : Nat → Int) :
    tailParitySum n (fun k => a k + b k) % 2 =
      (tailParitySum n a + tailParitySum n b) % 2 := by
  have htail := tailParitySum_add_lift n a b
  have hmod := tailCarrySum_mod2_eq_zero n a b
  omega

/-- Normalized 2-cocycle identity mod 4 for the full tail carry `tailCarrySum`. -/
theorem tailCarrySum_cocycle_mod4 (n : Nat) (a b c : Nat → Int) :
    (tailCarrySum n a b + tailCarrySum n (fun k => a k + b k) c) % 4 =
      (tailCarrySum n b c + tailCarrySum n a (fun k => b k + c)) % 4 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [tailCarrySum]
    have hk := bitCarryMod4_cocycle_mod4 (a (k + 1)) (b (k + 1)) (c (k + 1))
    omega

/-- Mod-2 additivity of the recovered head parity formula under group addition. -/
theorem head_parity_add_mod2 (n : Nat) (tauA tauB : Int) (a b : Nat → Int) :
    (directZ4 (tauA + tauB) + Int.ofNat (tailParitySum n (fun k => a k + b k))) % 2 =
      ((directZ4 tauA + Int.ofNat (tailParitySum n a)) +
       (directZ4 tauB + Int.ofNat (tailParitySum n b))) % 2 := by
  have hlift :
      Int.ofNat (tailParitySum n a) + Int.ofNat (tailParitySum n b) =
        Int.ofNat (tailParitySum n (fun k => a k + b k)) + Int.ofNat (tailCarrySum n a b) :=
    congrArg Int.ofNat (tailParitySum_add_lift n a b)
  have hhalfNat :
      tailCarrySum n a b = (tailCarrySum n a b / 2) + (tailCarrySum n a b / 2) := by
    have hmod := tailCarrySum_mod2_eq_zero n a b
    omega
  have hhalf :
      Int.ofNat (tailCarrySum n a b) =
        Int.ofNat (tailCarrySum n a b / 2) + Int.ofNat (tailCarrySum n a b / 2) :=
    congrArg Int.ofNat hhalfNat
  unfold directZ4
  generalize Int.ofNat (tailParitySum n a) = tA at hlift ⊢
  generalize Int.ofNat (tailParitySum n b) = tB at hlift ⊢
  generalize Int.ofNat (tailParitySum n (fun k => a k + b k)) = tAB at hlift ⊢
  generalize Int.ofNat (tailCarrySum n a b) = cAB at hlift hhalf
  generalize Int.ofNat (tailCarrySum n a b / 2) = hAB at hhalf
  omega

/-- Neutral-element law for `directZ4`. -/
theorem directZ4_zero : directZ4 0 = 0 := rfl

/-- Bounds `0 ≤ directZ4 tau < 4` for direct conversion into `Fin 4`. -/
theorem directZ4_bounds (tau : Int) : 0 ≤ directZ4 tau ∧ directZ4 tau < 4 := by
  unfold directZ4
  exact ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩

/-- Quotient invariance of `directZ4` under coset shifts preserving `tau % 4`. -/
theorem directZ4_congr {tau₁ tau₂ : Int} (h : tau₁ % 4 = tau₂ % 4) :
    directZ4 tau₁ = directZ4 tau₂ :=
  h

/-- Unconditional additivity of `directZ4` onto the direct summand `Z / 4Z`. -/
theorem directZ4_add (tauA tauB : Int) :
    directZ4 (tauA + tauB) = (directZ4 tauA + directZ4 tauB) % 4 := by
  unfold directZ4
  omega

/-- Exact negation law for `directZ4` in `Z / 4Z`. -/
theorem directZ4_neg (tau : Int) :
    directZ4 (-tau) = (4 - directZ4 tau) % 4 := by
  unfold directZ4
  omega

/-- Forward dictionary from the direct summand `directZ4` to module-08 `z4Coord`. -/
theorem z4Coord_eq_from_directZ4 (n : Nat) (tau : Int) (a : Nat → Int) :
    z4Coord n tau a =
      (directZ4 tau - Int.ofNat (tailParitySum n a)) % 4 := by
  unfold z4Coord directZ4
  have hsplit :
      Int.ofNat (paritySum (n + 1) a) =
        Int.ofNat (parityNat (a 0)) + Int.ofNat (tailParitySum n a) :=
    congrArg Int.ofNat (paritySum_succ_split n a)
  rw [hsplit]
  generalize Int.ofNat (parityNat (a 0)) = p0
  generalize Int.ofNat (tailParitySum n a) = tA
  omega

/-- Inverse dictionary recovering `directZ4` from module-08 `z4Coord` and `tailParitySum`. -/
theorem directZ4_eq_from_z4Coord (n : Nat) (tau : Int) (a : Nat → Int) :
    directZ4 tau =
      (z4Coord n tau a + Int.ofNat (tailParitySum n a)) % 4 := by
  rw [z4Coord_eq_from_directZ4]
  unfold directZ4
  generalize Int.ofNat (tailParitySum n a) = tA
  omega

/-- Neutral-element law for `z4Coord` on `(0, 0)`. -/
theorem z4Coord_zero (n : Nat) :
    z4Coord n 0 (fun _ => 0) = 0 := by
  rw [z4Coord_eq_from_directZ4, tailParitySum_zero, directZ4_zero]
  omega

/-- Quotient invariance of `z4Coord` under `tau % 4` and tail parity `1 ≤ k ≤ n`. -/
theorem z4Coord_congr (n : Nat) {tau₁ tau₂ : Int} {a₁ a₂ : Nat → Int}
    (htau : tau₁ % 4 = tau₂ % 4)
    (ha : ∀ k, 1 ≤ k → k ≤ n → parityBool (a₁ k) = parityBool (a₂ k)) :
    z4Coord n tau₁ a₁ = z4Coord n tau₂ a₂ := by
  rw [z4Coord_eq_from_directZ4, z4Coord_eq_from_directZ4,
      directZ4_congr htau, tailParitySum_congr_parity n a₁ a₂ ha]

theorem z4_add_general (n : Nat) (tauA tauB : Int) (a b : Nat → Int) :
    z4Coord n (tauA + tauB) (fun k => a k + b k) =
      (z4Coord n tauA a + z4Coord n tauB b + Int.ofNat (tailCarrySum n a b)) % 4 := by
  have htailInt :
      Int.ofNat (tailParitySum n a) + Int.ofNat (tailParitySum n b) =
        Int.ofNat (tailParitySum n (fun k => a k + b k)) + Int.ofNat (tailCarrySum n a b) :=
    congrArg Int.ofNat (tailParitySum_add_lift n a b)
  rw [z4Coord_eq_from_directZ4, z4Coord_eq_from_directZ4, z4Coord_eq_from_directZ4]
  unfold directZ4
  generalize Int.ofNat (tailParitySum n a) = tA at htailInt ⊢
  generalize Int.ofNat (tailParitySum n b) = tB at htailInt ⊢
  generalize Int.ofNat (tailParitySum n (fun k => a k + b k)) = tAB at htailInt ⊢
  generalize Int.ofNat (tailCarrySum n a b) = cAB at htailInt ⊢
  omega

end EvenClifford11b

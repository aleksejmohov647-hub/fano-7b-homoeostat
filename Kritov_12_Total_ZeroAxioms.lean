/-
  Kritov_12_Total_ZeroAxioms.lean
  Pure Lean 4 (zero Mathlib, zero sorry, zero custom axioms):
  1. 14D compressed Cl(4,0) generators A0..A3, B0..B3 and Invariant9.
  2. Algebraic closure of Invariant9 under integer linear combinations AND Lie bracket [X, Y].
  3. Final exclusion theorem: 2 * F(0,13) is NOT in the integral Lie lattice L_4.
-/

namespace Cl40TotalVerification

abbrev Idx := Fin 14
abbrev Mat14 := Idx → Idx → Int

def i0 : Idx := ⟨0, by decide⟩
def i1 : Idx := ⟨1, by decide⟩
def i2 : Idx := ⟨2, by decide⟩
def i3 : Idx := ⟨3, by decide⟩
def i4 : Idx := ⟨4, by decide⟩
def i5 : Idx := ⟨5, by decide⟩
def i6 : Idx := ⟨6, by decide⟩
def i7 : Idx := ⟨7, by decide⟩
def i8 : Idx := ⟨8, by decide⟩
def i9 : Idx := ⟨9, by decide⟩
def i10 : Idx := ⟨10, by decide⟩
def i11 : Idx := ⟨11, by decide⟩
def i12 : Idx := ⟨12, by decide⟩
def i13 : Idx := ⟨13, by decide⟩

def sum14 (f : Idx → Int) : Int :=
  f i0 + f i1 + f i2 + f i3 + f i4 + f i5 + f i6 +
  f i7 + f i8 + f i9 + f i10 + f i11 + f i12 + f i13

def matAdd (X Y : Mat14) : Mat14 := fun i j => X i j + Y i j
def matSub (X Y : Mat14) : Mat14 := fun i j => X i j - Y i j
def matSmul (c : Int) (X : Mat14) : Mat14 := fun i j => c * X i j
def matMul (X Y : Mat14) : Mat14 := fun i j => sum14 (fun k => X i k * Y k j)
def lieBracket (X Y : Mat14) : Mat14 := matSub (matMul X Y) (matMul Y X)

def compIdx (u : Idx) : Idx := ⟨13 - u.val, by omega⟩

theorem compIdx_involutive (u : Idx) : compIdx (compIdx u) = u := by
  ext
  simp only [compIdx]
  omega

def tau (X : Mat14) : Int :=
  X i0 i13 + X i1 i12 + X i2 i11 + X i3 i10 + X i4 i9 + X i5 i8 + X i6 i7

def Invariant9 (X : Mat14) : Prop :=
  (∀ i j, X i j = - X j i) ∧
  (∀ u v, (X u v - X (compIdx u) (compIdx v)) % 2 = 0) ∧
  (∀ u, X u (compIdx u) % 2 = 0) ∧
  (tau X % 4 = 0)

def all14 (p : Idx → Bool) : Bool :=
  p i0 && p i1 && p i2 && p i3 && p i4 && p i5 && p i6 &&
  p i7 && p i8 && p i9 && p i10 && p i11 && p i12 && p i13

theorem forall_fin14 {p : Idx → Bool} (h : all14 p = true) : ∀ i : Idx, p i = true := by
  simp only [all14, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
  intro ⟨k, _⟩
  match k with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7
  | 8 => exact h8 | 9 => exact h9 | 10 => exact h10 | 11 => exact h11
  | 12 => exact h12 | 13 => exact h13

def checkInv9 (X : Mat14) : Bool :=
  all14 (fun i => all14 (fun j => X i j == - X j i)) &&
  all14 (fun u => all14 (fun v => (X u v - X (compIdx u) (compIdx v)) % 2 == 0)) &&
  all14 (fun u => X u (compIdx u) % 2 == 0) &&
  (tau X % 4 == 0)

theorem inv9_of_check {X : Mat14} (h : checkInv9 X = true) : Invariant9 X := by
  simp only [checkInv9, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  refine ⟨fun i j => by simpa [beq_iff_eq] using forall_fin14 (forall_fin14 h1 i) j,
          fun u v => by simpa [beq_iff_eq] using forall_fin14 (forall_fin14 h2 u) v,
          fun u => by simpa [beq_iff_eq] using forall_fin14 h3 u, h4⟩

def popcount4 (m : Nat) : Nat :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) + ((m >>> 3) &&& 1)

def clSign (a b : Nat) : Int :=
  let swaps := ((b &&& 1) * popcount4 (a >>> 1)) +
    (((b >>> 1) &&& 1) * popcount4 (a >>> 2)) + (((b >>> 2) &&& 1) * popcount4 (a >>> 3))
  if swaps % 2 == 0 then 1 else -1

def phaseFactor (mc : Nat) : Int := if popcount4 mc % 2 == 1 then 1 else -1

def genA (j : Fin 4) : Mat14 := fun r c =>
  let bc := c.val + 1
  let br := r.val + 1
  let bj := 1 <<< j.val
  if (bj ^^^ bc) == br then phaseFactor bc * clSign bj bc else 0

def genB (j : Fin 4) : Mat14 := fun r c =>
  let bc := c.val + 1
  let br := r.val + 1
  let bj := 1 <<< j.val
  if (bc ^^^ bj) == br then phaseFactor bc * clSign bc bj else 0

def A0 := genA ⟨0, by decide⟩
def A1 := genA ⟨1, by decide⟩
def A2 := genA ⟨2, by decide⟩
def A3 := genA ⟨3, by decide⟩
def B0 := genB ⟨0, by decide⟩
def B1 := genB ⟨1, by decide⟩
def B2 := genB ⟨2, by decide⟩
def B3 := genB ⟨3, by decide⟩

theorem inv9_gens : Invariant9 A0 ∧ Invariant9 A1 ∧ Invariant9 A2 ∧ Invariant9 A3 ∧
    Invariant9 B0 ∧ Invariant9 B1 ∧ Invariant9 B2 ∧ Invariant9 B3 :=
  ⟨inv9_of_check (by decide +kernel), inv9_of_check (by decide +kernel),
   inv9_of_check (by decide +kernel), inv9_of_check (by decide +kernel),
   inv9_of_check (by decide +kernel), inv9_of_check (by decide +kernel),
   inv9_of_check (by decide +kernel), inv9_of_check (by decide +kernel)⟩

theorem inv9_add {X Y : Mat14} (hX : Invariant9 X) (hY : Invariant9 Y) :
    Invariant9 (matAdd X Y) := by
  rcases hX with ⟨hX1, hX2, hX3, hX4⟩
  rcases hY with ⟨hY1, hY2, hY3, hY4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j; have := hX1 i j; have := hY1 i j; simp only [matAdd]; omega
  · intro u v; have := hX2 u v; have := hY2 u v; simp only [matAdd]; omega
  · intro u; have := hX3 u; have := hY3 u; simp only [matAdd]; omega
  · simp only [tau, matAdd]; omega

theorem inv9_smul (c : Int) {X : Mat14} (hX : Invariant9 X) :
    Invariant9 (matSmul c X) := by
  rcases hX with ⟨hX1, hX2, hX3, hX4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j; have := hX1 i j; simp only [matSmul, this, Int.mul_neg]
  · intro u v
    have h2 := hX2 u v
    have eq : X u v - X (compIdx u) (compIdx v) = 2 * ((X u v - X (compIdx u) (compIdx v)) / 2) := by omega
    simp only [matSmul, ← Int.mul_sub, eq, ← Int.mul_assoc]
    omega
  · intro u
    have h3 := hX3 u
    have eq : X u (compIdx u) = 2 * (X u (compIdx u) / 2) := by omega
    simp only [matSmul, eq, ← Int.mul_assoc]
    omega
  · have eq : tau X = 4 * (tau X / 4) := by omega
    simp only [tau, matSmul] at eq ⊢
    omega

inductive InL4 : Mat14 → Prop where
  | genA (j : Fin 4) : InL4 (genA j)
  | genB (j : Fin 4) : InL4 (genB j)
  | add {X Y : Mat14} : InL4 X → InL4 Y → InL4 (matAdd X Y)
  | smul (c : Int) {X : Mat14} : InL4 X → InL4 (matSmul c X)
  | bracket {X Y : Mat14} : InL4 X → InL4 Y → InL4 (lieBracket X Y)

private theorem sum14_comp (f : Idx → Int) :
    sum14 f =
      (f i0 + f i13) + (f i1 + f i12) + (f i2 + f i11) +
      (f i3 + f i10) + (f i4 + f i9) + (f i5 + f i8) + (f i6 + f i7) := by
  simp only [sum14]
  omega

private theorem mod2_mul_add {a a' b b' : Int}
    (ha : (a - a') % 2 = 0) (hb : (b - b') % 2 = 0) :
    (a * b - a' * b') % 2 = 0 := by
  have h1 : a = a' + 2 * ((a - a') / 2) := by omega
  have h2 : b = b' + 2 * ((b - b') / 2) := by omega
  rw [h1, h2]
  simp only [Int.add_mul, Int.mul_add]
  omega

private theorem pair_mod4 {x1 x2 x1' x2' y1 y2 y1' y2' : Int}
    (hx1 : (x1 - x1') % 2 = 0) (hx2 : (x2 - x2') % 2 = 0)
    (hy1 : (y1 - y1') % 2 = 0) (hy2 : (y2 - y2') % 2 = 0)
    (h11 : x1' = -y1) (h12 : x2' = -y2)
    (h21 : y1' = -x1) (h22 : y2' = -x2) :
    ((x1 * y2 - y1 * x2) + (x1' * y2' - y1' * x2')) % 4 = 0 := by
  have ha1 : x1 = x1' + 2 * ((x1 - x1') / 2) := by omega
  have ha2 : x2 = x2' + 2 * ((x2 - x2') / 2) := by omega
  rw [ha1, ha2, h11, h12, h21, h22]
  simp only [Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]
  omega

private theorem diag_pair_mod4 {x1 x2 y1 y2 : Int}
    (hx1 : x1 % 2 = 0) (hx2 : x2 % 2 = 0)
    (hy1 : y1 % 2 = 0) (hy2 : y2 % 2 = 0) :
    (x1 * y2 - y1 * x2) % 4 = 0 := by
  have eqx1 : x1 = 2 * (x1 / 2) := by omega
  have eqx2 : x2 = 2 * (x2 / 2) := by omega
  have eqy1 : y1 = 2 * (y1 / 2) := by omega
  have eqy2 : y2 = 2 * (y2 / 2) := by omega
  rw [eqx1, eqx2, eqy1, eqy2]
  simp only [Int.mul_assoc]
  omega

private theorem tau_pair_mod4 {X Y : Mat14}
    (hX1 : ∀ i j, X i j = - X j i)
    (hX2 : ∀ u v, (X u v - X (compIdx u) (compIdx v)) % 2 = 0)
    (hX3 : ∀ u, X u (compIdx u) % 2 = 0)
    (hY1 : ∀ i j, Y i j = - Y j i)
    (hY2 : ∀ u v, (Y u v - Y (compIdx u) (compIdx v)) % 2 = 0)
    (hY3 : ∀ u, Y u (compIdx u) % 2 = 0)
    (u : Idx) :
    (lieBracket X Y u (compIdx u)) % 4 = 0 := by
  simp only [lieBracket, matSub, matMul]
  rw [sum14_comp, sum14_comp]
  have step (k : Idx) :
      ((X u k * Y k (compIdx u) - Y u k * X k (compIdx u)) +
       (X u (compIdx k) * Y (compIdx k) (compIdx u) - Y u (compIdx k) * X (compIdx k) (compIdx u))) % 4 = 0 := by
    by_cases hk : k = compIdx k
    · rw [← hk]
      have hsub : (X u k * Y k (compIdx u) - Y u k * X k (compIdx u)) % 4 = 0 := by
        apply diag_pair_mod4
        · have h2 := hX2 u k; rw [← hk] at h2; have h3 := hX3 u; omega
        · have h2 := hX2 k (compIdx u); rw [← hk, compIdx_involutive] at h2; have h3 := hX3 u; omega
        · have h2 := hY2 u k; rw [← hk] at h2; have h3 := hY3 u; omega
        · have h2 := hY2 k (compIdx u); rw [← hk, compIdx_involutive] at h2; have h3 := hY3 u; omega
      omega
    · apply pair_mod4
      · exact hX2 u k
      · exact hY2 k (compIdx u)
      · exact hY2 u k
      · exact hX2 k (compIdx u)
      · rw [hX1 (compIdx u) (compIdx k)]; congr 1
      · rw [hY1 (compIdx k) u, compIdx_involutive]
      · rw [hY1 (compIdx u) (compIdx k)]; congr 1
      · rw [hX1 (compIdx k) u, compIdx_involutive]
  have s0 := step i0
  have s1 := step i1
  have s2 := step i2
  have s3 := step i3
  have s4 := step i4
  have s5 := step i5
  have s6 := step i6
  have c0 : compIdx i0 = i13 := by decide
  have c1 : compIdx i1 = i12 := by decide
  have c2 : compIdx i2 = i11 := by decide
  have c3 : compIdx i3 = i10 := by decide
  have c4 : compIdx i4 = i9 := by decide
  have c5 : compIdx i5 = i8 := by decide
  have c6 : compIdx i6 = i7 := by decide
  rw [c0] at s0; rw [c1] at s1; rw [c2] at s2; rw [c3] at s3
  rw [c4] at s4; rw [c5] at s5; rw [c6] at s6
  omega

theorem inv9_bracket {X Y : Mat14} (hX : Invariant9 X) (hY : Invariant9 Y) :
    Invariant9 (lieBracket X Y) := by
  rcases hX with ⟨hX1, hX2, hX3, _⟩
  rcases hY with ⟨hY1, hY2, hY3, _⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [lieBracket, matSub, matMul, sum14]
    have term (k : Idx) :
        (X i k * Y k j - Y i k * X k j) = - (X j k * Y k i - Y j k * X k i) := by
      rw [hX1 i k, hY1 k j, hY1 i k, hX1 k j]
      simp only [Int.neg_mul, Int.mul_neg]
      omega
    have t0 := term i0; have t1 := term i1; have t2 := term i2; have t3 := term i3
    have t4 := term i4; have t5 := term i5; have t6 := term i6; have t7 := term i7
    have t8 := term i8; have t9 := term i9; have t10 := term i10; have t11 := term i11
    have t12 := term i12; have t13 := term i13
    omega
  · intro u v
    simp only [lieBracket, matSub, matMul, sum14]
    have m_xy (k : Idx) :
        (X u k * Y k v - X (compIdx u) (compIdx k) * Y (compIdx k) (compIdx v)) % 2 = 0 :=
      mod2_mul_add (hX2 u k) (hY2 k v)
    have m_yx (k : Idx) :
        (Y u k * X k v - Y (compIdx u) (compIdx k) * X (compIdx k) (compIdx v)) % 2 = 0 :=
      mod2_mul_add (hY2 u k) (hX2 k v)
    have c0 : compIdx i0 = i13 := by decide
    have c1 : compIdx i1 = i12 := by decide
    have c2 : compIdx i2 = i11 := by decide
    have c3 : compIdx i3 = i10 := by decide
    have c4 : compIdx i4 = i9 := by decide
    have c5 : compIdx i5 = i8 := by decide
    have c6 : compIdx i6 = i7 := by decide
    have c7 : compIdx i7 = i6 := by decide
    have c8 : compIdx i8 = i5 := by decide
    have c9 : compIdx i9 = i4 := by decide
    have c10 : compIdx i10 = i3 := by decide
    have c11 : compIdx i11 = i2 := by decide
    have c12 : compIdx i12 = i1 := by decide
    have c13 : compIdx i13 = i0 := by decide
    have xy0 := m_xy i0; rw [c0] at xy0
    have xy1 := m_xy i1; rw [c1] at xy1
    have xy2 := m_xy i2; rw [c2] at xy2
    have xy3 := m_xy i3; rw [c3] at xy3
    have xy4 := m_xy i4; rw [c4] at xy4
    have xy5 := m_xy i5; rw [c5] at xy5
    have xy6 := m_xy i6; rw [c6] at xy6
    have xy7 := m_xy i7; rw [c7] at xy7
    have xy8 := m_xy i8; rw [c8] at xy8
    have xy9 := m_xy i9; rw [c9] at xy9
    have xy10 := m_xy i10; rw [c10] at xy10
    have xy11 := m_xy i11; rw [c11] at xy11
    have xy12 := m_xy i12; rw [c12] at xy12
    have xy13 := m_xy i13; rw [c13] at xy13
    have yx0 := m_yx i0; rw [c0] at yx0
    have yx1 := m_yx i1; rw [c1] at yx1
    have yx2 := m_yx i2; rw [c2] at yx2
    have yx3 := m_yx i3; rw [c3] at yx3
    have yx4 := m_yx i4; rw [c4] at yx4
    have yx5 := m_yx i5; rw [c5] at yx5
    have yx6 := m_yx i6; rw [c6] at yx6
    have yx7 := m_yx i7; rw [c7] at yx7
    have yx8 := m_yx i8; rw [c8] at yx8
    have yx9 := m_yx i9; rw [c9] at yx9
    have yx10 := m_yx i10; rw [c10] at yx10
    have yx11 := m_yx i11; rw [c11] at yx11
    have yx12 := m_yx i12; rw [c12] at yx12
    have yx13 := m_yx i13; rw [c13] at yx13
    omega
  · intro u
    have h4 := tau_pair_mod4 hX1 hX2 hX3 hY1 hY2 hY3 u
    omega
  · simp only [tau]
    have t0 := tau_pair_mod4 hX1 hX2 hX3 hY1 hY2 hY3 i0
    have t1 := tau_pair_mod4 hX1 hX2 hX3 hY1 hY2 hY3 i1
    have t2 := tau_pair_mod4 hX1 hX2 hX3 hY1 hY2 hY3 i2
    have t3 := tau_pair_mod4 hX1 hX2 hX3 hY1 hY2 hY3 i3
    have t4 := tau_pair_mod4 hX1 hX2 hX3 hY1 hY2 hY3 i4
    have t5 := tau_pair_mod4 hX1 hX2 hX3 hY1 hY2 hY3 i5
    have t6 := tau_pair_mod4 hX1 hX2 hX3 hY1 hY2 hY3 i6
    have c0 : compIdx i0 = i13 := by decide
    have c1 : compIdx i1 = i12 := by decide
    have c2 : compIdx i2 = i11 := by decide
    have c3 : compIdx i3 = i10 := by decide
    have c4 : compIdx i4 = i9 := by decide
    have c5 : compIdx i5 = i8 := by decide
    have c6 : compIdx i6 = i7 := by decide
    rw [c0] at t0; rw [c1] at t1; rw [c2] at t2; rw [c3] at t3
    rw [c4] at t4; rw [c5] at t5; rw [c6] at t6
    omega

theorem inv9_of_inL4 {X : Mat14} (h : InL4 X) : Invariant9 X := by
  induction h with
  | genA j =>
    match j with
    | ⟨0, _⟩ => exact inv9_gens.1
    | ⟨1, _⟩ => exact inv9_gens.2.1
    | ⟨2, _⟩ => exact inv9_gens.2.2.1
    | ⟨3, _⟩ => exact inv9_gens.2.2.2.1
  | genB j =>
    match j with
    | ⟨0, _⟩ => exact inv9_gens.2.2.2.2.1
    | ⟨1, _⟩ => exact inv9_gens.2.2.2.2.2.1
    | ⟨2, _⟩ => exact inv9_gens.2.2.2.2.2.2.1
    | ⟨3, _⟩ => exact inv9_gens.2.2.2.2.2.2.2
  | add _ _ ihX ihY => exact inv9_add ihX ihY
  | smul c _ ihX => exact inv9_smul c ihX
  | bracket _ _ ihX ihY => exact inv9_bracket ihX ihY

def two_F013 : Mat14 := fun r c =>
  if r == i0 && c == i13 then 2
  else if r == i13 && c == i0 then -2
  else 0

theorem tau_two_F013 : tau two_F013 = 2 := by
  decide +kernel

theorem two_F013_not_in_L4 : ¬ InL4 two_F013 := by
  intro hIn
  have hInv := inv9_of_inL4 hIn
  rcases hInv with ⟨_, _, _, hTau⟩
  rw [tau_two_F013] at hTau
  omega

#print axioms two_F013_not_in_L4

end Cl40TotalVerification

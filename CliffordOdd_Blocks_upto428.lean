namespace CliffordOdd

def pairCount (n : Nat) : Nat := 2 ^ (n - 1) - 1

def retainedCount (n : Nat) : Nat := 2 ^ n - 2

def compMask (n mask : Nat) : Nat := (2 ^ n - 1) - mask

/-- Sign `ε = -(-1)^(n(n - 1)/2)` from eq. (7) of Section 4. -/
def volumeEps (n : Nat) : Int :=
  if (n * (n - 1) / 2) % 2 = 0 then -1 else 1

theorem volumeEps_mod4_three (n : Nat) (h : n % 4 = 3) : volumeEps n = 1 := by
  unfold volumeEps
  have hodd : (n * (n - 1) / 2) % 2 = 1 := by
    have hmul : n * (n - 1) = 2 * ((4 * (n / 4) + 3) * (2 * (n / 4) + 1)) := by
      have hn : n = 4 * (n / 4) + 3 := by omega
      have hsub : n - 1 = 2 * (2 * (n / 4) + 1) := by omega
      rw [hsub]
      calc
        n * (2 * (2 * (n / 4) + 1))
            = (4 * (n / 4) + 3) * (2 * (2 * (n / 4) + 1)) := by rw [← hn]
        _ = 2 * ((4 * (n / 4) + 3) * (2 * (n / 4) + 1)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (4 * (n / 4) + 3) 2, Nat.mul_assoc]
    have hdiv : n * (n - 1) / 2 = (4 * (n / 4) + 3) * (2 * (n / 4) + 1) := by
      rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
    rw [hdiv, Nat.mul_mod]
    have ha : (4 * (n / 4) + 3) % 2 = 1 := by omega
    have hb : (2 * (n / 4) + 1) % 2 = 1 := by omega
    rw [ha, hb]
  simp [hodd]

theorem volumeEps_mod4_one (n : Nat) (h : n % 4 = 1) : volumeEps n = -1 := by
  unfold volumeEps
  have heven : (n * (n - 1) / 2) % 2 = 0 := by
    have hsub : n - 1 = 2 * (2 * (n / 4)) := by omega
    have hdiv : n * (n - 1) / 2 = n * (2 * (n / 4)) := by
      rw [hsub, ← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc,
          Nat.mul_div_cancel_left _ (by omega)]
    rw [hdiv, Nat.mul_mod]
    have hb : (2 * (n / 4)) % 2 = 0 := by omega
    simp [hb]
  simp [heven]

def sumFin : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumFin k f + f k

def matMulN {d : Nat} (A B : Fin d → Fin d → Int) : Fin d → Fin d → Int :=
  fun r c => sumFin d (fun k => if hk : k < d then A r ⟨k, hk⟩ * B ⟨k, hk⟩ c else 0)

def matCommN {d : Nat} (A B : Fin d → Fin d → Int) : Fin d → Fin d → Int :=
  fun r c => matMulN A B r c - matMulN B A r c

abbrev Mat (m : Nat) := Fin m → Fin m → Int

def matZero (m : Nat) : Mat m := fun _ _ => 0

def matId (m : Nat) : Mat m :=
  fun r c => if r = c then 1 else 0

def matAdd {m : Nat} (A B : Mat m) : Mat m :=
  fun r c => A r c + B r c

def matSub {m : Nat} (A B : Mat m) : Mat m :=
  fun r c => A r c - B r c

def matNeg {m : Nat} (A : Mat m) : Mat m :=
  fun r c => -A r c

def matScale {m : Nat} (k : Int) (A : Mat m) : Mat m :=
  fun r c => k * A r c

def matTranspose {m : Nat} (A : Mat m) : Mat m :=
  fun r c => A c r

def matMul {m : Nat} (A B : Mat m) : Mat m :=
  fun r c => sumFin m (fun k => if hk : k < m then A r ⟨k, hk⟩ * B ⟨k, hk⟩ c else 0)

def matComm {m : Nat} (A B : Mat m) : Mat m :=
  matSub (matMul A B) (matMul B A)

def matTrace {m : Nat} (A : Mat m) : Int :=
  sumFin m (fun k => if hk : k < m then A ⟨k, hk⟩ ⟨k, hk⟩ else 0)

def IsSkew {m : Nat} (H : Mat m) : Prop :=
  ∀ r c : Fin m, H c r = -H r c

def IsEpsSym {m : Nat} (ε : Int) (D : Mat m) : Prop :=
  ∀ r c : Fin m, D c r = -(ε * D r c)

/-- Sign `ε = volumeEps n` for odd `n ≥ 3`: `1` for `n ≡ 3 (mod 4)`, `-1` for `n ≡ 1 (mod 4)`. -/
theorem volumeEps_is_unit {n : Nat} (hodd : n % 2 = 1) :
    volumeEps n = 1 ∨ volumeEps n = -1 := by
  have hcases : n % 4 = 3 ∨ n % 4 = 1 := by omega
  rcases hcases with h3 | h1
  · exact Or.inl (volumeEps_mod4_three n h3)
  · exact Or.inr (volumeEps_mod4_one n h1)

/-- Guarded real dimension formula matching OEIS A403465 for odd `n ≥ 3`. -/
def oddLieDimChecked (n : Nat) : Option Nat :=
  if 3 ≤ n ∧ n % 2 = 1 then
    let m := pairCount n
    some (if n % 4 = 3 then m * (m - 1) else m * m - 1)
  else
    none

theorem oddLieDimChecked_benchmarks :
    oddLieDimChecked 3 = some 6 ∧
    oddLieDimChecked 5 = some 224 ∧
    oddLieDimChecked 7 = some 3906 ∧
    oddLieDimChecked 1 = none ∧
    oddLieDimChecked 4 = none := by
  decide

/-- Complement mask maps the `V`-block `{0, ..., m - 1}` bijectively into the `JV`-block
    `{m, ..., 2m - 1}` for every `n ≥ 2`. -/
theorem compMask_maps_V_to_JV {n r : Nat} (hr : r < pairCount n) :
    let m := pairCount n
    let img := compMask n (r + 1) - 1
    m ≤ img ∧ img < retainedCount n := by
  unfold pairCount retainedCount compMask at *
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.pow_succ]
      omega
  omega

/-- Block pair `(H, D)` representing `X(H, D) = [[H, ε D], [D, H]]` on `Fin (m + m)`. -/
structure BlockHD (m : Nat) where
  H : Mat m
  D : Mat m

/-- Explicit `2m × 2m` block matrix embedding of `(H, D)` into `Fin (m + m) → Fin (m + m) → Int`. -/
def toFullBlock {m : Nat} (ε : Int) (x : BlockHD m) :
    Fin (m + m) → Fin (m + m) → Int :=
  fun r c =>
    if hr : r.val < m then
      if hc : c.val < m then
        x.H ⟨r.val, hr⟩ ⟨c.val, hc⟩
      else
        ε * x.D ⟨r.val, hr⟩ ⟨c.val - m, by omega⟩
    else
      if hc : c.val < m then
        x.D ⟨r.val - m, by omega⟩ ⟨c.val, hc⟩
      else
        x.H ⟨r.val - m, by omega⟩ ⟨c.val - m, by omega⟩

/-- Volume involution block matrix `J = [[0, ε I_m], [I_m, 0]]` on `Fin (m + m)`
    (Section 4, eq. (7)–(8)). -/
def blockJ (m : Nat) (ε : Int) : Fin (m + m) → Fin (m + m) → Int :=
  toFullBlock ε ⟨matZero m, matId m⟩

/-- Exact characterization of matrices in `so(2m)` commuting with `J = [[0, ε I_m], [I_m, 0]]`
    (Section 4, eq. (8)): `toFullBlock ε x` is skew-symmetric iff `H^T = -H` and `D^T = -ε D`
    when `ε ∈ {1, -1}`. -/
theorem toFullBlock_isSkew_iff {m : Nat} {ε : Int} (hε : ε = 1 ∨ ε = -1) (x : BlockHD m) :
    (∀ r c : Fin (m + m), toFullBlock ε x c r = -toFullBlock ε x r c) ↔
      IsSkew x.H ∧ IsEpsSym ε x.D := by
  constructor
  · intro hskew
    constructor
    · intro r c
      have h := hskew ⟨r.val, by omega⟩ ⟨c.val, by omega⟩
      simp only [toFullBlock, r.isLt, c.isLt, ↓reduceDIte] at h
      exact h
    · intro r c
      have h := hskew ⟨c.val, by omega⟩ ⟨m + r.val, by omega⟩
      have hnr : ¬(m + r.val < m) := by omega
      simp only [toFullBlock, hnr, c.isLt, ↓reduceDIte] at h
      have hsub : m + r.val - m = r.val := Nat.add_sub_cancel_left m r.val
      simp only [hsub, Fin.eta] at h
      rcases hε with rfl | rfl <;> omega
  · rintro ⟨hH, hD⟩ r c
    by_cases hr : r.val < m <;> by_cases hc : c.val < m
    · simp only [toFullBlock, hr, hc, ↓reduceDIte]
      exact hH ⟨r.val, hr⟩ ⟨c.val, hc⟩
    · simp only [toFullBlock, hr, hc, ↓reduceDIte]
      have hd := hD ⟨r.val, hr⟩ ⟨c.val - m, by omega⟩
      rcases hε with rfl | rfl <;> omega
    · simp only [toFullBlock, hr, hc, ↓reduceDIte]
      have hd := hD ⟨c.val, hc⟩ ⟨r.val - m, by omega⟩
      rcases hε with rfl | rfl <;> omega
    · simp only [toFullBlock, hr, hc, ↓reduceDIte]
      exact hH ⟨r.val - m, by omega⟩ ⟨c.val - m, by omega⟩

/-- Complex matrix `H + i D` represented as a pair `(re, im)` of `m × m` integer matrices. -/
structure ComplexMat (m : Nat) where
  re : Mat m
  im : Mat m

def IsSkewHermitian {m : Nat} (Z : ComplexMat m) : Prop :=
  IsSkew Z.re ∧ (∀ r c : Fin m, Z.im c r = Z.im r c)

def IsTracelessComplex {m : Nat} (Z : ComplexMat m) : Prop :=
  matTrace Z.re = 0 ∧ matTrace Z.im = 0

def complexMul {m : Nat} (A B : ComplexMat m) : ComplexMat m :=
  ⟨matSub (matMul A.re B.re) (matMul A.im B.im),
   matAdd (matMul A.re B.im) (matMul A.im B.re)⟩

def complexComm {m : Nat} (A B : ComplexMat m) : ComplexMat m :=
  ⟨matSub (complexMul A B).re (complexMul B A).re,
   matSub (complexMul A B).im (complexMul B A).im⟩

def psiSU {m : Nat} (x : BlockHD m) : ComplexMat m :=
  ⟨x.H, x.D⟩

def blockAdd {m : Nat} (x y : BlockHD m) : BlockHD m :=
  ⟨matAdd x.H y.H, matAdd x.D y.D⟩

/-- Lie bracket on `X(H, D)` induced by matrix commutator of `[[H, ε D], [D, H]]`. -/
def blockComm {m : Nat} (ε : Int) (x y : BlockHD m) : BlockHD m :=
  ⟨matAdd (matComm x.H y.H) (matScale ε (matComm x.D y.D)),
   matAdd (matComm x.D y.H) (matComm x.H y.D)⟩

private theorem sumFin_add :
    ∀ (k : Nat) (f g : Nat → Int),
      sumFin k (fun i => f i + g i) = sumFin k f + sumFin k g
  | 0, _, _ => by simp [sumFin]
  | k + 1, f, g => by
      simp only [sumFin, sumFin_add k f g]
      omega

private theorem sumFin_sub :
    ∀ (k : Nat) (f g : Nat → Int),
      sumFin k (fun i => f i - g i) = sumFin k f - sumFin k g
  | 0, _, _ => by simp [sumFin]
  | k + 1, f, g => by
      simp only [sumFin, sumFin_sub k f g]
      omega

private theorem sumFin_neg :
    ∀ (k : Nat) (f : Nat → Int),
      sumFin k (fun i => -f i) = -sumFin k f
  | 0, _ => by simp [sumFin]
  | k + 1, f => by
      simp only [sumFin, sumFin_neg k f]
      omega

private theorem sumFin_zero :
    ∀ k : Nat, sumFin k (fun _ => (0 : Int)) = 0
  | 0 => rfl
  | k + 1 => by simp [sumFin, sumFin_zero k]

private theorem sumFin_mul_left (c : Int) :
    ∀ (k : Nat) (f : Nat → Int),
      c * sumFin k f = sumFin k (fun i => c * f i)
  | 0, _ => by simp [sumFin]
  | k + 1, f => by
      simp only [sumFin, ← sumFin_mul_left c k f]
      exact Int.mul_add _ _ _

private theorem sumFin_congr :
    ∀ (k : Nat) (f g : Nat → Int),
      (∀ i, i < k → f i = g i) → sumFin k f = sumFin k g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
      simp only [sumFin]
      rw [sumFin_congr k f g (fun i hi => h i (by omega)), h k (by omega)]

private theorem sumFin_comm_rect :
    ∀ (r c : Nat) (g : Nat → Nat → Int),
      sumFin r (fun i => sumFin c (fun j => g i j)) =
      sumFin c (fun j => sumFin r (fun i => g i j))
  | 0, c, g => by
      simp only [sumFin]
      have hcongr :
          sumFin c (fun _ => (0 : Int)) = 0 := sumFin_zero c
      exact hcongr.symm
  | r + 1, c, g => by
      simp only [sumFin]
      rw [sumFin_comm_rect r c g,
          ← sumFin_add c (fun j => sumFin r (fun i => g i j)) (fun j => g r j)]

private theorem sumFin_comm (k : Nat) (g : Nat → Nat → Int) :
    sumFin k (fun i => sumFin k (fun j => g i j)) =
    sumFin k (fun j => sumFin k (fun i => g i j)) :=
  sumFin_comm_rect k k g

private theorem sumFin_split_add :
    ∀ (a b : Nat) (f : Nat → Int),
      sumFin (a + b) f = sumFin a f + sumFin b (fun j => f (a + j))
  | a, 0, f => by simp [sumFin]
  | a, b + 1, f => by
      have h : a + (b + 1) = (a + b) + 1 := by omega
      rw [h]
      simp only [sumFin, sumFin_split_add a b f]
      omega

private theorem sumFin_basis_pick {m : Nat} (t : Fin m) (f : Fin m → Int) :
    sumFin m (fun k => if hk : k < m then (if (⟨k, hk⟩ : Fin m) = t then f ⟨k, hk⟩ else 0) else 0) =
    f t := by
  have haux :
      ∀ (n : Nat), n ≤ m →
        sumFin n (fun k => if hk : k < m then (if (⟨k, hk⟩ : Fin m) = t then f ⟨k, hk⟩ else 0) else 0) =
        if t.val < n then f t else 0 := by
    intro n hn
    induction n with
    | zero => simp [sumFin]
    | succ k ih =>
        simp only [sumFin]
        rw [ih (by omega)]
        have hk : k < m := by omega
        simp only [hk, ↓reduceDIte]
        by_cases hkt : k = t.val
        · have hfin : (⟨k, hk⟩ : Fin m) = t := Fin.ext hkt
          have h1 : ¬(t.val < k) := by omega
          have h2 : t.val < k + 1 := by omega
          simp [hfin, h1, h2]
        · have hfin : (⟨k, hk⟩ : Fin m) ≠ t := fun h => hkt (congrArg Fin.val h)
          have hiff : (t.val < k + 1) ↔ (t.val < k) := by omega
          simp [hfin, hiff]
  have hres := haux m (Nat.le_refl m)
  simp [t.isLt] at hres
  exact hres

theorem matMul_zero_left {m : Nat} (A : Mat m) (r c : Fin m) :
    matMul (matZero m) A r c = 0 := by
  unfold matMul matZero
  have hcongr :
      sumFin m (fun k => if hk : k < m then (0 : Int) * A ⟨k, hk⟩ c else 0) =
      sumFin m (fun _ => (0 : Int)) := by
    apply sumFin_congr
    intro k hk
    simp [hk]
  rw [hcongr, sumFin_zero]

theorem matMul_zero_right {m : Nat} (A : Mat m) (r c : Fin m) :
    matMul A (matZero m) r c = 0 := by
  unfold matMul matZero
  have hcongr :
      sumFin m (fun k => if hk : k < m then A r ⟨k, hk⟩ * (0 : Int) else 0) =
      sumFin m (fun _ => (0 : Int)) := by
    apply sumFin_congr
    intro k hk
    simp [hk]
  rw [hcongr, sumFin_zero]

theorem matMul_id_left {m : Nat} (A : Mat m) (r c : Fin m) :
    matMul (matId m) A r c = A r c := by
  unfold matMul matId
  have hcongr :
      sumFin m (fun k =>
        if hk : k < m then (if r = ⟨k, hk⟩ then (1 : Int) else 0) * A ⟨k, hk⟩ c else 0) =
      sumFin m (fun k =>
        if hk : k < m then (if (⟨k, hk⟩ : Fin m) = r then A ⟨k, hk⟩ c else 0) else 0) := by
    apply sumFin_congr
    intro k hk
    simp only [hk, ↓reduceDIte]
    by_cases hkr : (⟨k, hk⟩ : Fin m) = r
    · subst hkr
      simp
    · have hrk : r ≠ ⟨k, hk⟩ := fun h => hkr h.symm
      simp [hkr, hrk]
  rw [hcongr]
  exact sumFin_basis_pick r (fun k => A k c)

theorem matMul_id_right {m : Nat} (A : Mat m) (r c : Fin m) :
    matMul A (matId m) r c = A r c := by
  unfold matMul matId
  have hcongr :
      sumFin m (fun k =>
        if hk : k < m then A r ⟨k, hk⟩ * (if ⟨k, hk⟩ = c then (1 : Int) else 0) else 0) =
      sumFin m (fun k =>
        if hk : k < m then (if (⟨k, hk⟩ : Fin m) = c then A r ⟨k, hk⟩ else 0) else 0) := by
    apply sumFin_congr
    intro k hk
    simp only [hk, ↓reduceDIte]
    by_cases hkc : (⟨k, hk⟩ : Fin m) = c <;> simp [hkc]
  rw [hcongr]
  exact sumFin_basis_pick c (fun k => A r k)

end CliffordOdd

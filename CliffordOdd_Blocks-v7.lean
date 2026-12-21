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

/-- Exact compatibility between `toFullBlock` and `blockComm` under `matMulN` / `matCommN`. -/
theorem toFullBlock_mul {m : Nat} (ε : Int) (x y : BlockHD m) (r c : Fin (m + m)) :
    matMulN (toFullBlock ε x) (toFullBlock ε y) r c =
      if hr : r.val < m then
        if hc : c.val < m then
          matAdd (matMul x.H y.H) (matScale ε (matMul x.D y.D)) ⟨r.val, hr⟩ ⟨c.val, hc⟩
        else
          matScale ε (matAdd (matMul x.H y.D) (matMul x.D y.H)) ⟨r.val, hr⟩ ⟨c.val - m, by omega⟩
      else
        if hc : c.val < m then
          matAdd (matMul x.D y.H) (matMul x.H y.D) ⟨r.val - m, by omega⟩ ⟨c.val, hc⟩
        else
          matAdd (matMul x.H y.H) (matScale ε (matMul x.D y.D))
            ⟨r.val - m, by omega⟩ ⟨c.val - m, by omega⟩ := by
  unfold matMulN
  rw [sumFin_split_add m m]
  by_cases hr : r.val < m <;> by_cases hc : c.val < m
  · simp only [hr, hc, ↓reduceDIte, matAdd, matScale, matMul]
    have hL :
        sumFin m (fun k =>
          if hk : k < m + m then
            toFullBlock ε x r ⟨k, hk⟩ * toFullBlock ε y ⟨k, hk⟩ c
          else 0) =
        sumFin m (fun k =>
          if hk : k < m then x.H ⟨r.val, hr⟩ ⟨k, hk⟩ * y.H ⟨k, hk⟩ ⟨c.val, hc⟩ else 0) := by
      apply sumFin_congr
      intro k hk
      have hkm : k < m + m := by omega
      simp [toFullBlock, hr, hc, hk, hkm]
    have hR :
        sumFin m (fun j =>
          if hj : m + j < m + m then
            toFullBlock ε x r ⟨m + j, hj⟩ * toFullBlock ε y ⟨m + j, hj⟩ c
          else 0) =
        ε * sumFin m (fun j =>
          if hj : j < m then x.D ⟨r.val, hr⟩ ⟨j, hj⟩ * y.D ⟨j, hj⟩ ⟨c.val, hc⟩ else 0) := by
      rw [sumFin_mul_left]
      apply sumFin_congr
      intro j hj
      have hjm : m + j < m + m := by omega
      have hnot : ¬(m + j < m) := by omega
      have hsub : m + j - m = j := by omega
      simp only [toFullBlock, hr, hc, hj, hjm, hnot, hsub, ↓reduceDIte]
      exact Int.mul_assoc _ _ _
    rw [hL, hR]
  · simp only [hr, hc, ↓reduceDIte, matAdd, matScale, matMul]
    have hL :
        sumFin m (fun k =>
          if hk : k < m + m then
            toFullBlock ε x r ⟨k, hk⟩ * toFullBlock ε y ⟨k, hk⟩ c
          else 0) =
        ε * sumFin m (fun k =>
          if hk : k < m then x.H ⟨r.val, hr⟩ ⟨k, hk⟩ * y.D ⟨k, hk⟩ ⟨c.val - m, by omega⟩ else 0) := by
      rw [sumFin_mul_left]
      apply sumFin_congr
      intro k hk
      have hkm : k < m + m := by omega
      simp only [toFullBlock, hr, hc, hk, hkm, ↓reduceDIte]
      rw [Int.mul_comm ε (y.D _ _), ← Int.mul_assoc,
          Int.mul_comm (x.H _ _ * y.D _ _) ε]
    have hR :
        sumFin m (fun j =>
          if hj : m + j < m + m then
            toFullBlock ε x r ⟨m + j, hj⟩ * toFullBlock ε y ⟨m + j, hj⟩ c
          else 0) =
        ε * sumFin m (fun j =>
          if hj : j < m then x.D ⟨r.val, hr⟩ ⟨j, hj⟩ * y.H ⟨j, hj⟩ ⟨c.val - m, by omega⟩ else 0) := by
      rw [sumFin_mul_left]
      apply sumFin_congr
      intro j hj
      have hjm : m + j < m + m := by omega
      have hnot : ¬(m + j < m) := by omega
      have hsub : m + j - m = j := by omega
      simp only [toFullBlock, hr, hc, hj, hjm, hnot, hsub, ↓reduceDIte]
      exact Int.mul_assoc _ _ _
    rw [hL, hR, ← Int.mul_add]
  · simp only [hr, hc, ↓reduceDIte, matAdd, matMul]
    have hL :
        sumFin m (fun k =>
          if hk : k < m + m then
            toFullBlock ε x r ⟨k, hk⟩ * toFullBlock ε y ⟨k, hk⟩ c
          else 0) =
        sumFin m (fun k =>
          if hk : k < m then x.D ⟨r.val - m, by omega⟩ ⟨k, hk⟩ * y.H ⟨k, hk⟩ ⟨c.val, hc⟩ else 0) := by
      apply sumFin_congr
      intro k hk
      have hkm : k < m + m := by omega
      simp [toFullBlock, hr, hc, hk, hkm]
    have hR :
        sumFin m (fun j =>
          if hj : m + j < m + m then
            toFullBlock ε x r ⟨m + j, hj⟩ * toFullBlock ε y ⟨m + j, hj⟩ c
          else 0) =
        sumFin m (fun j =>
          if hj : j < m then x.H ⟨r.val - m, by omega⟩ ⟨j, hj⟩ * y.D ⟨j, hj⟩ ⟨c.val, hc⟩ else 0) := by
      apply sumFin_congr
      intro j hj
      have hjm : m + j < m + m := by omega
      have hnot : ¬(m + j < m) := by omega
      have hsub : m + j - m = j := by omega
      simp [toFullBlock, hr, hc, hj, hjm, hnot, hsub]
    rw [hL, hR]
  · simp only [hr, hc, ↓reduceDIte, matAdd, matScale, matMul]
    have hL :
        sumFin m (fun k =>
          if hk : k < m + m then
            toFullBlock ε x r ⟨k, hk⟩ * toFullBlock ε y ⟨k, hk⟩ c
          else 0) =
        ε * sumFin m (fun k =>
          if hk : k < m then
            x.D ⟨r.val - m, by omega⟩ ⟨k, hk⟩ * y.D ⟨k, hk⟩ ⟨c.val - m, by omega⟩
          else 0) := by
      rw [sumFin_mul_left]
      apply sumFin_congr
      intro k hk
      have hkm : k < m + m := by omega
      simp only [toFullBlock, hr, hc, hk, hkm, ↓reduceDIte]
      rw [Int.mul_comm ε (y.D _ _), ← Int.mul_assoc,
          Int.mul_comm (x.D _ _ * y.D _ _) ε]
    have hR :
        sumFin m (fun j =>
          if hj : m + j < m + m then
            toFullBlock ε x r ⟨m + j, hj⟩ * toFullBlock ε y ⟨m + j, hj⟩ c
          else 0) =
        sumFin m (fun j =>
          if hj : j < m then
            x.H ⟨r.val - m, by omega⟩ ⟨j, hj⟩ * y.H ⟨j, hj⟩ ⟨c.val - m, by omega⟩
          else 0) := by
      apply sumFin_congr
      intro j hj
      have hjm : m + j < m + m := by omega
      have hnot : ¬(m + j < m) := by omega
      have hsub : m + j - m = j := by omega
      simp [toFullBlock, hr, hc, hj, hjm, hnot, hsub]
    rw [hL, hR]
    omega

/-- The `2m × 2m` matrix commutator of `toFullBlock ε x` and `toFullBlock ε y`
    equals `toFullBlock ε (blockComm ε x y)`. -/
theorem toFullBlock_comm {m : Nat} (ε : Int) (x y : BlockHD m) (r c : Fin (m + m)) :
    matCommN (toFullBlock ε x) (toFullBlock ε y) r c =
      toFullBlock ε (blockComm ε x y) r c := by
  unfold matCommN
  rw [toFullBlock_mul ε x y r c, toFullBlock_mul ε y x r c]
  by_cases hr : r.val < m <;> by_cases hc : c.val < m <;>
    simp only [toFullBlock, blockComm, matAdd, matSub, matScale, matComm, hr, hc, ↓reduceDIte]
  · rw [Int.mul_sub]
    omega
  · simp only [Int.mul_add, Int.mul_sub]
    omega
  · omega
  · rw [Int.mul_sub]
    omega

/-- Every block operator `X(H, D) = toFullBlock ε x` commutes with `J = [[0, ε I_m], [I_m, 0]]`
    on `Fin (m + m)` (Section 4, eq. (7)–(8)). -/
theorem toFullBlock_comm_blockJ {m : Nat} (ε : Int) (x : BlockHD m) (r c : Fin (m + m)) :
    matCommN (toFullBlock ε x) (blockJ m ε) r c = 0 := by
  unfold blockJ
  rw [toFullBlock_comm ε x ⟨matZero m, matId m⟩ r c]
  have hH : ∀ i j : Fin m, (blockComm ε x ⟨matZero m, matId m⟩).H i j = 0 := by
    intro i j
    unfold blockComm matAdd matScale matComm matSub
    dsimp only
    rw [matMul_zero_right, matMul_zero_left, matMul_id_right, matMul_id_left]
    simp
  have hD : ∀ i j : Fin m, (blockComm ε x ⟨matZero m, matId m⟩).D i j = 0 := by
    intro i j
    unfold blockComm matAdd matComm matSub
    dsimp only
    rw [matMul_zero_right, matMul_zero_left, matMul_id_right, matMul_id_left]
    simp
  by_cases hr : r.val < m <;> by_cases hc : c.val < m <;>
    simp [toFullBlock, hr, hc, hH, hD]

/-- The block involution satisfies `J^2 = ε · I_{2m}` on `Fin (m + m)` (Section 4, eq. (7)). -/
theorem blockJ_sq {m : Nat} (ε : Int) (r c : Fin (m + m)) :
    matMulN (blockJ m ε) (blockJ m ε) r c = if r = c then ε else 0 := by
  unfold blockJ
  rw [toFullBlock_mul ε ⟨matZero m, matId m⟩ ⟨matZero m, matId m⟩ r c]
  by_cases hr : r.val < m <;> by_cases hc : c.val < m
  · simp only [hr, hc, ↓reduceDIte, matAdd, matScale]
    rw [matMul_zero_left, matMul_id_left]
    by_cases hrc : r = c
    · subst hrc
      simp [matId]
    · have hne : (⟨r.val, hr⟩ : Fin m) ≠ ⟨c.val, hc⟩ := by
        intro h
        have hv : r.val = c.val := congrArg (Fin.val : Fin m → Nat) h
        exact hrc (Fin.ext hv)
      simp [matId, hrc, hne]
  · simp only [hr, hc, ↓reduceDIte, matAdd, matScale]
    rw [matMul_zero_left, matMul_zero_right]
    have hne : r ≠ c := fun h => hc (h ▸ hr)
    simp [hne]
  · simp only [hr, hc, ↓reduceDIte, matAdd]
    rw [matMul_zero_right, matMul_zero_left]
    have hne : r ≠ c := fun h => hr (h ▸ hc)
    simp [hne]
  · simp only [hr, hc, ↓reduceDIte, matAdd, matScale]
    rw [matMul_zero_left, matMul_id_left]
    by_cases hrc : r = c
    · subst hrc
      simp [matId]
    · have hne : (⟨r.val - m, by omega⟩ : Fin m) ≠ ⟨c.val - m, by omega⟩ := by
        intro h
        have hv : r.val - m = c.val - m := congrArg (Fin.val : Fin m → Nat) h
        exact hrc (Fin.ext (by omega))
      simp [matId, hrc, hne]

/-- Transpose reverses matrix multiplication: `(A * B)^T = B^T * A^T`. -/
theorem matMul_transpose {m : Nat} (A B : Mat m) (r c : Fin m) :
    matMul A B c r = matMul (matTranspose B) (matTranspose A) r c := by
  unfold matMul matTranspose
  apply sumFin_congr
  intro k hk
  simp only [hk, ↓reduceDIte]
  exact Int.mul_comm _ _

/-- Transpose negates commutators: `[A, B]^T = -[A^T, B^T]`. -/
theorem matComm_transpose {m : Nat} (A B : Mat m) (r c : Fin m) :
    matComm A B c r = -matComm (matTranspose A) (matTranspose B) r c := by
  unfold matComm matSub
  rw [matMul_transpose A B r c, matMul_transpose B A r c]
  omega

/-- Every skew-symmetric matrix has zero trace. -/
theorem matTrace_isSkew {m : Nat} {H : Mat m} (hH : IsSkew H) :
    matTrace H = 0 := by
  unfold matTrace
  have hcongr :
      sumFin m (fun k => if hk : k < m then H ⟨k, hk⟩ ⟨k, hk⟩ else 0) =
      sumFin m (fun _ => (0 : Int)) := by
    apply sumFin_congr
    intro k hk
    simp only [hk, ↓reduceDIte]
    have hd := hH ⟨k, hk⟩ ⟨k, hk⟩
    omega
  rw [hcongr, sumFin_zero]

/-- Closure of `IsSkew` under the Lie bracket. -/
theorem matComm_isSkew {m : Nat} {A B : Mat m} (hA : IsSkew A) (hB : IsSkew B) :
    IsSkew (matComm A B) := by
  intro r c
  rw [matComm_transpose A B r c]
  have htrA : matTranspose A = matNeg A := by
    funext i j
    unfold matTranspose matNeg
    exact hA i j
  have htrB : matTranspose B = matNeg B := by
    funext i j
    unfold matTranspose matNeg
    exact hB i j
  rw [htrA, htrB]
  unfold matComm matSub matMul matNeg
  have h1 :
      sumFin m (fun k => if hk : k < m then (-A r ⟨k, hk⟩) * (-B ⟨k, hk⟩ c) else 0) =
      sumFin m (fun k => if hk : k < m then A r ⟨k, hk⟩ * B ⟨k, hk⟩ c else 0) := by
    apply sumFin_congr
    intro k hk
    simp only [hk, ↓reduceDIte]
    exact Int.neg_mul_neg _ _
  have h2 :
      sumFin m (fun k => if hk : k < m then (-B r ⟨k, hk⟩) * (-A ⟨k, hk⟩ c) else 0) =
      sumFin m (fun k => if hk : k < m then B r ⟨k, hk⟩ * A ⟨k, hk⟩ c else 0) := by
    apply sumFin_congr
    intro k hk
    simp only [hk, ↓reduceDIte]
    exact Int.neg_mul_neg _ _
  rw [h1, h2]

private theorem matComm_sym_skew {m : Nat} {S K : Mat m}
    (hS : ∀ r c : Fin m, S c r = S r c) (hK : IsSkew K) :
    ∀ r c : Fin m, matComm S K c r = matComm S K r c := by
  intro r c
  rw [matComm_transpose S K r c]
  have htrS : matTranspose S = S := by
    funext i j
    unfold matTranspose
    exact hS i j
  have htrK : matTranspose K = matNeg K := by
    funext i j
    unfold matTranspose matNeg
    exact hK i j
  rw [htrS, htrK]
  unfold matComm matSub matMul matNeg
  have h1 :
      sumFin m (fun k => if hk : k < m then S r ⟨k, hk⟩ * (-K ⟨k, hk⟩ c) else 0) =
      -sumFin m (fun k => if hk : k < m then S r ⟨k, hk⟩ * K ⟨k, hk⟩ c else 0) := by
    rw [← sumFin_neg]
    apply sumFin_congr
    intro k hk
    simp only [hk, ↓reduceDIte]
    exact Int.mul_neg _ _
  have h2 :
      sumFin m (fun k => if hk : k < m then (-K r ⟨k, hk⟩) * S ⟨k, hk⟩ c else 0) =
      -sumFin m (fun k => if hk : k < m then K r ⟨k, hk⟩ * S ⟨k, hk⟩ c else 0) := by
    rw [← sumFin_neg]
    apply sumFin_congr
    intro k hk
    simp only [hk, ↓reduceDIte]
    exact Int.neg_mul _ _
  rw [h1, h2]
  omega

/-- Closure of the block symmetry conditions `H^T = -H`, `D^T = -ε D` under `blockComm ε`
    for `ε ∈ {1, -1}` (covering both odd residue classes modulo 4). -/
theorem blockComm_preserves_sym {m : Nat} {ε : Int} (hε : ε = 1 ∨ ε = -1)
    {x y : BlockHD m}
    (hxH : IsSkew x.H) (hxD : IsEpsSym ε x.D)
    (hyH : IsSkew y.H) (hyD : IsEpsSym ε y.D) :
    IsSkew (blockComm ε x y).H ∧ IsEpsSym ε (blockComm ε x y).D := by
  rcases hε with rfl | rfl
  · have hxD_skew : IsSkew x.D := fun i j => by
      have h := hxD i j
      simp only [Int.one_mul] at h
      exact h
    have hyD_skew : IsSkew y.D := fun i j => by
      have h := hyD i j
      simp only [Int.one_mul] at h
      exact h
    constructor
    · intro r c
      unfold blockComm matAdd matScale
      dsimp only
      have hHH := matComm_isSkew hxH hyH r c
      have hDD := matComm_isSkew hxD_skew hyD_skew r c
      omega
    · intro r c
      unfold blockComm matAdd
      dsimp only
      have hDH := matComm_isSkew hxD_skew hyH r c
      have hHD := matComm_isSkew hxH hyD_skew r c
      omega
  · have hxD_sym : ∀ i j : Fin m, x.D j i = x.D i j := fun i j => by
      have h := hxD i j
      simp only [Int.neg_one_mul] at h
      omega
    have hyD_sym : ∀ i j : Fin m, y.D j i = y.D i j := fun i j => by
      have h := hyD i j
      simp only [Int.neg_one_mul] at h
      omega
    constructor
    · intro r c
      unfold blockComm matAdd matScale
      dsimp only
      have hHH := matComm_isSkew hxH hyH r c
      have hDD : matComm x.D y.D c r = -matComm x.D y.D r c := by
        rw [matComm_transpose x.D y.D r c]
        have htrX : matTranspose x.D = x.D := by
          funext i j
          unfold matTranspose
          exact hxD_sym i j
        have htrY : matTranspose y.D = y.D := by
          funext i j
          unfold matTranspose
          exact hyD_sym i j
        rw [htrX, htrY]
      omega
    · intro r c
      unfold blockComm matAdd
      dsimp only
      have hDH := matComm_sym_skew hxD_sym hyH r c
      have hHD : matComm x.H y.D c r = matComm x.H y.D r c := by
        have hswap := matComm_sym_skew hyD_sym hxH r c
        have hanti : matComm x.H y.D c r = -matComm y.D x.H c r ∧
            matComm x.H y.D r c = -matComm y.D x.H r c := by
          unfold matComm matSub
          constructor <;> omega
        omega
      omega

/-- Cyclicity of trace: `tr(A * B) = tr(B * A)`. -/
theorem matTrace_mul_comm {m : Nat} (A B : Mat m) :
    matTrace (matMul A B) = matTrace (matMul B A) := by
  unfold matTrace matMul
  have hL :
      sumFin m (fun i =>
        if hi : i < m then
          sumFin m (fun j => if hj : j < m then A ⟨i, hi⟩ ⟨j, hj⟩ * B ⟨j, hj⟩ ⟨i, hi⟩ else 0)
        else 0) =
      sumFin m (fun i => sumFin m (fun j =>
        if hi : i < m then
          if hj : j < m then A ⟨i, hi⟩ ⟨j, hj⟩ * B ⟨j, hj⟩ ⟨i, hi⟩ else 0
        else 0)) := by
    apply sumFin_congr
    intro i hi
    simp [hi]
  have hR :
      sumFin m (fun j =>
        if hj : j < m then
          sumFin m (fun i => if hi : i < m then B ⟨j, hj⟩ ⟨i, hi⟩ * A ⟨i, hi⟩ ⟨j, hj⟩ else 0)
        else 0) =
      sumFin m (fun j => sumFin m (fun i =>
        if hi : i < m then
          if hj : j < m then A ⟨i, hi⟩ ⟨j, hj⟩ * B ⟨j, hj⟩ ⟨i, hi⟩ else 0
        else 0)) := by
    apply sumFin_congr
    intro j hj
    simp only [hj, ↓reduceDIte]
    apply sumFin_congr
    intro i hi
    simp only [hi, ↓reduceDIte]
    exact Int.mul_comm _ _
  rw [hL, hR]
  exact sumFin_comm m _

/-- Every commutator has zero trace: `tr([A, B]) = 0`. -/
theorem matTrace_comm {m : Nat} (A B : Mat m) :
    matTrace (matComm A B) = 0 := by
  unfold matTrace matComm matSub
  have hsub :
      sumFin m (fun k => if hk : k < m then matMul A B ⟨k, hk⟩ ⟨k, hk⟩ - matMul B A ⟨k, hk⟩ ⟨k, hk⟩ else 0) =
      matTrace (matMul A B) - matTrace (matMul B A) := by
    unfold matTrace
    rw [← sumFin_sub]
    apply sumFin_congr
    intro k hk
    simp [hk]
  rw [hsub, matTrace_mul_comm]
  omega

/-- For `ε = -1` (`n ≡ 1 mod 4`), the lower-left block `D` of `[X₁, X₂]` is always traceless. -/
theorem blockComm_trace_D_zero {m : Nat} (x y : BlockHD m) :
    matTrace (blockComm (-1) x y).D = 0 := by
  unfold blockComm matTrace matAdd
  dsimp only
  have hadd :
      sumFin m (fun k =>
        if hk : k < m then matComm x.D y.H ⟨k, hk⟩ ⟨k, hk⟩ + matComm x.H y.D ⟨k, hk⟩ ⟨k, hk⟩ else 0) =
      matTrace (matComm x.D y.H) + matTrace (matComm x.H y.D) := by
    unfold matTrace
    rw [← sumFin_add]
    apply sumFin_congr
    intro k hk
    simp [hk]
  rw [hadd, matTrace_comm, matTrace_comm]
  omega

/-- `n ≡ 3 (mod 4)` (`ε = 1`) Lie homomorphism `X(H, D) ↦ (H + D, H - D)` onto `so(m) ⊕ so(m)`. -/
def phiPlus {m : Nat} (x : BlockHD m) : Mat m := matAdd x.H x.D
def phiMinus {m : Nat} (x : BlockHD m) : Mat m := matSub x.H x.D

private theorem matMul_add_left {m : Nat} (A B C : Mat m) (r c : Fin m) :
    matMul (matAdd A B) C r c = matMul A C r c + matMul B C r c := by
  unfold matMul matAdd
  rw [← sumFin_add]
  apply sumFin_congr
  intro k hk
  simp only [hk, ↓reduceDIte]
  exact Int.add_mul _ _ _

private theorem matMul_add_right {m : Nat} (A B C : Mat m) (r c : Fin m) :
    matMul A (matAdd B C) r c = matMul A B r c + matMul A C r c := by
  unfold matMul matAdd
  rw [← sumFin_add]
  apply sumFin_congr
  intro k hk
  simp only [hk, ↓reduceDIte]
  exact Int.mul_add _ _ _

private theorem matMul_sub_left {m : Nat} (A B C : Mat m) (r c : Fin m) :
    matMul (matSub A B) C r c = matMul A C r c - matMul B C r c := by
  unfold matMul matSub
  rw [← sumFin_sub]
  apply sumFin_congr
  intro k hk
  simp only [hk, ↓reduceDIte]
  exact Int.sub_mul _ _ _

private theorem matMul_sub_right {m : Nat} (A B C : Mat m) (r c : Fin m) :
    matMul A (matSub B C) r c = matMul A B r c - matMul A C r c := by
  unfold matMul matSub
  rw [← sumFin_sub]
  apply sumFin_congr
  intro k hk
  simp only [hk, ↓reduceDIte]
  exact Int.mul_sub _ _ _

/-- Bracket preservation for `H + D` when `ε = 1` (`n ≡ 3 mod 4`). -/
theorem phiPlus_comm {m : Nat} (x y : BlockHD m) (r c : Fin m) :
    phiPlus (blockComm 1 x y) r c = matComm (phiPlus x) (phiPlus y) r c := by
  change
    ((matMul x.H y.H r c - matMul y.H x.H r c) +
      1 * (matMul x.D y.D r c - matMul y.D x.D r c)) +
    ((matMul x.D y.H r c - matMul y.H x.D r c) +
      (matMul x.H y.D r c - matMul y.D x.H r c)) =
    matMul (matAdd x.H x.D) (matAdd y.H y.D) r c -
      matMul (matAdd y.H y.D) (matAdd x.H x.D) r c
  rw [matMul_add_left, matMul_add_right, matMul_add_right,
      matMul_add_left, matMul_add_right, matMul_add_right]
  omega

/-- Bracket preservation for `H - D` when `ε = 1` (`n ≡ 3 mod 4`). -/
theorem phiMinus_comm {m : Nat} (x y : BlockHD m) (r c : Fin m) :
    phiMinus (blockComm 1 x y) r c = matComm (phiMinus x) (phiMinus y) r c := by
  change
    ((matMul x.H y.H r c - matMul y.H x.H r c) +
      1 * (matMul x.D y.D r c - matMul y.D x.D r c)) -
    ((matMul x.D y.H r c - matMul y.H x.D r c) +
      (matMul x.H y.D r c - matMul y.D x.H r c)) =
    matMul (matSub x.H x.D) (matSub y.H y.D) r c -
      matMul (matSub y.H y.D) (matSub x.H x.D) r c
  rw [matMul_sub_left, matMul_sub_right, matMul_sub_right,
      matMul_sub_left, matMul_sub_right, matMul_sub_right]
  omega




/-- Injectivity of `X(H, D) ↦ (H + D, H - D)` over `Int`. -/
theorem phi_injective {m : Nat} (x y : BlockHD m)
    (hP : ∀ r c, phiPlus x r c = phiPlus y r c)
    (hM : ∀ r c, phiMinus x r c = phiMinus y r c) :
    (∀ r c, x.H r c = y.H r c) ∧ (∀ r c, x.D r c = y.D r c) := by
  constructor <;> intro r c
  · have hp := hP r c
    have hm := hM r c
    simp only [phiPlus, phiMinus, matAdd, matSub] at hp hm
    omega
  · have hp := hP r c
    have hm := hM r c
    simp only [phiPlus, phiMinus, matAdd, matSub] at hp hm
    omega

/-- Scaled inverse `(U, V) ↦ (U + V, U - V)` equals `2 · (H, D)` without requiring division. -/
theorem phi_scaled_inv {m : Nat} (U V : Mat m) :
    let x : BlockHD m := ⟨matAdd U V, matSub U V⟩
    (∀ r c, phiPlus x r c = 2 * U r c) ∧
    (∀ r c, phiMinus x r c = 2 * V r c) := by
  constructor
  · intro r c
    unfold phiPlus matAdd matSub
    dsimp only
    omega
  · intro r c
    unfold phiMinus matAdd matSub
    dsimp only
    omega

/-- Target membership in `su(m)` for `psiSU x = x.H + i x.D` when `ε = -1` and `tr(x.D) = 0`. -/
theorem psiSU_mem_su {m : Nat} {x : BlockHD m}
    (hH : IsSkew x.H) (hD : IsEpsSym (-1) x.D) (htrD : matTrace x.D = 0) :
    IsSkewHermitian (psiSU x) ∧ IsTracelessComplex (psiSU x) := by
  refine ⟨⟨hH, ?_⟩, ⟨matTrace_isSkew hH, htrD⟩⟩
  intro r c
  have hd := hD r c
  rw [Int.neg_one_mul] at hd
  change x.D c r = x.D r c
  omega

/-- Injectivity and surjectivity of `psiSU` onto pairs `(re, im)` satisfying `IsSkewHermitian`
    and `IsTracelessComplex`. -/
theorem psiSU_bijective {m : Nat} :
    (∀ x y : BlockHD m,
      (∀ r c, (psiSU x).re r c = (psiSU y).re r c) →
      (∀ r c, (psiSU x).im r c = (psiSU y).im r c) →
      (∀ r c, x.H r c = y.H r c) ∧ (∀ r c, x.D r c = y.D r c)) ∧
    (∀ Z : ComplexMat m, IsSkewHermitian Z → IsTracelessComplex Z →
      ∃ x : BlockHD m,
        IsSkew x.H ∧ IsEpsSym (-1) x.D ∧ matTrace x.D = 0 ∧ psiSU x = Z) := by
  constructor
  · intro x y hre him
    exact ⟨hre, him⟩
  · intro Z hskew htr
    refine ⟨⟨Z.re, Z.im⟩, hskew.1, ?_, htr.2, rfl⟩
    intro r c
    have hs := hskew.2 r c
    dsimp only
    rw [Int.neg_one_mul]
    omega

/-- Bracket preservation for `psiSU : X(H, D) ↦ H + i D` onto `su(m)` when `ε = -1` (`n ≡ 1 mod 4`). -/
theorem psi_su_comm {m : Nat} (x y : BlockHD m) (r c : Fin m) :
    (psiSU (blockComm (-1) x y)).re r c = (complexComm (psiSU x) (psiSU y)).re r c ∧
    (psiSU (blockComm (-1) x y)).im r c = (complexComm (psiSU x) (psiSU y)).im r c := by
  unfold psiSU blockComm complexComm complexMul matComm matAdd matSub matScale
  dsimp only
  simp only [Int.neg_one_mul]
  constructor <;> omega

/-- Elementary skew rotation `F(s, t) = e_s e_t^T - e_t e_s^T` on `Fin m`. -/
def elemSkew {m : Nat} (s t : Fin m) : Mat m :=
  fun r c => (if r = s ∧ c = t then 1 else 0) - (if r = t ∧ c = s then 1 else 0)

/-- Elementary symmetric off-diagonal matrix `S(s, t) = e_s e_t^T + e_t e_s^T` on `Fin m`. -/
def elemSym {m : Nat} (s t : Fin m) : Mat m :=
  fun r c => (if r = s ∧ c = t then 1 else 0) + (if r = t ∧ c = s then 1 else 0)

/-- Elementary traceless diagonal matrix `e_s e_s^T - e_t e_t^T` on `Fin m`. -/
def elemDiagDiff {m : Nat} (s t : Fin m) : Mat m :=
  fun r c => (if r = s ∧ c = s then 1 else 0) - (if r = t ∧ c = t then 1 else 0)

private theorem mul_pick {m : Nat} (r u v : Fin m) (g : Fin m → Int) :
    sumFin m (fun k =>
      if hk : k < m then
        (if r = u ∧ (⟨k, hk⟩ : Fin m) = v then (1 : Int) else 0) * g ⟨k, hk⟩
      else 0) =
    if r = u then g v else 0 := by
  by_cases hru : r = u
  · subst hru
    simp only [true_and, ↓reduceIte]
    have hcongr :
        sumFin m (fun k =>
          if hk : k < m then
            (if (⟨k, hk⟩ : Fin m) = v then (1 : Int) else 0) * g ⟨k, hk⟩
          else 0) =
        sumFin m (fun k =>
          if hk : k < m then
            if (⟨k, hk⟩ : Fin m) = v then g ⟨k, hk⟩ else 0
          else 0) := by
      apply sumFin_congr
      intro k hk
      simp only [hk, ↓reduceDIte]
      by_cases hkv : (⟨k, hk⟩ : Fin m) = v <;> simp [hkv]
    rw [hcongr]
    exact sumFin_basis_pick v g
  · simp only [hru, false_and, ↓reduceIte, Int.zero_mul]
    have hcongr :
        sumFin m (fun k => if _ : k < m then (0 : Int) else 0) =
        sumFin m (fun _ => (0 : Int)) := by
      apply sumFin_congr
      intro k hk
      simp [hk]
    rw [hcongr, sumFin_zero]

/-- Exact Section 4 identity for `n ≡ 1 (mod 4)`:
    `[F(s, t), s t^T + t s^T] = 2 (s s^T - t t^T)` for distinct `s, t : Fin m`. -/
theorem comm_elemSkew_elemSym {m : Nat} {s t : Fin m} (hst : s ≠ t) (r c : Fin m) :
    matComm (elemSkew s t) (elemSym s t) r c = 2 * elemDiagDiff s t r c := by
  unfold matComm matSub matMul elemSkew elemSym elemDiagDiff
  let gSym : Fin m → Int :=
    fun q => (if q = s ∧ c = t then (1 : Int) else 0) + (if q = t ∧ c = s then 1 else 0)
  let gSkew : Fin m → Int :=
    fun q => (if q = s ∧ c = t then (1 : Int) else 0) - (if q = t ∧ c = s then 1 else 0)
  have h1 :
      sumFin m (fun k =>
        if hk : k < m then
          ((if r = s ∧ (⟨k, hk⟩ : Fin m) = t then (1 : Int) else 0) -
           (if r = t ∧ (⟨k, hk⟩ : Fin m) = s then (1 : Int) else 0)) *
          gSym ⟨k, hk⟩
        else 0) =
      (if r = s then gSym t else 0) - (if r = t then gSym s else 0) := by
    have hsplit :
        sumFin m (fun k =>
          if hk : k < m then
            ((if r = s ∧ (⟨k, hk⟩ : Fin m) = t then (1 : Int) else 0) -
             (if r = t ∧ (⟨k, hk⟩ : Fin m) = s then (1 : Int) else 0)) *
            gSym ⟨k, hk⟩
          else 0) =
        sumFin m (fun k =>
          if hk : k < m then
            (if r = s ∧ (⟨k, hk⟩ : Fin m) = t then (1 : Int) else 0) * gSym ⟨k, hk⟩
          else 0) -
        sumFin m (fun k =>
          if hk : k < m then
            (if r = t ∧ (⟨k, hk⟩ : Fin m) = s then (1 : Int) else 0) * gSym ⟨k, hk⟩
          else 0) := by
      rw [← sumFin_sub]
      apply sumFin_congr
      intro k hk
      simp only [hk, ↓reduceDIte]
      exact Int.sub_mul _ _ _
    rw [hsplit, mul_pick r s t gSym, mul_pick r t s gSym]
  have h2 :
      sumFin m (fun k =>
        if hk : k < m then
          ((if r = s ∧ (⟨k, hk⟩ : Fin m) = t then (1 : Int) else 0) +
           (if r = t ∧ (⟨k, hk⟩ : Fin m) = s then (1 : Int) else 0)) *
          gSkew ⟨k, hk⟩
        else 0) =
      (if r = s then gSkew t else 0) + (if r = t then gSkew s else 0) := by
    have hsplit :
        sumFin m (fun k =>
          if hk : k < m then
            ((if r = s ∧ (⟨k, hk⟩ : Fin m) = t then (1 : Int) else 0) +
             (if r = t ∧ (⟨k, hk⟩ : Fin m) = s then (1 : Int) else 0)) *
            gSkew ⟨k, hk⟩
          else 0) =
        sumFin m (fun k =>
          if hk : k < m then
            (if r = s ∧ (⟨k, hk⟩ : Fin m) = t then (1 : Int) else 0) * gSkew ⟨k, hk⟩
          else 0) +
        sumFin m (fun k =>
          if hk : k < m then
            (if r = t ∧ (⟨k, hk⟩ : Fin m) = s then (1 : Int) else 0) * gSkew ⟨k, hk⟩
          else 0) := by
      rw [← sumFin_add]
      apply sumFin_congr
      intro k hk
      simp only [hk, ↓reduceDIte]
      exact Int.add_mul _ _ _
    rw [hsplit, mul_pick r s t gSkew, mul_pick r t s gSkew]
  change (sumFin m (fun k =>
            if hk : k < m then
              ((if r = s ∧ (⟨k, hk⟩ : Fin m) = t then (1 : Int) else 0) -
               (if r = t ∧ (⟨k, hk⟩ : Fin m) = s then (1 : Int) else 0)) *
              gSym ⟨k, hk⟩
            else 0)) -
         (sumFin m (fun k =>
            if hk : k < m then
              ((if r = s ∧ (⟨k, hk⟩ : Fin m) = t then (1 : Int) else 0) +
               (if r = t ∧ (⟨k, hk⟩ : Fin m) = s then (1 : Int) else 0)) *
              gSkew ⟨k, hk⟩
            else 0)) = _
  rw [h1, h2]
  dsimp only [gSym, gSkew]
  have hts : t ≠ s := fun h => hst h.symm
  simp only [hst, hts, false_and, ↓reduceIte]
  by_cases hrs : r = s <;> by_cases hrt : r = t <;>
    by_cases hcs : c = s <;> by_cases hct : c = t <;> simp_all

namespace CliffordOddStep01
open CliffordOdd

/-- Pure upper-diagonal block `X(H, 0)`. -/
def upperBlock {m : Nat} (H : Mat m) : BlockHD m :=
  { H := H, D := matZero m }

/-- Pure off-diagonal block `X(0, D)`. -/
def lowerBlock {m : Nat} (D : Mat m) : BlockHD m :=
  { H := matZero m, D := D }

theorem matComm_zero_left {m : Nat} (B : Mat m) (r c : Fin m) :
    matComm (matZero m) B r c = 0 := by
  simp [matComm, matSub, CliffordOdd.matMul_zero_left, CliffordOdd.matMul_zero_right]

theorem matComm_zero_right {m : Nat} (A : Mat m) (r c : Fin m) :
    matComm A (matZero m) r c = 0 := by
  simp [matComm, matSub, CliffordOdd.matMul_zero_left, CliffordOdd.matMul_zero_right]

/-- `[X(H₁, 0), X(H₂, 0)] = X([H₁, H₂], 0)`. -/
theorem blockComm_upper_upper {m : Nat} (ε : Int) (H₁ H₂ : Mat m) :
    blockComm ε (upperBlock H₁) (upperBlock H₂) = upperBlock (matComm H₁ H₂) := by
  dsimp [blockComm, upperBlock]
  congr 1 <;> funext r c <;>
    simp [matAdd, matScale, matZero, matComm_zero_left, matComm_zero_right]

/-- `[X(H₁, 0), X(0, D₂)] = X(0, [H₁, D₂])`. -/
theorem blockComm_upper_lower {m : Nat} (ε : Int) (H₁ D₂ : Mat m) :
    blockComm ε (upperBlock H₁) (lowerBlock D₂) = lowerBlock (matComm H₁ D₂) := by
  dsimp [blockComm, upperBlock, lowerBlock]
  congr 1 <;> funext r c <;>
    simp [matAdd, matScale, matZero, matComm_zero_left, matComm_zero_right]

/-- `[X(0, D₁), X(0, D₂)] = X(ε [D₁, D₂], 0)`. -/
theorem blockComm_lower_lower {m : Nat} (ε : Int) (D₁ D₂ : Mat m) :
    blockComm ε (lowerBlock D₁) (lowerBlock D₂) = upperBlock (matScale ε (matComm D₁ D₂)) := by
  dsimp [blockComm, upperBlock, lowerBlock]
  congr 1 <;> funext r c <;>
    simp [matAdd, matScale, matZero, matComm_zero_left, matComm_zero_right]

namespace CliffordOddStep02
open CliffordOdd

/-- Matrix unit `E_{p,q}` with `1` at `(p, q)` and `0` elsewhere. -/
def elemUnit {m : Nat} (p q : Fin m) : Mat m :=
  fun r c => if r = p && c = q then 1 else 0

/-- Elementary off-diagonal block `E_{p,q} - ε E_{q,p}`. -/
def elemD {m : Nat} (ε : Int) (p q : Fin m) : Mat m :=
  fun r c => elemUnit p q r c - ε * elemUnit q p r c

theorem eps_sq_eq_one_of_unit {ε : Int} (hε : ε = 1 ∨ ε = -1) : ε * ε = 1 := by
  rcases hε with rfl | rfl <;> rfl

theorem elemUnit_transpose {m : Nat} (p q r c : Fin m) :
    elemUnit p q c r = elemUnit q p r c := by
  simp [elemUnit, Bool.and_comm]

theorem elemSkew_eq_units {m : Nat} (p q r c : Fin m) :
    CliffordOdd.elemSkew p q r c = elemUnit p q r c - elemUnit q p r c := by
  dsimp only [CliffordOdd.elemSkew, elemUnit]
  by_cases hrp : r = p <;> by_cases hcq : c = q <;>
    by_cases hrq : r = q <;> by_cases hcp : c = p <;>
    simp [hrp, hcq, hrq, hcp]

theorem elemSkew_isSkew_pred {m : Nat} (p q : Fin m) :
    IsSkew (CliffordOdd.elemSkew p q) := by
  intro r c
  rw [elemSkew_eq_units p q c r, elemSkew_eq_units p q r c,
      elemUnit_transpose p q r c, elemUnit_transpose q p r c]
  omega

theorem elemSkew_swap {m : Nat} (p q r c : Fin m) :
    CliffordOdd.elemSkew q p r c = -CliffordOdd.elemSkew p q r c := by
  rw [elemSkew_eq_units q p r c, elemSkew_eq_units p q r c]
  omega

theorem elemSkew_self {m : Nat} (p r c : Fin m) :
    CliffordOdd.elemSkew p p r c = 0 := by
  simp [elemSkew_eq_units]

private theorem eps_flip_id {ε : Int} (hε : ε * ε = 1) (a b : Int) :
    b - ε * a = -(ε * (a - ε * b)) := by
  have h : ε * (a - ε * b) = ε * a - (ε * ε) * b := by
    rw [Int.mul_sub, Int.mul_assoc]
  rw [h, hε, Int.one_mul]
  omega

theorem elemD_isEpsSym {m : Nat} {ε : Int} (hε : ε * ε = 1) (p q : Fin m) :
    IsEpsSym ε (elemD ε p q) := by
  intro r c
  dsimp only [elemD]
  rw [elemUnit_transpose p q r c, elemUnit_transpose q p r c]
  exact eps_flip_id hε (elemUnit p q r c) (elemUnit q p r c)

theorem elemD_swap {m : Nat} {ε : Int} (hε : ε * ε = 1) (p q r c : Fin m) :
    elemD ε q p r c = -(ε * elemD ε p q r c) := by
  rw [← elemD_isEpsSym hε p q r c]
  dsimp only [elemD]
  rw [elemUnit_transpose p q r c, elemUnit_transpose q p r c]

theorem elemD_self {m : Nat} (ε : Int) (p r c : Fin m) :
    elemD ε p p r c = (1 - ε) * elemUnit p p r c := by
  dsimp only [elemD]
  rw [Int.sub_mul, Int.one_mul]

theorem elemD_one_eq_elemSkew {m : Nat} (p q r c : Fin m) :
    elemD 1 p q r c = CliffordOdd.elemSkew p q r c := by
  simp [elemD, elemSkew_eq_units]

theorem elemD_neg_one_eq_elemSym {m : Nat} (p q r c : Fin m) :
    elemD (-1) p q r c = CliffordOdd.elemSym p q r c := by
  dsimp only [elemD, CliffordOdd.elemSym, elemUnit]
  by_cases hrp : r = p <;> by_cases hcq : c = q <;>
    by_cases hrq : r = q <;> by_cases hcp : c = p <;>
    simp [hrp, hcq, hrq, hcp]

namespace CliffordOddStep03
open CliffordOdd

/-- Scalar multiplication on block pairs `X(H, D)`. -/
def blockScale {m : Nat} (k : Int) (x : BlockHD m) : BlockHD m :=
  ⟨matScale k x.H, matScale k x.D⟩

/-- Zero block pair `X(0, 0)`. -/
def blockZero (m : Nat) : BlockHD m :=
  ⟨matZero m, matZero m⟩

/-- Subtraction on block pairs `X(H, D)`. -/
def blockSub {m : Nat} (x y : BlockHD m) : BlockHD m :=
  ⟨matSub x.H y.H, matSub x.D y.D⟩

theorem blockScale_one {m : Nat} (x : BlockHD m) :
    blockScale 1 x = x := by
  cases x with
  | mk H D =>
    dsimp only [blockScale, matScale]
    congr 1 <;> funext r c <;> exact Int.one_mul _

theorem blockScale_mul {m : Nat} (a b : Int) (x : BlockHD m) :
    blockScale a (blockScale b x) = blockScale (a * b) x := by
  cases x with
  | mk H D =>
    dsimp only [blockScale, matScale]
    congr 1 <;> funext r c <;> exact (Int.mul_assoc a b _).symm

/-- `ℤ[1/2]`-Lie closure of `gen` inside `BlockHD m`: closed under generators,
    zero, addition, subtraction, integer scaling, `blockComm ε`, and division by `2`. -/
inductive InDyadicLie {m : Nat} (ε : Int) (gen : BlockHD m → Prop) : BlockHD m → Prop where
  | ofGen {x : BlockHD m} : gen x → InDyadicLie ε gen x
  | zero : InDyadicLie ε gen (blockZero m)
  | add {x y : BlockHD m} :
      InDyadicLie ε gen x → InDyadicLie ε gen y → InDyadicLie ε gen (blockAdd x y)
  | sub {x y : BlockHD m} :
      InDyadicLie ε gen x → InDyadicLie ε gen y → InDyadicLie ε gen (blockSub x y)
  | smul (k : Int) {x : BlockHD m} :
      InDyadicLie ε gen x → InDyadicLie ε gen (blockScale k x)
  | comm {x y : BlockHD m} :
      InDyadicLie ε gen x → InDyadicLie ε gen y → InDyadicLie ε gen (blockComm ε x y)
  | half {x : BlockHD m} :
      InDyadicLie ε gen (blockScale 2 x) → InDyadicLie ε gen x

/-- Negation is derived from integer scaling by `-1`. -/
theorem InDyadicLie.neg {m : Nat} {ε : Int} {gen : BlockHD m → Prop} {x : BlockHD m}
    (hx : InDyadicLie ε gen x) : InDyadicLie ε gen (blockScale (-1) x) :=
  InDyadicLie.smul (-1) hx

/-- Division by any power `2 ^ k` stays inside `InDyadicLie`. -/
theorem InDyadicLie.divPowTwo {m : Nat} {ε : Int} {gen : BlockHD m → Prop} :
    ∀ (k : Nat) {x : BlockHD m},
      InDyadicLie ε gen (blockScale ((2 : Int) ^ k) x) → InDyadicLie ε gen x
  | 0, x, hx => by
      rw [Int.pow_zero, blockScale_one] at hx
      exact hx
  | k + 1, x, hx => by
      apply InDyadicLie.divPowTwo k
      apply InDyadicLie.half
      rw [blockScale_mul, Int.mul_comm (2 : Int) ((2 : Int) ^ k), ← Int.pow_succ]
      exact hx

/-- Monotonicity of `InDyadicLie` with respect to the generating set. -/
theorem InDyadicLie.mono {m : Nat} {ε : Int} {gen₁ gen₂ : BlockHD m → Prop}
    (hsub : ∀ x, gen₁ x → gen₂ x) {x : BlockHD m}
    (hx : InDyadicLie ε gen₁ x) : InDyadicLie ε gen₂ x := by
  induction hx with
  | ofGen h => exact InDyadicLie.ofGen (hsub _ h)
  | zero => exact InDyadicLie.zero
  | add _ _ ih1 ih2 => exact InDyadicLie.add ih1 ih2
  | sub _ _ ih1 ih2 => exact InDyadicLie.sub ih1 ih2
  | smul k _ ih => exact InDyadicLie.smul k ih
  | comm _ _ ih1 ih2 => exact InDyadicLie.comm ih1 ih2
  | half _ ih => exact InDyadicLie.half ih

namespace CliffordOddStep04
open CliffordOdd CliffordOddStep01 CliffordOddStep02 CliffordOddStep03

/-- Finite sum of `BlockHD m` elements over `0, ..., k - 1`. -/
def blockSum {m : Nat} : Nat → (Nat → BlockHD m) → BlockHD m
  | 0, _ => blockZero m
  | k + 1, f => blockAdd (blockSum k f) (f k)

theorem blockSum_mem {m : Nat} {ε : Int} {gen : BlockHD m → Prop} :
    ∀ (k : Nat) (f : Nat → BlockHD m),
      (∀ i, i < k → InDyadicLie ε gen (f i)) →
      InDyadicLie ε gen (blockSum k f)
  | 0, _, _ => InDyadicLie.zero
  | k + 1, f, hf =>
      InDyadicLie.add
        (blockSum_mem k f (fun i hi => hf i (by omega)))
        (hf k (by omega))

theorem blockSum_H {m : Nat} (r c : Fin m) :
    ∀ (k : Nat) (f : Nat → BlockHD m),
      (blockSum k f).H r c = sumFin k (fun i => (f i).H r c)
  | 0, _ => rfl
  | k + 1, f => by
      dsimp only [blockSum, blockAdd, matAdd, sumFin]
      rw [blockSum_H r c k f]

theorem blockSum_D {m : Nat} (r c : Fin m) :
    ∀ (k : Nat) (f : Nat → BlockHD m),
      (blockSum k f).D r c = sumFin k (fun i => (f i).D r c)
  | 0, _ => rfl
  | k + 1, f => by
      dsimp only [blockSum, blockAdd, matAdd, sumFin]
      rw [blockSum_D r c k f]

/-- Every elementary skew rotation `X(elemSkew p q, 0)` lies in `InDyadicLie`
    whenever the strict upper-triangular ones (`p.val < q.val`) do. -/
theorem upper_elemSkew_mem {m : Nat} {ε : Int} {gen : BlockHD m → Prop}
    (hgen : ∀ p q : Fin m, p.val < q.val → InDyadicLie ε gen (upperBlock (CliffordOdd.elemSkew p q)))
    (p q : Fin m) :
    InDyadicLie ε gen (upperBlock (CliffordOdd.elemSkew p q)) := by
  by_cases hlt : p.val < q.val
  · exact hgen p q hlt
  · by_cases heq : p = q
    · subst heq
      have hz : upperBlock (CliffordOdd.elemSkew p p) = blockZero m := by
        dsimp only [upperBlock, blockZero]
        congr 1
        funext r c
        exact elemSkew_self p r c
      rw [hz]
      exact InDyadicLie.zero
    · have hgt : q.val < p.val := by
        have hne : p.val ≠ q.val := fun h => heq (Fin.ext h)
        omega
      have hneg :
          upperBlock (CliffordOdd.elemSkew p q) =
          blockScale (-1) (upperBlock (CliffordOdd.elemSkew q p)) := by
        dsimp only [upperBlock, blockScale]
        congr 1
        funext r c
        dsimp only [matScale]
        rw [elemSkew_swap q p r c, Int.neg_one_mul]
      rw [hneg]
      exact InDyadicLie.neg (hgen q p hgt)

/-- Explicit double sum reproducing `2 • X(H, 0)` from elementary rotations `X(elemSkew p q, 0)`. -/
def upperSkewDoubleSum {m : Nat} (H : Mat m) : BlockHD m :=
  blockSum m (fun p =>
    blockSum m (fun q =>
      if hp : p < m then
        if hq : q < m then
          blockScale (H ⟨p, hp⟩ ⟨q, hq⟩) (upperBlock (CliffordOdd.elemSkew ⟨p, hp⟩ ⟨q, hq⟩))
        else blockZero m
      else blockZero m))

theorem upperSkewDoubleSum_mem {m : Nat} {ε : Int} {gen : BlockHD m → Prop}
    (hgen : ∀ p q : Fin m, p.val < q.val → InDyadicLie ε gen (upperBlock (CliffordOdd.elemSkew p q)))
    (H : Mat m) :
    InDyadicLie ε gen (upperSkewDoubleSum H) := by
  apply blockSum_mem
  intro p hp
  apply blockSum_mem
  intro q hq
  rw [dite_eq_left hp, dite_eq_left hq]
  exact InDyadicLie.smul _ (upper_elemSkew_mem hgen ⟨p, hp⟩ ⟨q, hq⟩)


namespace CliffordOddStep05
open CliffordOdd CliffordOddStep01 CliffordOddStep02 CliffordOddStep03 CliffordOddStep04

theorem sumFin_zero : ∀ (k : Nat), sumFin k (fun _ => (0 : Int)) = 0
  | 0 => rfl
  | k + 1 => by
      dsimp only [sumFin]
      rw [sumFin_zero k]
      omega

theorem sumFin_add : ∀ (k : Nat) (f g : Nat → Int),
    sumFin k (fun i => f i + g i) = sumFin k f + sumFin k g
  | 0, _, _ => rfl
  | k + 1, f, g => by
      dsimp only [sumFin]
      rw [sumFin_add k f g]
      omega

theorem sumFin_delta (a : Int) (target : Nat) :
    ∀ (k : Nat),
      sumFin k (fun i => if i = target then a else 0) =
        if target < k then a else 0
  | 0 => by simp [sumFin]
  | k + 1 => by
      dsimp only [sumFin]
      rw [sumFin_delta a target k]
      by_cases h1 : k = target
      · subst h1
        have hlt1 : ¬(k < k) := by omega
        have hlt2 : k < k + 1 := by omega
        simp [hlt1, hlt2]
      · by_cases h2 : target < k
        · have hlt2 : target < k + 1 := by omega
          simp [h1, h2, hlt2]
        · have hlt2 : ¬(target < k + 1) := by omega
          simp [h1, h2, hlt2]

/-- Inner `q`-sum extracts `H ⟨p, hp⟩ c` when `p = r` and `-H ⟨p, hp⟩ r` when `p = c`. -/
theorem upperSkew_inner_sum {m : Nat} (H : Mat m) (r c : Fin m)
    (p : Nat) (hp : p < m) :
    sumFin m (fun q =>
      if hq : q < m then
        H ⟨p, hp⟩ ⟨q, hq⟩ * CliffordOdd.elemSkew ⟨p, hp⟩ ⟨q, hq⟩ r c
      else 0) =
    (if p = r.val then H r c else 0) - (if p = c.val then H c r else 0) := by
  have hrew :
      (fun q =>
        if hq : q < m then
          H ⟨p, hp⟩ ⟨q, hq⟩ * CliffordOdd.elemSkew ⟨p, hp⟩ ⟨q, hq⟩ r c
        else 0) =
      (fun q =>
        (if q = c.val then (if p = r.val then H r c else 0) else 0) +
        (if q = r.val then -(if p = c.val then H c r else 0) else 0)) := by
    funext q
    by_cases hq : q < m
    · rw [dite_eq_left hq, elemSkew_eq_units, Int.mul_sub]
      have ht1 :
          H ⟨p, hp⟩ ⟨q, hq⟩ * elemUnit ⟨p, hp⟩ ⟨q, hq⟩ r c =
          if q = c.val then (if p = r.val then H r c else 0) else 0 := by
        dsimp only [elemUnit]
        by_cases hqc : q = c.val <;> by_cases hpr : p = r.val
        · have er : (⟨p, hp⟩ : Fin m) = r := Fin.ext hpr
          have ec : (⟨q, hq⟩ : Fin m) = c := Fin.ext hqc
          rw [er, ec]
          simp [hqc, hpr]
        · have hne : r ≠ (⟨p, hp⟩ : Fin m) := fun h => hpr (congrArg Fin.val h).symm
          simp [hqc, hpr, hne]
        · have hne : c ≠ (⟨q, hq⟩ : Fin m) := fun h => hqc (congrArg Fin.val h).symm
          simp [hqc, hne]
        · have hne : r ≠ (⟨p, hp⟩ : Fin m) := fun h => hpr (congrArg Fin.val h).symm
          simp [hqc, hpr, hne]
      have ht2 :
          H ⟨p, hp⟩ ⟨q, hq⟩ * elemUnit ⟨q, hq⟩ ⟨p, hp⟩ r c =
          if q = r.val then (if p = c.val then H c r else 0) else 0 := by
        dsimp only [elemUnit]
        by_cases hqr : q = r.val <;> by_cases hpc : p = c.val
        · have ec : (⟨p, hp⟩ : Fin m) = c := Fin.ext hpc
          have er : (⟨q, hq⟩ : Fin m) = r := Fin.ext hqr
          rw [ec, er]
          simp [hqr, hpc]
        · have hne : c ≠ (⟨p, hp⟩ : Fin m) := fun h => hpc (congrArg Fin.val h).symm
          simp [hqr, hpc, hne]
        · have hne : r ≠ (⟨q, hq⟩ : Fin m) := fun h => hqr (congrArg Fin.val h).symm
          simp [hqr, hne]
        · have hne : c ≠ (⟨p, hp⟩ : Fin m) := fun h => hpc (congrArg Fin.val h).symm
          simp [hqr, hpc, hne]
      rw [ht1, ht2]
      by_cases hqr : q = r.val <;> by_cases hpc : p = c.val <;> simp [hqr, hpc] <;> omega
    · have hnc : q ≠ c.val := fun h => hq (h ▸ c.isLt)
      have hnr : q ≠ r.val := fun h => hq (h ▸ r.isLt)
      rw [dite_eq_right hq]
      simp [hnc, hnr]
  rw [hrew, sumFin_add, sumFin_delta, sumFin_delta, ite_eq_left c.isLt, ite_eq_left r.isLt]
  omega

/-- Every skew-symmetric matrix `H` lies in `InDyadicLie` as `X(H, 0)`
    once the strict upper-triangular elementary rotations `p < q` do. -/
theorem upperBlock_mem_of_isSkew {m : Nat} {ε : Int} {gen : BlockHD m → Prop}
    (hgen : ∀ p q : Fin m, p.val < q.val → InDyadicLie ε gen (upperBlock (CliffordOdd.elemSkew p q)))
    (H : Mat m) (hskew : ∀ r c : Fin m, H c r = -H r c) :
    InDyadicLie ε gen (upperBlock H) := by
  have hsum_mem : InDyadicLie ε gen (upperSkewDoubleSum H) :=
    upperSkewDoubleSum_mem hgen H
  have heq : upperSkewDoubleSum H = blockScale 2 (upperBlock H) := by
    cases hsum : upperSkewDoubleSum H with
    | mk Hsum Dsum =>
      dsimp only [blockScale, upperBlock]
      congr 1
      · funext r c
        have hproj : Hsum r c = (upperSkewDoubleSum H).H r c := by rw [hsum]
        rw [hproj]
        dsimp only [upperSkewDoubleSum, matScale]
        rw [blockSum_H]
        have hcongr :
            sumFin m (fun p =>
              (blockSum m (fun q =>
                if hp : p < m then
                  if hq : q < m then
                    blockScale (H ⟨p, hp⟩ ⟨q, hq⟩) (upperBlock (CliffordOdd.elemSkew ⟨p, hp⟩ ⟨q, hq⟩))
                  else blockZero m
                else blockZero m)).H r c) =
            sumFin m (fun p =>
              (if p = r.val then H r c else 0) + (if p = c.val then -H c r else 0)) := by
          have hstep : ∀ k, k ≤ m →
              sumFin k (fun p =>
                (blockSum m (fun q =>
                  if hp : p < m then
                    if hq : q < m then
                      blockScale (H ⟨p, hp⟩ ⟨q, hq⟩) (upperBlock (CliffordOdd.elemSkew ⟨p, hp⟩ ⟨q, hq⟩))
                    else blockZero m
                  else blockZero m)).H r c) =
              sumFin k (fun p =>
                (if p = r.val then H r c else 0) + (if p = c.val then -H c r else 0)) := by
            intro k hk
            induction k with
            | zero => rfl
            | succ k ih =>
                dsimp only [sumFin]
                rw [ih (by omega)]
                have hk' : k < m := by omega
                rw [blockSum_H]
                have hinner :
                    sumFin m (fun q =>
                      (if hp : k < m then
                        if hq : q < m then
                          blockScale (H ⟨k, hp⟩ ⟨q, hq⟩) (upperBlock (CliffordOdd.elemSkew ⟨k, hp⟩ ⟨q, hq⟩))
                        else blockZero m
                      else blockZero m).H r c) =
                    sumFin m (fun q =>
                      if hq : q < m then
                        H ⟨k, hk'⟩ ⟨q, hq⟩ * CliffordOdd.elemSkew ⟨k, hk'⟩ ⟨q, hq⟩ r c
                      else 0) := by
                  congr 1
                  funext q
                  by_cases hq : q < m <;>
                    simp [hk', hq, blockScale, upperBlock, matScale, blockZero, matZero]
                rw [hinner, upperSkew_inner_sum H r c k hk']
                omega
          exact hstep m (Nat.le_refl m)
        rw [hcongr, sumFin_add, sumFin_delta, sumFin_delta,
            ite_eq_left r.isLt, ite_eq_left c.isLt, hskew r c]
        omega
      · funext r c
        have hproj : Dsum r c = (upperSkewDoubleSum H).D r c := by rw [hsum]
        rw [hproj]
        dsimp only [upperSkewDoubleSum, matScale, matZero]
        rw [blockSum_D]
        have hz : ∀ k,
            sumFin k (fun p =>
              (blockSum m (fun q =>
                if hp : p < m then
                  if hq : q < m then
                    blockScale (H ⟨p, hp⟩ ⟨q, hq⟩) (upperBlock (CliffordOdd.elemSkew ⟨p, hp⟩ ⟨q, hq⟩))
                  else blockZero m
                else blockZero m)).D r c) = 0 := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih =>
              dsimp only [sumFin]
              rw [ih, blockSum_D]
              have hz2 : ∀ j,
                  sumFin j (fun q =>
                    (if hp : k < m then
                      if hq : q < m then
                        blockScale (H ⟨k, hp⟩ ⟨q, hq⟩) (upperBlock (CliffordOdd.elemSkew ⟨k, hp⟩ ⟨q, hq⟩))
                      else blockZero m
                    else blockZero m).D r c) = 0 := by
                intro j
                induction j with
                | zero => rfl
                | succ j ih2 =>
                    dsimp only [sumFin]
                    rw [ih2]
                    by_cases hk : k < m <;> by_cases hj : j < m <;>
                      simp [hk, hj, blockScale, upperBlock, matScale, blockZero, matZero]
              rw [hz2 m]
              omega
        rw [hz m]
        omega
  rw [heq] at hsum_mem
  exact InDyadicLie.half hsum_mem

namespace CliffordOddStep06
open CliffordOdd CliffordOddStep01 CliffordOddStep02 CliffordOddStep03 CliffordOddStep04 CliffordOddStep05

private theorem sumFin_congr6 :
    ∀ (k : Nat) (f g : Nat → Int),
      (∀ i, i < k → f i = g i) → sumFin k f = sumFin k g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
      dsimp only [sumFin]
      rw [sumFin_congr6 k f g (fun i hi => h i (by omega)), h k (by omega)]

private theorem sumFin_sub6 :
    ∀ (k : Nat) (f g : Nat → Int),
      sumFin k (fun i => f i - g i) = sumFin k f - sumFin k g
  | 0, _, _ => rfl
  | k + 1, f, g => by
      dsimp only [sumFin]
      rw [sumFin_sub6 k f g]
      omega

private theorem sumFin_mul_left6 (c : Int) :
    ∀ (k : Nat) (f : Nat → Int),
      c * sumFin k f = sumFin k (fun i => c * f i)
  | 0, _ => by simp [sumFin]
  | k + 1, f => by
      dsimp only [sumFin]
      rw [← sumFin_mul_left6 c k f]
      exact Int.mul_add _ _ _

theorem elemUnit_eq_ite {m : Nat} (a b r c : Fin m) :
    elemUnit a b r c = if r = a ∧ c = b then 1 else 0 := by
  dsimp only [elemUnit]
  by_cases hra : r = a <;> by_cases hcb : c = b <;> simp [hra, hcb]

theorem matMul_elemUnit {m : Nat} (a b c d r col : Fin m) :
    matMul (elemUnit a b) (elemUnit c d) r col =
      if b = c then elemUnit a d r col else 0 := by
  unfold matMul
  have hrew :
      sumFin m (fun k => if hk : k < m then elemUnit a b r ⟨k, hk⟩ * elemUnit c d ⟨k, hk⟩ col else 0) =
      sumFin m (fun k => if k = b.val then (if r = a ∧ b = c ∧ col = d then (1 : Int) else 0) else 0) := by
    apply sumFin_congr6
    intro k hk
    rw [dite_eq_left hk]
    by_cases hkb : k = b.val
    · have ek : (⟨k, hk⟩ : Fin m) = b := Fin.ext hkb
      rw [ek]
      by_cases hra : r = a <;> by_cases hbc : b = c <;> by_cases hcd : col = d <;>
        simp [hkb, hra, hbc, hcd, elemUnit_eq_ite]
    · have hne : (⟨k, hk⟩ : Fin m) ≠ b := fun h => hkb (congrArg Fin.val h)
      simp [hkb, hne, elemUnit_eq_ite]
  rw [hrew, sumFin_delta, ite_eq_left b.isLt]
  by_cases hra : r = a <;> by_cases hbc : b = c <;> by_cases hcd : col = d <;>
    simp [hra, hbc, hcd, elemUnit_eq_ite]

private theorem matMul_sub_left6 {m : Nat} (A B C : Mat m) (r c : Fin m) :
    matMul (fun i j => A i j - B i j) C r c = matMul A C r c - matMul B C r c := by
  unfold matMul
  rw [← sumFin_sub6]
  apply sumFin_congr6
  intro k hk
  rw [dite_eq_left hk, dite_eq_left hk, dite_eq_left hk]
  exact Int.sub_mul _ _ _

private theorem matMul_sub_right6 {m : Nat} (A B C : Mat m) (r c : Fin m) :
    matMul A (fun i j => B i j - C i j) r c = matMul A B r c - matMul A C r c := by
  unfold matMul
  rw [← sumFin_sub6]
  apply sumFin_congr6
  intro k hk
  rw [dite_eq_left hk, dite_eq_left hk, dite_eq_left hk]
  exact Int.mul_sub _ _ _

private theorem matMul_scale_left6 {m : Nat} (ε : Int) (A B : Mat m) (r c : Fin m) :
    matMul (fun i j => ε * A i j) B r c = ε * matMul A B r c := by
  unfold matMul
  rw [sumFin_mul_left6]
  apply sumFin_congr6
  intro k hk
  rw [dite_eq_left hk, dite_eq_left hk, Int.mul_assoc]

private theorem matMul_scale_right6 {m : Nat} (ε : Int) (A B : Mat m) (r c : Fin m) :
    matMul A (fun i j => ε * B i j) r c = ε * matMul A B r c := by
  unfold matMul
  rw [sumFin_mul_left6]
  apply sumFin_congr6
  intro k hk
  rw [dite_eq_left hk, dite_eq_left hk, ← Int.mul_assoc,
      Int.mul_comm (A r ⟨k, hk⟩) ε, Int.mul_assoc]

theorem matComm_elemSkew_elemD_left {m : Nat} (ε : Int)
    {s p q : Fin m} (hsp : s ≠ p) (hsq : s ≠ q) (hpq : p ≠ q) (r c : Fin m) :
    matComm (CliffordOdd.elemSkew s p) (elemD ε p q) r c = elemD ε s q r c := by
  have hskew_fun : CliffordOdd.elemSkew s p = fun i j => elemUnit s p i j - elemUnit p s i j := by
    funext i j
    exact elemSkew_eq_units s p i j
  have hD_fun : elemD ε p q = fun i j => elemUnit p q i j - ε * elemUnit q p i j := rfl
  unfold matComm matSub
  rw [hskew_fun, hD_fun,
      matMul_sub_left6, matMul_sub_right6, matMul_sub_right6,
      matMul_sub_left6, matMul_sub_right6, matMul_sub_right6,
      matMul_scale_right6, matMul_scale_right6,
      matMul_scale_left6, matMul_scale_left6]
  simp only [matMul_elemUnit, hsp, hsp.symm, hsq, hsq.symm, hpq, hpq.symm, ↓reduceIte]
  dsimp only [elemD]
  omega

theorem lower_elemD_shift_left {m : Nat} {ε : Int} {gen : BlockHD m → Prop}
    (hskew : ∀ a b : Fin m, a.val < b.val → InDyadicLie ε gen (upperBlock (CliffordOdd.elemSkew a b)))
    {s p q : Fin m} (hsp : s ≠ p) (hsq : s ≠ q) (hpq : p ≠ q)
    (hpqMem : InDyadicLie ε gen (lowerBlock (elemD ε p q))) :
    InDyadicLie ε gen (lowerBlock (elemD ε s q)) := by
  have heq :
      blockComm ε (upperBlock (CliffordOdd.elemSkew s p)) (lowerBlock (elemD ε p q)) =
      lowerBlock (elemD ε s q) := by
    rw [blockComm_upper_lower]
    congr 1
    funext r c
    exact matComm_elemSkew_elemD_left ε hsp hsq hpq r c
  rw [← heq]
  exact InDyadicLie.comm (upper_elemSkew_mem hskew s p) hpqMem

namespace CliffordOddStep07
open CliffordOdd CliffordOddStep01 CliffordOddStep02 CliffordOddStep03 CliffordOddStep04 CliffordOddStep05 CliffordOddStep06

theorem lower_elemD_swap {m : Nat} {ε : Int} {gen : BlockHD m → Prop}
    (hε : ε = 1 ∨ ε = -1) {p q : Fin m}
    (hpqMem : InDyadicLie ε gen (lowerBlock (elemD ε p q))) :
    InDyadicLie ε gen (lowerBlock (elemD ε q p)) := by
  have heq :
      lowerBlock (elemD ε q p) = blockScale (-ε) (lowerBlock (elemD ε p q)) := by
    dsimp only [lowerBlock, blockScale]
    congr 1
    · funext r c
      simp [matScale, matZero]
    · funext r c
      dsimp only [matScale]
      rw [elemD_swap (eps_sq_eq_one_of_unit hε) p q r c, ← Int.neg_mul]
  rw [heq]
  exact InDyadicLie.smul (-ε) hpqMem

theorem lower_elemD_shift_right {m : Nat} {ε : Int} {gen : BlockHD m → Prop}
    (hε : ε = 1 ∨ ε = -1)
    (hskew : ∀ a b : Fin m, a.val < b.val → InDyadicLie ε gen (upperBlock (CliffordOdd.elemSkew a b)))
    {p q t : Fin m} (htq : t ≠ q) (htp : t ≠ p) (hpq : p ≠ q)
    (hpqMem : InDyadicLie ε gen (lowerBlock (elemD ε p q))) :
    InDyadicLie ε gen (lowerBlock (elemD ε p t)) :=
  lower_elemD_swap hε (lower_elemD_shift_left hskew htq htp hpq.symm (lower_elemD_swap hε hpqMem))

/-- From one seed `X(0, elemD ε v w)` (`v ≠ w`) and all elementary rotations `X(F(a, b), 0)`,
    every off-diagonal `X(0, elemD ε p q)` (`p ≠ q`) lies in `InDyadicLie`. -/
theorem lower_elemD_all {m : Nat} {ε : Int} {gen : BlockHD m → Prop}
    (hε : ε = 1 ∨ ε = -1)
    (hskew : ∀ a b : Fin m, a.val < b.val → InDyadicLie ε gen (upperBlock (CliffordOdd.elemSkew a b)))
    {v w : Fin m} (hvw : v ≠ w)
    (hseed : InDyadicLie ε gen (lowerBlock (elemD ε v w)))
    {p q : Fin m} (hpq : p ≠ q) :
    InDyadicLie ε gen (lowerBlock (elemD ε p q)) := by
  by_cases hpw : p = w
  · subst p
    have h1 : InDyadicLie ε gen (lowerBlock (elemD ε w v)) := lower_elemD_swap hε hseed
    by_cases hqv : q = v
    · subst q; exact h1
    · exact lower_elemD_shift_right hε hskew hqv hpq.symm hvw.symm h1
  · have h1 : InDyadicLie ε gen (lowerBlock (elemD ε p w)) := by
      by_cases hpv : p = v
      · subst p; exact hseed
      · exact lower_elemD_shift_left hskew hpv hpw hvw hseed
    by_cases hqw : q = w
    · subst q; exact h1
    · exact lower_elemD_shift_right hε hskew hqw hpq.symm hpw h1

namespace CliffordOddStep08
open CliffordOdd CliffordOddStep01 CliffordOddStep02 CliffordOddStep03
  CliffordOddStep04 CliffordOddStep05 CliffordOddStep06 CliffordOddStep07

theorem elemDiagDiff_self {m : Nat} (s r c : Fin m) :
    elemDiagDiff s s r c = 0 := by
  dsimp only [elemDiagDiff]
  omega

/-- For `ε = -1`, every traceless diagonal block `X(0, e_s e_sᵀ - e_t e_tᵀ)`
    lies in `InDyadicLie` via `[F(s, t), S(s, t)] = 2 (e_s e_sᵀ - e_t e_tᵀ)`. -/
theorem lower_elemDiagDiff_mem {m : Nat} {gen : BlockHD m → Prop}
    (hskew : ∀ a b : Fin m, a.val < b.val →
      InDyadicLie (-1) gen (upperBlock (CliffordOdd.elemSkew a b)))
    {v w : Fin m} (hvw : v ≠ w)
    (hseed : InDyadicLie (-1) gen (lowerBlock (elemD (-1) v w)))
    (s t : Fin m) :
    InDyadicLie (-1) gen (lowerBlock (elemDiagDiff s t)) := by
  by_cases hst : s = t
  · subst hst
    have hz : lowerBlock (elemDiagDiff s s) = blockZero m := by
      dsimp only [lowerBlock, blockZero]
      congr 1
      funext r c
      exact elemDiagDiff_self s r c
    rw [hz]
    exact InDyadicLie.zero
  · apply InDyadicLie.half
    have hsym : lowerBlock (elemSym s t) = lowerBlock (elemD (-1) s t) := by
      dsimp only [lowerBlock]
      congr 1
      funext r c
      exact (elemD_neg_one_eq_elemSym s t r c).symm
    have hcomm :
        blockComm (-1) (upperBlock (CliffordOdd.elemSkew s t)) (lowerBlock (elemD (-1) s t)) =
        blockScale 2 (lowerBlock (elemDiagDiff s t)) := by
      rw [← hsym, blockComm_upper_lower]
      dsimp only [lowerBlock, blockScale]
      congr 1
      funext r c
      dsimp only [matScale]
      exact comm_elemSkew_elemSym hst r c
    rw [← hcomm]
    exact InDyadicLie.comm
      (upper_elemSkew_mem hskew s t)
      (lower_elemD_all (Or.inr rfl) hskew hvw hseed hst)

namespace CliffordOddStep09
open CliffordOdd

/-- Number of free parameters in an `m × m` skew-symmetric matrix: `m * (m - 1) / 2`. -/
def skewParamCount (m : Nat) : Nat :=
  m * (m - 1) / 2

/-- Number of free parameters in an `m × m` symmetric matrix: `m * (m + 1) / 2`. -/
def symParamCount (m : Nat) : Nat :=
  m * (m + 1) / 2

theorem even_mul_succ : ∀ k : Nat, 2 ∣ k * (k + 1)
  | 0 => ⟨0, rfl⟩
  | k + 1 => by
      rcases even_mul_succ k with ⟨t, ht⟩
      refine ⟨t + (k + 1), ?_⟩
      have h1 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by
        calc
          (k + 1) * ((k + 1) + 1)
              = (k + 1) * (k + 1) + (k + 1) * 1 := Nat.mul_add (k + 1) (k + 1) 1
          _ = (k * (k + 1) + 1 * (k + 1)) + (k + 1) := by
                rw [Nat.add_mul k 1 (k + 1), Nat.mul_one]
          _ = k * (k + 1) + 2 * (k + 1) := by
                rw [Nat.one_mul]
                omega
      rw [h1, ht]
      omega

theorem even_mul_pred (m : Nat) : 2 ∣ m * (m - 1) := by
  cases m with
  | zero => exact ⟨0, rfl⟩
  | succ k =>
      rw [Nat.add_sub_cancel, Nat.mul_comm]
      exact even_mul_succ k

/-- Total dimension for `ε = 1` (`so(m) ⊕ so(m)`): `skew + skew = m * (m - 1)`. -/
theorem dim_eps_one_eq (m : Nat) :
    skewParamCount m + skewParamCount m = m * (m - 1) := by
  rcases even_mul_pred m with ⟨t, ht⟩
  dsimp only [skewParamCount]
  rw [ht]
  omega

/-- Total dimension for `ε = -1` (`su(m)`, `m ≥ 1`): `skew + (sym - 1) = m * m - 1`. -/
theorem dim_eps_neg_one_eq {m : Nat} (hm : 1 ≤ m) :
    skewParamCount m + (symParamCount m - 1) = m * m - 1 := by
  rcases even_mul_pred m with ⟨a, ha⟩
  rcases even_mul_succ m with ⟨b, hb⟩
  have hsum : m * (m - 1) + m * (m + 1) = 2 * (m * m) := by
    cases m with
    | zero => omega
    | succ k =>
        simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
        omega
  have hab : a + b = m * m := by omega
  have hbpos : 1 ≤ b := by
    have h2 : 2 ≤ m * (m + 1) := Nat.mul_le_mul hm (Nat.succ_le_succ hm)
    omega
  dsimp only [skewParamCount, symParamCount]
  rw [ha, hb]
  omega

namespace CliffordOddStep10
open CliffordOdd

/-- Sign `(-1)^k ∈ {1, -1}`. -/
def negOnePow (k : Nat) : Int :=
  if k % 2 = 0 then 1 else -1

theorem negOnePow_sq (k : Nat) : negOnePow k * negOnePow k = 1 := by
  dsimp only [negOnePow]
  by_cases h : k % 2 = 0 <;> simp [h]

theorem negOnePow_add (a b : Nat) :
    negOnePow (a + b) = negOnePow a * negOnePow b := by
  dsimp only [negOnePow]
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · have hab : (a + b) % 2 = 0 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 ≠ 0 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 ≠ 0 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 = 0 := by omega
    simp [ha, hb, hab]

/-- Number of set bits in `mask` at indices strictly below `bound`. -/
def countBelow (mask : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => countBelow mask k + (if mask.testBit k then 1 else 0)

/-- Sign of left Clifford multiplication `e_j * e_mask` (with `e_j^2 = 1`). -/
def cliffordLeftSign (j mask : Nat) : Int :=
  negOnePow (countBelow mask j)

/-- Sign of right Clifford multiplication `e_mask * e_j` (with `e_j^2 = 1`). -/
def cliffordRightSign (n j mask : Nat) : Int :=
  negOnePow (countBelow mask n - countBelow mask (j + 1))

theorem cliffordLeftSign_sq (j mask : Nat) :
    cliffordLeftSign j mask * cliffordLeftSign j mask = 1 :=
  negOnePow_sq (countBelow mask j)

theorem cliffordRightSign_sq (n j mask : Nat) :
    cliffordRightSign n j mask * cliffordRightSign n j mask = 1 :=
  negOnePow_sq (countBelow mask n - countBelow mask (j + 1))

/-- Retained non-empty proper word mask inside `{0, …, n - 1}`. -/
def isRetainedWord (n mask : Nat) : Bool :=
  decide (0 < mask) && decide (mask < 2 ^ n - 1)

namespace CliffordOddStep11
open CliffordOdd CliffordOddStep01 CliffordOddStep02 CliffordOddStep03
  CliffordOddStep04 CliffordOddStep05 CliffordOddStep06 CliffordOddStep07
  CliffordOddStep08 CliffordOddStep09 CliffordOddStep10

/-- Words spanning the base subspace `V` (`∅ ≠ I ⊆ {0, …, n - 2}`). -/
def isBaseVWord (n mask : Nat) : Bool :=
  decide (0 < mask) && decide (mask < 2 ^ (n - 1))

theorem baseV_is_retained {n mask : Nat} (hn : 2 ≤ n)
    (h : isBaseVWord n mask = true) : isRetainedWord n mask = true := by
  simp only [isBaseVWord, isRetainedWord, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  have hpow : 2 ^ (n - 1) ≤ 2 ^ n - 1 := by
    have h1 : 2 ^ n = 2 ^ (n - 1) * 2 := by
      cases n with
      | zero => omega
      | succ k => rfl
    have h2 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
    omega
  exact ⟨h.1, by omega⟩

/-- Seed triple `u = {0}`, `v = {0, …, n - 2} \ {0}`, `w = {0, …, n - 2}` inside `V`:
    already distinct for every `n ≥ 3`. -/
def seedW (n : Nat) : Nat := 2 ^ (n - 1) - 1
def seedU : Nat := 1
def seedV (n : Nat) : Nat := seedW n - 1

theorem seedV_ne_seedW {n : Nat} (hn : 3 ≤ n) : seedV n ≠ seedW n := by
  have h4 : 4 ≤ 2 ^ (n - 1) := by
    have hsub : 2 ≤ n - 1 := by omega
    calc
      4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) hsub
  dsimp only [seedV, seedW]
  omega

/-- Combined generation and dimension summary for odd `n ≥ 3`. -/
theorem odd_full_generation_summary {n : Nat} {ε : Int}
    (hε : ε = 1 ∨ ε = -1)
    {gen : BlockHD (pairCount n) → Prop}
    (hskew : ∀ a b : Fin (pairCount n), a.val < b.val →
      InDyadicLie ε gen (upperBlock (CliffordOdd.elemSkew a b)))
    {v w : Fin (pairCount n)} (hvw : v ≠ w)
    (hseed : InDyadicLie ε gen (lowerBlock (elemD ε v w))) :
    (∀ H : Mat (pairCount n), (∀ r c, H c r = -H r c) →
      InDyadicLie ε gen (upperBlock H)) ∧
    (∀ p q : Fin (pairCount n), p ≠ q →
      InDyadicLie ε gen (lowerBlock (elemD ε p q))) ∧
    (ε = 1 →
      skewParamCount (pairCount n) + skewParamCount (pairCount n) =
        pairCount n * (pairCount n - 1)) :=
  ⟨fun H hH => upperBlock_mem_of_isSkew hskew H hH,
   fun _ _ hpq => lower_elemD_all hε hskew hvw hseed hpq,
   fun _ => dim_eps_one_eq (pairCount n)⟩

namespace CliffordOddStep12
open CliffordOdd CliffordOddStep01 CliffordOddStep02 CliffordOddStep03
  CliffordOddStep04 CliffordOddStep05 CliffordOddStep06 CliffordOddStep07
  CliffordOddStep08 CliffordOddStep09 CliffordOddStep10

/-- Complete generation and dimension summary covering both odd parity classes:
    `ε = 1` (`so(m) ⊕ so(m)`) and `ε = -1` (`su(m)`, `1 ≤ m`). -/
theorem odd_full_generation_summary_both {n : Nat} {ε : Int}
    (hε : ε = 1 ∨ ε = -1)
    {gen : BlockHD (pairCount n) → Prop}
    (hskew : ∀ a b : Fin (pairCount n), a.val < b.val →
      InDyadicLie ε gen (upperBlock (CliffordOdd.elemSkew a b)))
    {v w : Fin (pairCount n)} (hvw : v ≠ w)
    (hseed : InDyadicLie ε gen (lowerBlock (elemD ε v w))) :
    (∀ H : Mat (pairCount n), (∀ r c, H c r = -H r c) →
      InDyadicLie ε gen (upperBlock H)) ∧
    (∀ p q : Fin (pairCount n), p ≠ q →
      InDyadicLie ε gen (lowerBlock (elemD ε p q))) ∧
    (ε = 1 →
      skewParamCount (pairCount n) + skewParamCount (pairCount n) =
        pairCount n * (pairCount n - 1)) ∧
    (ε = -1 →
      (∀ s t : Fin (pairCount n),
        InDyadicLie ε gen (lowerBlock (elemDiagDiff s t))) ∧
      (1 ≤ pairCount n →
        skewParamCount (pairCount n) + (symParamCount (pairCount n) - 1) =
          pairCount n * pairCount n - 1)) :=
  ⟨fun H hH => upperBlock_mem_of_isSkew hskew H hH,
   fun _ _ hpq => lower_elemD_all hε hskew hvw hseed hpq,
   fun _ => dim_eps_one_eq (pairCount n),
   fun hneg => by
     subst hneg
     exact ⟨fun s t => lower_elemDiagDiff_mem hskew hvw hseed s t,
            fun hm => dim_eps_neg_one_eq hm⟩⟩

#print axioms odd_full_generation_summary_both

end CliffordOddStep12

end CliffordOddStep11
end CliffordOddStep10
end CliffordOddStep09
end CliffordOddStep08
end CliffordOddStep07
end CliffordOddStep06
end CliffordOddStep05
end CliffordOddStep04
end CliffordOddStep03
end CliffordOddStep02
end CliffordOddStep01
end CliffordOdd

namespace CliffordOddStep13
open CliffordOdd
open CliffordOdd.CliffordOddStep01
open CliffordOdd.CliffordOddStep01.CliffordOddStep02
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06.CliffordOddStep07

/-- Any block pair decomposes as `X(H, D) = X(H, 0) + X(0, D)`. -/
theorem block_eq_add_upper_lower {m : Nat} (x : BlockHD m) :
    x = blockAdd (upperBlock x.H) (lowerBlock x.D) := by
  cases x with
  | mk H D =>
    dsimp only [blockAdd, upperBlock, lowerBlock]
    congr 1 <;> funext r c <;> simp [matAdd, matZero]

/-- Double sum reproducing `2 • X(0, D)` from `X(0, elemD 1 p q)` when `ε = 1`. -/
def lowerSkewDoubleSum {m : Nat} (D : Mat m) : BlockHD m :=
  blockSum m (fun p =>
    blockSum m (fun q =>
      if hp : p < m then
        if hq : q < m then
          blockScale (D ⟨p, hp⟩ ⟨q, hq⟩) (lowerBlock (elemD 1 ⟨p, hp⟩ ⟨q, hq⟩))
        else blockZero m
      else blockZero m))

theorem lowerSkewDoubleSum_mem {m : Nat} {gen : BlockHD m → Prop}
    (hskew : ∀ a b : Fin m, a.val < b.val →
      InDyadicLie 1 gen (upperBlock (CliffordOdd.elemSkew a b)))
    {v w : Fin m} (hvw : v ≠ w)
    (hseed : InDyadicLie 1 gen (lowerBlock (elemD 1 v w)))
    (D : Mat m) :
    InDyadicLie 1 gen (lowerSkewDoubleSum D) := by
  apply blockSum_mem
  intro p hp
  apply blockSum_mem
  intro q hq
  rw [dite_eq_left hp, dite_eq_left hq]
  by_cases hpq : (⟨p, hp⟩ : Fin m) = ⟨q, hq⟩
  · have hz : lowerBlock (elemD 1 ⟨p, hp⟩ ⟨q, hq⟩) = blockZero m := by
      rw [hpq]
      dsimp only [lowerBlock, blockZero]
      congr 1
      funext r c
      simp [elemD_self, matZero]
    rw [hz]
    exact InDyadicLie.smul _ InDyadicLie.zero
  · exact InDyadicLie.smul _ (lower_elemD_all (Or.inl rfl) hskew hvw hseed hpq)

end CliffordOddStep13
namespace CliffordOddStep14
open CliffordOdd
open CliffordOdd.CliffordOddStep01
open CliffordOdd.CliffordOddStep01.CliffordOddStep02
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06.CliffordOddStep07
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06.CliffordOddStep07.CliffordOddStep08
open CliffordOddStep13

/-- For `ε = 1`, every skew-symmetric `D` lies in `InDyadicLie` as `X(0, D)`. -/
theorem lowerBlock_mem_eps_one {m : Nat} {gen : BlockHD m → Prop}
    (hskew : ∀ a b : Fin m, a.val < b.val →
      InDyadicLie 1 gen (upperBlock (CliffordOdd.elemSkew a b)))
    {v w : Fin m} (hvw : v ≠ w)
    (hseed : InDyadicLie 1 gen (lowerBlock (elemD 1 v w)))
    (D : Mat m) (hD : ∀ r c : Fin m, D c r = -D r c) :
    InDyadicLie 1 gen (lowerBlock D) := by
  have hsum_mem : InDyadicLie 1 gen (lowerSkewDoubleSum D) :=
    lowerSkewDoubleSum_mem hskew hvw hseed D
  have heq : lowerSkewDoubleSum D = blockScale 2 (lowerBlock D) := by
    cases hsum : lowerSkewDoubleSum D with
    | mk Hsum Dsum =>
      dsimp only [blockScale, lowerBlock]
      congr 1
      · funext r c
        have hproj : Hsum r c = (lowerSkewDoubleSum D).H r c := by rw [hsum]
        rw [hproj]
        dsimp only [lowerSkewDoubleSum, matScale, matZero]
        rw [blockSum_H]
        have hz : ∀ k,
            sumFin k (fun p =>
              (blockSum m (fun q =>
                if hp : p < m then
                  if hq : q < m then
                    blockScale (D ⟨p, hp⟩ ⟨q, hq⟩) (lowerBlock (elemD 1 ⟨p, hp⟩ ⟨q, hq⟩))
                  else blockZero m
                else blockZero m)).H r c) = 0 := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih =>
              dsimp only [sumFin]
              rw [ih, blockSum_H]
              have hz2 : ∀ j,
                  sumFin j (fun q =>
                    (if hp : k < m then
                      if hq : q < m then
                        blockScale (D ⟨k, hp⟩ ⟨q, hq⟩) (lowerBlock (elemD 1 ⟨k, hp⟩ ⟨q, hq⟩))
                      else blockZero m
                    else blockZero m).H r c) = 0 := by
                intro j
                induction j with
                | zero => rfl
                | succ j ih2 =>
                    dsimp only [sumFin]
                    rw [ih2]
                    by_cases hk : k < m
                    · by_cases hj : j < m
                      · simp [hk, hj, blockScale, lowerBlock, matScale, matZero]
                      · simp [hk, hj, blockZero, matZero]
                    · simp [hk, blockZero, matZero]
              rw [hz2 m]
              omega
        rw [hz m]
        omega
      · funext r c
        have hproj : Dsum r c = (lowerSkewDoubleSum D).D r c := by rw [hsum]
        rw [hproj]
        dsimp only [lowerSkewDoubleSum, matScale]
        rw [blockSum_D]
        have hcongr :
            sumFin m (fun p =>
              (blockSum m (fun q =>
                if hp : p < m then
                  if hq : q < m then
                    blockScale (D ⟨p, hp⟩ ⟨q, hq⟩) (lowerBlock (elemD 1 ⟨p, hp⟩ ⟨q, hq⟩))
                  else blockZero m
                else blockZero m)).D r c) =
            sumFin m (fun p =>
              (if p = r.val then D r c else 0) + (if p = c.val then -D c r else 0)) := by
          have hstep : ∀ k, k ≤ m →
              sumFin k (fun p =>
                (blockSum m (fun q =>
                  if hp : p < m then
                    if hq : q < m then
                      blockScale (D ⟨p, hp⟩ ⟨q, hq⟩) (lowerBlock (elemD 1 ⟨p, hp⟩ ⟨q, hq⟩))
                    else blockZero m
                  else blockZero m)).D r c) =
              sumFin k (fun p =>
                (if p = r.val then D r c else 0) + (if p = c.val then -D c r else 0)) := by
            intro k hk
            induction k with
            | zero => rfl
            | succ k ih =>
                dsimp only [sumFin]
                rw [ih (by omega)]
                have hk' : k < m := by omega
                rw [blockSum_D]
                have hinner :
                    sumFin m (fun q =>
                      (if hp : k < m then
                        if hq : q < m then
                          blockScale (D ⟨k, hp⟩ ⟨q, hq⟩) (lowerBlock (elemD 1 ⟨k, hp⟩ ⟨q, hq⟩))
                        else blockZero m
                      else blockZero m).D r c) =
                    sumFin m (fun q =>
                      if hq : q < m then
                        D ⟨k, hk'⟩ ⟨q, hq⟩ * CliffordOdd.elemSkew ⟨k, hk'⟩ ⟨q, hq⟩ r c
                      else 0) := by
                  congr 1
                  funext q
                  by_cases hq : q < m
                  · simp [hk', hq, blockScale, lowerBlock, matScale, elemD_one_eq_elemSkew]
                  · simp [hk', hq, blockZero, matZero]
                rw [hinner, upperSkew_inner_sum D r c k hk']
                omega
          exact hstep m (Nat.le_refl m)
        rw [hcongr, CliffordOdd.sumFin_add, sumFin_delta, sumFin_delta,
            ite_eq_left r.isLt, ite_eq_left c.isLt, hD r c]
        omega
  rw [heq] at hsum_mem
  exact InDyadicLie.half hsum_mem

/-- Every `x = (H, D)` with skew `H` and skew `D` lies in `InDyadicLie 1 gen`. -/
theorem block_mem_eps_one {m : Nat} {gen : BlockHD m → Prop}
    (hskew : ∀ a b : Fin m, a.val < b.val →
      InDyadicLie 1 gen (upperBlock (CliffordOdd.elemSkew a b)))
    {v w : Fin m} (hvw : v ≠ w)
    (hseed : InDyadicLie 1 gen (lowerBlock (elemD 1 v w)))
    (x : BlockHD m)
    (hH : ∀ r c : Fin m, x.H c r = -x.H r c)
    (hD : ∀ r c : Fin m, x.D c r = -x.D r c) :
    InDyadicLie 1 gen x := by
  rw [block_eq_add_upper_lower x]
  exact InDyadicLie.add
    (upperBlock_mem_of_isSkew hskew x.H hH)
    (lowerBlock_mem_eps_one hskew hvw hseed x.D hD)

/-- Any traceless diagonal matrix `diag(d)` decomposes as `∑_s d_s (e_s e_sᵀ - e_ref e_refᵀ)`. -/
def diagDiffSum {m : Nat} (ref : Fin m) (D : Mat m) : BlockHD m :=
  blockSum m (fun s =>
    if hs : s < m then
      blockScale (D ⟨s, hs⟩ ⟨s, hs⟩) (lowerBlock (elemDiagDiff ⟨s, hs⟩ ref))
    else blockZero m)

theorem diagDiffSum_mem {m : Nat} {gen : BlockHD m → Prop}
    (hskew : ∀ a b : Fin m, a.val < b.val →
      InDyadicLie (-1) gen (upperBlock (CliffordOdd.elemSkew a b)))
    {v w : Fin m} (hvw : v ≠ w)
    (hseed : InDyadicLie (-1) gen (lowerBlock (elemD (-1) v w)))
    (ref : Fin m) (D : Mat m) :
    InDyadicLie (-1) gen (diagDiffSum ref D) := by
  apply blockSum_mem
  intro s hs
  rw [dite_eq_left hs]
  exact InDyadicLie.smul _ (lower_elemDiagDiff_mem hskew hvw hseed ⟨s, hs⟩ ref)

end CliffordOddStep14
namespace CliffordOddStep15
open CliffordOdd
open CliffordOdd.CliffordOddStep01
open CliffordOdd.CliffordOddStep01.CliffordOddStep02
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06.CliffordOddStep07
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06.CliffordOddStep07.CliffordOddStep08
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06.CliffordOddStep07.CliffordOddStep08.CliffordOddStep09
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06.CliffordOddStep07.CliffordOddStep08.CliffordOddStep09.CliffordOddStep10

/-- Toggle bit `j` of a word mask. -/
def flipBit (j mask : Nat) : Nat :=
  mask ^^^ (1 <<< j)

theorem testBit_flipBit (j mask k : Nat) :
    (flipBit j mask).testBit k =
      if k = j then !mask.testBit k else mask.testBit k := by
  dsimp only [flipBit]
  rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
  by_cases h : k = j
  · subst h
    simp only [decide_true, ite_eq_left rfl]
    cases mask.testBit k <;> rfl
  · have hne : j ≠ k := fun heq => h heq.symm
    simp [h, hne]

theorem flipBit_involutive (j mask : Nat) :
    flipBit j (flipBit j mask) = mask := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_flipBit, testBit_flipBit]
  by_cases h : k = j <;> simp [h]

theorem countBelow_flipBit_le {j mask : Nat} :
    ∀ bound : Nat, bound ≤ j → countBelow (flipBit j mask) bound = countBelow mask bound
  | 0, _ => rfl
  | k + 1, hle => by
      dsimp only [countBelow]
      rw [countBelow_flipBit_le k (by omega), testBit_flipBit]
      have hne : k ≠ j := by omega
      simp [hne]

theorem cliffordLeftSign_flipBit (j mask : Nat) :
    cliffordLeftSign j (flipBit j mask) = cliffordLeftSign j mask := by
  dsimp only [cliffordLeftSign]
  rw [countBelow_flipBit_le j (Nat.le_refl j)]

theorem countBelow_flipBit_gt {j mask : Nat} :
    ∀ bound : Nat, j + 1 ≤ bound →
      countBelow (flipBit j mask) bound + (if mask.testBit j then 1 else 0) =
      countBelow mask bound + (if !mask.testBit j then 1 else 0)
  | 0, hle => by omega
  | k + 1, hle => by
      dsimp only [countBelow]
      by_cases hkj : k = j
      · subst hkj
        rw [countBelow_flipBit_le k (Nat.le_refl k), testBit_flipBit]
        simp only [↓reduceIte]
        cases mask.testBit k <;> omega
      · have ih := countBelow_flipBit_gt (j := j) (mask := mask) k (by omega)
        rw [testBit_flipBit]
        simp only [hkj, ↓reduceIte]
        omega

theorem cliffordRightSign_flipBit {n j mask : Nat} (hj : j + 1 ≤ n) :
    cliffordRightSign n j (flipBit j mask) = cliffordRightSign n j mask := by
  dsimp only [cliffordRightSign]
  have h1 := countBelow_flipBit_gt (j := j) (mask := mask) n hj
  have h2 := countBelow_flipBit_gt (j := j) (mask := mask) (j + 1) (Nat.le_refl (j + 1))
  have hdiff :
      countBelow (flipBit j mask) n - countBelow (flipBit j mask) (j + 1) =
      countBelow mask n - countBelow mask (j + 1) := by
    cases mask.testBit j <;> omega
  rw [hdiff]

end CliffordOddStep15
namespace CliffordOddStep16
open CliffordOdd
open CliffordOdd.CliffordOddStep01
open CliffordOdd.CliffordOddStep01.CliffordOddStep02
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06.CliffordOddStep07
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06.CliffordOddStep07.CliffordOddStep08
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06.CliffordOddStep07.CliffordOddStep08.CliffordOddStep09
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06.CliffordOddStep07.CliffordOddStep08.CliffordOddStep09.CliffordOddStep10
open CliffordOddStep15

/-- Complement word mask inside `{0, …, n - 1}`: `ω XOR mask`. -/
def compMask (n mask : Nat) : Nat :=
  (2 ^ n - 1) ^^^ mask

theorem testBit_allOnes {n k : Nat} (hk : k < n) :
    (2 ^ n - 1).testBit k = true := by
  simp [Nat.testBit_two_pow_sub_one, hk]

theorem testBit_compMask {n mask k : Nat} (hk : k < n) :
    (compMask n mask).testBit k = !mask.testBit k := by
  dsimp only [compMask]
  rw [Nat.testBit_xor, testBit_allOnes hk]
  cases mask.testBit k <;> rfl

/-- For `n ≥ 2` and `j < n`, toggling a single bit `j` never maps `mask` to its complement:
    at any other bit `k < n` (`k ≠ j`), `flipBit j mask` keeps `mask.testBit k` while
    `compMask n mask` negates it. -/
theorem flipBit_ne_compMask {n j mask : Nat} (hn : 2 ≤ n) (hj : j < n) :
    flipBit j mask ≠ compMask n mask := by
  intro heq
  let k : Nat := if j = 0 then 1 else 0
  have hk_lt : k < n := by
    dsimp only [k]
    by_cases h0 : j = 0 <;> simp [h0] <;> omega
  have hk_ne : k ≠ j := by
    dsimp only [k]
    by_cases h0 : j = 0 <;> simp [h0] <;> omega
  have hbit := congrArg (fun x => x.testBit k) heq
  rw [testBit_flipBit, testBit_compMask hk_lt] at hbit
  simp only [hk_ne, ↓reduceIte] at hbit
  cases h : mask.testBit k <;> simp [h] at hbit

/-- Any matrix whose entries vanish unless `dst = flipBit j src` has zero `D`-diagonal
    (paired with `compMask n src`). -/
def singleFlipOffDiagEntry (n j src : Nat) (sgn : Int) : Int :=
  if flipBit j src = compMask n src then sgn else 0

theorem singleFlipOffDiagEntry_zero {n j src : Nat} (hn : 2 ≤ n) (hj : j < n) (sgn : Int) :
    singleFlipOffDiagEntry n j src sgn = 0 := by
  dsimp only [singleFlipOffDiagEntry]
  rw [ite_eq_right (flipBit_ne_compMask hn hj)]

theorem sumFin_singleFlip_trace_zero {n j : Nat} (hn : 2 ≤ n) (hj : j < n)
    (sgnFn : Nat → Int) :
    ∀ k : Nat, sumFin k (fun src => singleFlipOffDiagEntry n j src (sgnFn src)) = 0
  | 0 => rfl
  | k + 1 => by
      dsimp only [sumFin]
      rw [sumFin_singleFlip_trace_zero hn hj sgnFn k, singleFlipOffDiagEntry_zero hn hj]
      omega

end CliffordOddStep16
namespace CliffordOddStep17
open CliffordOdd
open CliffordOdd.CliffordOddStep01
open CliffordOdd.CliffordOddStep01.CliffordOddStep02
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06.CliffordOddStep07
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06.CliffordOddStep07.CliffordOddStep08
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06.CliffordOddStep07.CliffordOddStep08.CliffordOddStep09
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06.CliffordOddStep07.CliffordOddStep08.CliffordOddStep09.CliffordOddStep10
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06.CliffordOddStep07.CliffordOddStep08.CliffordOddStep09.CliffordOddStep10.CliffordOddStep11
open CliffordOddStep15
open CliffordOddStep16

private theorem testBit_one_of_pos {m : Nat} (hm : 1 ≤ m) :
    (1 : Nat).testBit m = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hlt : 1 < 2 ^ m := by
    have h2 : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    omega
  rw [Nat.div_eq_of_lt hlt]
  simp

private theorem succ_le_two_pow_pred : ∀ n : Nat, 3 ≤ n → n + 1 ≤ 2 ^ (n - 1)
  | 0, hn => by omega
  | 1, hn => by omega
  | 2, hn => by omega
  | 3, _ => by decide
  | k + 4, _ => by
      have ih := succ_le_two_pow_pred (k + 3) (by omega)
      change k + 4 ≤ 2 ^ (k + 2) at ih
      have hpow : 2 ^ (k + 3) = 2 ^ (k + 2) * 2 := by
        rw [Nat.pow_succ]
      change k + 5 ≤ 2 ^ (k + 3)
      omega

/-- Toggling bits `0` and `n - 1` sends `seedW n = [0, …, n - 2]`
    to `CliffordOddStep16.compMask n seedU` (`seedU = {0}`), pairing the `V` and `JV` blocks. -/
theorem flipTop_seedW_eq_comp_seedU {n : Nat} (hn : 3 ≤ n) :
    flipBit 0 (flipBit (n - 1) (seedW n)) = CliffordOddStep16.compMask n seedU := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · rw [testBit_flipBit, testBit_compMask hk]
    dsimp only [seedW, seedU]
    by_cases h0 : k = 0
    · subst h0
      have htop : (0 : Nat) ≠ n - 1 := by omega
      have hW : (2 ^ (n - 1) - 1).testBit 0 = true := testBit_allOnes (by omega)
      have hU0 : (1 : Nat).testBit 0 = true := rfl
      rw [testBit_flipBit]
      simp [htop, hW, hU0]
    · simp only [h0, ↓reduceIte, testBit_flipBit]
      by_cases htop : k = n - 1
      · subst htop
        have hW : (2 ^ (n - 1) - 1).testBit (n - 1) = false := by
          rw [Nat.testBit_two_pow_sub_one]
          simp
        have hU : (1 : Nat).testBit (n - 1) = false :=
          testBit_one_of_pos (by omega)
        simp [hW, hU]
      · have hlt : k < n - 1 := by omega
        have hW : (2 ^ (n - 1) - 1).testBit k = true := testBit_allOnes hlt
        have hU : (1 : Nat).testBit k = false :=
          testBit_one_of_pos (by omega)
        simp [htop, hW, hU]
  · have h0 : k ≠ 0 := by omega
    have htop : k ≠ n - 1 := by omega
    rw [testBit_flipBit]
    simp only [h0, ↓reduceIte]
    rw [testBit_flipBit]
    simp only [htop, ↓reduceIte]
    dsimp only [seedW]
    have hW : (2 ^ (n - 1) - 1).testBit k = false := by
      rw [Nat.testBit_two_pow_sub_one]
      have hnot : ¬(k < n - 1) := by omega
      simp [hnot]
    have hC : (CliffordOddStep16.compMask n seedU).testBit k = false := by
      dsimp only [CliffordOddStep16.compMask, seedU]
      rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
      have hU : (1 : Nat).testBit k = false :=
        testBit_one_of_pos (by omega)
      simp [hk, hU]
    rw [hW, hC]

theorem seedTriple_in_baseV {n : Nat} (hn : 3 ≤ n) :
    isBaseVWord n seedU = true ∧
    isBaseVWord n (seedV n) = true ∧
    isBaseVWord n (seedW n) = true := by
  have h4 : 4 ≤ 2 ^ (n - 1) := by
    calc
      4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hlin : n + 1 ≤ 2 ^ (n - 1) := succ_le_two_pow_pred n hn
  generalize hM : 2 ^ (n - 1) = M at h4 hlin ⊢
  simp [isBaseVWord, seedU, seedV, seedW, hM] <;> omega

end CliffordOddStep17
namespace CliffordOddStep18
open CliffordOdd
open CliffordOdd.CliffordOddStep01
open CliffordOdd.CliffordOddStep01.CliffordOddStep02
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06.CliffordOddStep07
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06.CliffordOddStep07.CliffordOddStep08
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06.CliffordOddStep07.CliffordOddStep08.CliffordOddStep09
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06.CliffordOddStep07.CliffordOddStep08.CliffordOddStep09.CliffordOddStep10
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06.CliffordOddStep07.CliffordOddStep08.CliffordOddStep09.CliffordOddStep10.CliffordOddStep11
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06.CliffordOddStep07.CliffordOddStep08.CliffordOddStep09.CliffordOddStep10.CliffordOddStep11.CliffordOddStep12
open CliffordOddStep13
open CliffordOddStep14
open CliffordOddStep15
open CliffordOddStep16
open CliffordOddStep17

/-- Odd `n` splits into `n % 4 = 3` (`ε = 1`) and `n % 4 = 1` (`ε = -1`). -/
def oddEps (n : Nat) : Int :=
  if n % 4 = 3 then 1 else -1

theorem oddEps_is_unit (n : Nat) : oddEps n = 1 ∨ oddEps n = -1 := by
  dsimp only [oddEps]
  by_cases h : n % 4 = 3 <;> simp [h]

theorem oddEps_eq_one_iff_mod4_three {n : Nat} (hodd : n % 2 = 1) :
    oddEps n = 1 ↔ n % 4 = 3 := by
  dsimp only [oddEps]
  by_cases h : n % 4 = 3
  · simp [h]
  · have h1 : n % 4 = 1 := by omega
    simp [h, h1]

theorem oddEps_eq_neg_one_iff_mod4_one {n : Nat} (hodd : n % 2 = 1) :
    oddEps n = -1 ↔ n % 4 = 1 := by
  dsimp only [oddEps]
  by_cases h : n % 4 = 3
  · simp [h]
  · have h1 : n % 4 = 1 := by omega
    simp [h, h1]

/-- End-to-end odd `n ≥ 3` theorem combining parity classification,
    seed placement in `V`, zero single-flip `D`-diagonal, and full block generation. -/
theorem odd_complete_certificate {n : Nat} (hn : 3 ≤ n) (hodd : n % 2 = 1)
    {gen : BlockHD (pairCount n) → Prop}
    (hskew : ∀ a b : Fin (pairCount n), a.val < b.val →
      InDyadicLie (oddEps n) gen (upperBlock (CliffordOdd.elemSkew a b)))
    {v w : Fin (pairCount n)} (hvw : v ≠ w)
    (hseed : InDyadicLie (oddEps n) gen (lowerBlock (elemD (oddEps n) v w))) :
    (oddEps n = 1 ∨ oddEps n = -1) ∧
    (isBaseVWord n seedU = true ∧
      isBaseVWord n (seedV n) = true ∧
      isBaseVWord n (seedW n) = true) ∧
    (flipBit 0 (flipBit (n - 1) (seedW n)) = CliffordOddStep16.compMask n seedU) ∧
    (∀ j : Nat, j < n → ∀ src : Nat,
      singleFlipOffDiagEntry n j src 1 = 0) ∧
    ((∀ H : Mat (pairCount n), (∀ r c, H c r = -H r c) →
        InDyadicLie (oddEps n) gen (upperBlock H)) ∧
      (∀ p q : Fin (pairCount n), p ≠ q →
        InDyadicLie (oddEps n) gen (lowerBlock (elemD (oddEps n) p q))) ∧
      (n % 4 = 3 →
        ∀ x : BlockHD (pairCount n),
          (∀ r c, x.H c r = -x.H r c) →
          (∀ r c, x.D c r = -x.D r c) →
          InDyadicLie 1 gen x) ∧
      (n % 4 = 1 →
        (∀ s t : Fin (pairCount n),
          InDyadicLie (-1) gen (lowerBlock (elemDiagDiff s t))) ∧
        (1 ≤ pairCount n →
          skewParamCount (pairCount n) + (symParamCount (pairCount n) - 1) =
            pairCount n * pairCount n - 1))) := by
  have hunit : oddEps n = 1 ∨ oddEps n = -1 := oddEps_is_unit n
  refine ⟨hunit, seedTriple_in_baseV hn, flipTop_seedW_eq_comp_seedU hn, ?_, ?_⟩
  · intro j hj src
    exact singleFlipOffDiagEntry_zero (by omega) hj 1
  · refine ⟨fun H hH => upperBlock_mem_of_isSkew hskew H hH,
            fun _ _ hpq => lower_elemD_all hunit hskew hvw hseed hpq, ?_, ?_⟩
    · intro hmod3 x hH hD
      have h1 : oddEps n = 1 := (oddEps_eq_one_iff_mod4_three hodd).mpr hmod3
      rw [h1] at hskew hseed
      exact block_mem_eps_one hskew hvw hseed x hH hD
    · intro hmod1
      have hneg : oddEps n = -1 := (oddEps_eq_neg_one_iff_mod4_one hodd).mpr hmod1
      rw [hneg] at hskew hseed
      exact ⟨fun s t => lower_elemDiagDiff_mem hskew hvw hseed s t,
             fun hm => dim_eps_neg_one_eq hm⟩

#print axioms odd_complete_certificate

end CliffordOddStep18
namespace CliffordOddStep19
open CliffordOdd
open CliffordOdd.CliffordOddStep01
open CliffordOdd.CliffordOddStep01.CliffordOddStep02
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03
open CliffordOddStep16
open CliffordOddStep18

/-- Тождество знаков `oddEps` и `volumeEps` (формула (7)) на всех нечётных `n`. -/
theorem oddEps_eq_volumeEps {n : Nat} (hodd : n % 2 = 1) :
    oddEps n = volumeEps n := by
  by_cases h3 : n % 4 = 3
  · rw [(oddEps_eq_one_iff_mod4_three hodd).mpr h3, volumeEps_mod4_three n h3]
  · have h1 : n % 4 = 1 := by omega
    rw [(oddEps_eq_neg_one_iff_mod4_one hodd).mpr h1, volumeEps_mod4_one n h1]

private theorem xor_allOnes_eq_sub :
    ∀ (k mask : Nat), mask < 2 ^ k → (2 ^ k - 1) ^^^ mask = (2 ^ k - 1) - mask
  | 0, mask, hlt => by
      have hm : mask = 0 := by omega
      subst hm
      rfl
  | k + 1, mask, hlt => by
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hdiv_lt : mask / 2 < 2 ^ k := by omega
      have ih := xor_allOnes_eq_sub k (mask / 2) hdiv_lt
      have htop_div : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by omega
      have htop_mod : (2 ^ (k + 1) - 1) % 2 = 1 := by omega
      apply Nat.eq_of_testBit_eq
      intro b
      cases b with
      | zero =>
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, htop_mod]
          have hmod : mask % 2 = 0 ∨ mask % 2 = 1 := by omega
          rcases hmod with h0 | h1
          · have hsub0 : (2 ^ (k + 1) - 1 - mask) % 2 = 1 := by omega
            simp [h0, hsub0]
          · have hsub1 : (2 ^ (k + 1) - 1 - mask) % 2 = 0 := by omega
            simp [h1, hsub1]
      | succ b =>
          rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, htop_div]
          have hsub_div : (2 ^ (k + 1) - 1 - mask) / 2 = (2 ^ k - 1) - mask / 2 := by omega
          rw [hsub_div]
          have hb := congrArg (fun z => z.testBit b) ih
          rw [Nat.testBit_xor] at hb
          exact hb

/-- Совпадение арифметического и побитового `compMask` на диапазоне `mask < 2 ^ n`. -/
theorem compMask_eq_bit {n mask : Nat} (h : mask < 2 ^ n) :
    CliffordOdd.compMask n mask = CliffordOddStep16.compMask n mask := by
  dsimp only [CliffordOdd.compMask, CliffordOddStep16.compMask]
  exact (xor_allOnes_eq_sub n mask h).symm

/-- Допустимый блок централизатора `J` (с условием бесследовости `D` при `ε = -1`). -/
def IsAdmissibleBlock {m : Nat} (ε : Int) (x : BlockHD m) : Prop :=
  IsSkew x.H ∧ IsEpsSym ε x.D ∧ (ε = -1 → matTrace x.D = 0)

/-- След блока `D` равен нулю для обоих знаков `ε ∈ {1, -1}`. -/
theorem IsAdmissibleBlock.trace_D_zero {m : Nat} {ε : Int} (hε : ε = 1 ∨ ε = -1)
    {x : BlockHD m} (hx : IsAdmissibleBlock ε x) : matTrace x.D = 0 := by
  rcases hε with rfl | rfl
  · apply matTrace_isSkew
    intro r c
    have hd := hx.2.1 r c
    simpa [Int.one_mul] using hd
  · exact hx.2.2 rfl

private theorem sumFin_add19 :
    ∀ (k : Nat) (f g : Nat → Int),
      sumFin k (fun i => f i + g i) = sumFin k f + sumFin k g
  | 0, _, _ => rfl
  | k + 1, f, g => by
      dsimp only [sumFin]
      rw [sumFin_add19 k f g]
      omega

private theorem sumFin_sub19 :
    ∀ (k : Nat) (f g : Nat → Int),
      sumFin k (fun i => f i - g i) = sumFin k f - sumFin k g
  | 0, _, _ => rfl
  | k + 1, f, g => by
      dsimp only [sumFin]
      rw [sumFin_sub19 k f g]
      omega

private theorem sumFin_mul19 (s : Int) :
    ∀ (k : Nat) (f : Nat → Int),
      sumFin k (fun i => s * f i) = s * sumFin k f
  | 0, _ => by simp [sumFin]
  | k + 1, f => by
      dsimp only [sumFin]
      rw [sumFin_mul19 s k f, Int.mul_add]

private theorem sumFin_zero19 :
    ∀ k : Nat, sumFin k (fun _ => (0 : Int)) = 0
  | 0 => rfl
  | k + 1 => by
      dsimp only [sumFin]
      rw [sumFin_zero19 k]
      omega

private theorem matTrace_add19 {m : Nat} (A B : Mat m) :
    matTrace (matAdd A B) = matTrace A + matTrace B := by
  unfold matTrace matAdd
  rw [← sumFin_add19]
  congr 1
  funext k
  by_cases hk : k < m <;> simp [hk]

private theorem matTrace_sub19 {m : Nat} (A B : Mat m) :
    matTrace (matSub A B) = matTrace A - matTrace B := by
  unfold matTrace matSub
  rw [← sumFin_sub19]
  congr 1
  funext k
  by_cases hk : k < m <;> simp [hk]

private theorem matTrace_scale19 {m : Nat} (s : Int) (A : Mat m) :
    matTrace (matScale s A) = s * matTrace A := by
  unfold matTrace matScale
  rw [← sumFin_mul19 s]
  congr 1
  funext k
  by_cases hk : k < m <;> simp [hk]

/-- Корректность замыкания `InDyadicLie`: если все порождающие из `gen` допустимы,
    то каждый элемент `InDyadicLie ε gen` удовлетворяет `IsAdmissibleBlock ε`. -/
theorem inDyadicLie_sound {m : Nat} {ε : Int} (hε : ε = 1 ∨ ε = -1)
    {gen : BlockHD m → Prop}
    (hgen : ∀ x, gen x → IsAdmissibleBlock ε x)
    {x : BlockHD m} (hx : InDyadicLie ε gen x) :
    IsAdmissibleBlock ε x := by
  induction hx with
  | ofGen h => exact hgen _ h
  | zero =>
      refine ⟨?_, ?_, ?_⟩
      · intro r c; simp [blockZero, matZero]
      · intro r c; simp [blockZero, matZero]
      · intro _
        unfold matTrace blockZero matZero
        dsimp only
        have hfun : (fun k => if _ : k < m then (0 : Int) else 0) = (fun _ => (0 : Int)) := by
          funext k
          by_cases hk : k < m <;> simp [hk]
        rw [hfun, sumFin_zero19]
  | @add a b _ _ ih1 ih2 =>
      rcases ih1 with ⟨hH1, hD1, htr1⟩
      rcases ih2 with ⟨hH2, hD2, htr2⟩
      refine ⟨?_, ?_, ?_⟩
      · intro r c
        dsimp only [blockAdd, matAdd]
        rw [hH1 r c, hH2 r c]
        omega
      · intro r c
        dsimp only [blockAdd, matAdd]
        rw [hD1 r c, hD2 r c, Int.mul_add]
        omega
      · intro hneg
        dsimp only [blockAdd]
        rw [matTrace_add19, htr1 hneg, htr2 hneg]
        omega
  | @sub a b _ _ ih1 ih2 =>
      rcases ih1 with ⟨hH1, hD1, htr1⟩
      rcases ih2 with ⟨hH2, hD2, htr2⟩
      refine ⟨?_, ?_, ?_⟩
      · intro r c
        dsimp only [blockSub, matSub]
        rw [hH1 r c, hH2 r c]
        omega
      · intro r c
        dsimp only [blockSub, matSub]
        rw [hD1 r c, hD2 r c, Int.mul_sub]
        omega
      · intro hneg
        dsimp only [blockSub]
        rw [matTrace_sub19, htr1 hneg, htr2 hneg]
        omega
  | @smul s a _ ih =>
      rcases ih with ⟨hH, hD, htr⟩
      refine ⟨?_, ?_, ?_⟩
      · intro r c
        dsimp only [blockScale, matScale]
        rw [hH r c, Int.mul_neg]
      · intro r c
        dsimp only [blockScale, matScale]
        rw [hD r c, Int.mul_neg, ← Int.mul_assoc, Int.mul_comm s ε, Int.mul_assoc]
      · intro hneg
        dsimp only [blockScale]
        rw [matTrace_scale19, htr hneg, Int.mul_zero]
  | @comm a b _ _ ih1 ih2 =>
      rcases ih1 with ⟨hH1, hD1, _⟩
      rcases ih2 with ⟨hH2, hD2, _⟩
      rcases blockComm_preserves_sym hε hH1 hD1 hH2 hD2 with ⟨hHc, hDc⟩
      refine ⟨hHc, hDc, ?_⟩
      intro hneg
      subst hneg
      exact blockComm_trace_D_zero a b
  | @half a _ ih =>
      rcases ih with ⟨hH, hD, htr⟩
      refine ⟨?_, ?_, ?_⟩
      · intro r c
        have h := hH r c
        dsimp only [blockScale, matScale] at h
        omega
      · intro r c
        have h := hD r c
        dsimp only [blockScale, matScale] at h
        rcases hε with rfl | rfl <;> omega
      · intro hneg
        have t := htr hneg
        dsimp only [blockScale] at t
        rw [matTrace_scale19] at t
        omega

#print axioms inDyadicLie_sound

open CliffordOdd
open CliffordOdd.CliffordOddStep01
open CliffordOdd.CliffordOddStep01.CliffordOddStep02
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06.CliffordOddStep07

/-- Двойная сумма внедиагональных симметричных элементов `elemD (-1) p q` (`p ≠ q`),
    воспроизводящая `D r c + D c r` вне диагонали и `0` на диагонали. -/
def lowerSymOffDoubleSum {m : Nat} (D : Mat m) : BlockHD m :=
  blockSum m (fun p =>
    blockSum m (fun q =>
      if hp : p < m then
        if hq : q < m then
          if p = q then blockZero m
          else blockScale (D ⟨p, hp⟩ ⟨q, hq⟩) (lowerBlock (elemD (-1) ⟨p, hp⟩ ⟨q, hq⟩))
        else blockZero m
      else blockZero m))

/-- Принадлежность `lowerSymOffDoubleSum D` замыканию `InDyadicLie (-1) gen`;
    пара `(v, w)` (`v ≠ w`) служит только затравкой для порождения всех `elemD (-1) p q`. -/
theorem lowerSymOffDoubleSum_mem {m : Nat} {gen : BlockHD m → Prop}
    (hskew : ∀ a b : Fin m, a.val < b.val →
      InDyadicLie (-1) gen (upperBlock (CliffordOdd.elemSkew a b)))
    {v w : Fin m} (hvw : v ≠ w)
    (hseed : InDyadicLie (-1) gen (lowerBlock (elemD (-1) v w)))
    (D : Mat m) :
    InDyadicLie (-1) gen (lowerSymOffDoubleSum D) := by
  apply blockSum_mem
  intro p hp
  apply blockSum_mem
  intro q hq
  rw [dite_eq_left hp, dite_eq_left hq]
  by_cases hpq : p = q
  · rw [ite_eq_left hpq]
    exact InDyadicLie.zero
  · rw [ite_eq_right hpq]
    have hne : (⟨p, hp⟩ : Fin m) ≠ ⟨q, hq⟩ := fun h => hpq (congrArg Fin.val h)
    exact InDyadicLie.smul _ (lower_elemD_all (Or.inr rfl) hskew hvw hseed hne)

/-- Точная редукция произведения коэффициента на индикатор пары `(u, v)`. -/
private theorem mul_pair_ind {m : Nat} (a : Int) (r c u v : Fin m) :
    a * (if r = u ∧ c = v then (1 : Int) else 0) =
      if v.val = c.val then (if u.val = r.val then a else 0) else 0 := by
  by_cases hvc : v.val = c.val
  · rw [ite_eq_left hvc]
    by_cases hur : u.val = r.val
    · have hand : r = u ∧ c = v := ⟨Fin.ext hur.symm, Fin.ext hvc.symm⟩
      rw [ite_eq_left hur, ite_eq_left hand, Int.mul_one]
    · have hnot : ¬(r = u ∧ c = v) := fun h => hur (congrArg Fin.val h.1).symm
      rw [ite_eq_right hur, ite_eq_right hnot, Int.mul_zero]
  · have hnot : ¬(r = u ∧ c = v) := fun h => hvc (congrArg Fin.val h.2).symm
    rw [ite_eq_right hvc, ite_eq_right hnot, Int.mul_zero]

open CliffordOddStep14

private theorem sumFin_congr20b :
    ∀ (k : Nat) (f g : Nat → Int),
      (∀ i, i < k → f i = g i) → sumFin k f = sumFin k g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
      dsimp only [sumFin]
      rw [sumFin_congr20b k f g (fun i hi => h i (by omega)), h k (by omega)]

private theorem sumFin_sub20b :
    ∀ (k : Nat) (f g : Nat → Int),
      sumFin k (fun i => f i - g i) = sumFin k f - sumFin k g
  | 0, _, _ => rfl
  | k + 1, f, g => by
      dsimp only [sumFin]
      rw [sumFin_sub20b k f g]
      omega

private theorem sumFin_pick20b {m : Nat} (t : Fin m) (g : Nat → Int) :
    sumFin m (fun k => if k = t.val then g k else 0) = g t.val := by
  have hrew :
      sumFin m (fun k => if k = t.val then g k else 0) =
      sumFin m (fun k => if k = t.val then g t.val else 0) := by
    apply sumFin_congr20b
    intro k _
    by_cases h : k = t.val
    · rw [ite_eq_left h, ite_eq_left h]
      exact congrArg g h
    · rw [ite_eq_right h, ite_eq_right h]
  rw [hrew, sumFin_delta, ite_eq_left t.isLt]

/-- При `matTrace D = 0` сумма `diagDiffSum ref D` точно воспроизводит диагональ `D`
    и равна `0` на всех внедиагональных позициях. -/
theorem diagDiffSum_entry {m : Nat} (ref : Fin m) (D : Mat m)
    (htr : matTrace D = 0) (r c : Fin m) :
    (diagDiffSum ref D).D r c = if r = c then D r r else 0 := by
  dsimp only [diagDiffSum]
  rw [blockSum_D]
  have htr_eq : sumFin m (fun s => if hs : s < m then D ⟨s, hs⟩ ⟨s, hs⟩ else 0) = 0 := htr
  by_cases hrc : r = c
  · subst hrc
    have hrr : r = r := rfl
    rw [ite_eq_left hrr]
    let fDiag : Nat → Int :=
      fun s => if s = r.val then (if hs : s < m then D ⟨s, hs⟩ ⟨s, hs⟩ else 0) else 0
    let fRef : Nat → Int :=
      fun s => if r = ref then (if hs : s < m then D ⟨s, hs⟩ ⟨s, hs⟩ else 0) else 0
    have hcongr :
        sumFin m (fun s =>
          (if hs : s < m then
            blockScale (D ⟨s, hs⟩ ⟨s, hs⟩) (lowerBlock (elemDiagDiff ⟨s, hs⟩ ref))
          else blockZero m).D r r) =
        sumFin m (fun s => fDiag s - fRef s) := by
      apply sumFin_congr20b
      intro s hs
      simp only [fDiag, fRef, blockScale, lowerBlock, matScale, elemDiagDiff,
        hs, ↓reduceDIte, Int.mul_sub]
      have h1 :
          D ⟨s, hs⟩ ⟨s, hs⟩ * (if r = ⟨s, hs⟩ ∧ r = ⟨s, hs⟩ then (1 : Int) else 0) =
          if s = r.val then D ⟨s, hs⟩ ⟨s, hs⟩ else 0 := by
        by_cases hsr : s = r.val
        · have hand : r = ⟨s, hs⟩ ∧ r = ⟨s, hs⟩ := ⟨Fin.ext hsr.symm, Fin.ext hsr.symm⟩
          rw [ite_eq_left hsr, ite_eq_left hand, Int.mul_one]
        · have hnot : ¬(r = ⟨s, hs⟩ ∧ r = ⟨s, hs⟩) := fun h => hsr (congrArg Fin.val h.1).symm
          rw [ite_eq_right hsr, ite_eq_right hnot, Int.mul_zero]
      have h2 :
          D ⟨s, hs⟩ ⟨s, hs⟩ * (if r = ref ∧ r = ref then (1 : Int) else 0) =
          if r = ref then D ⟨s, hs⟩ ⟨s, hs⟩ else 0 := by
        by_cases hrref : r = ref
        · have hand : r = ref ∧ r = ref := ⟨hrref, hrref⟩
          rw [ite_eq_left hrref, ite_eq_left hand, Int.mul_one]
        · have hnot : ¬(r = ref ∧ r = ref) := fun h => hrref h.1
          rw [ite_eq_right hrref, ite_eq_right hnot, Int.mul_zero]
      rw [h1, h2]
    rw [hcongr, sumFin_sub20b]
    have hpick : sumFin m fDiag = D r r := by
      dsimp only [fDiag]
      rw [sumFin_pick20b r, dite_eq_left r.isLt]
    have href_zero : sumFin m fRef = 0 := by
      by_cases hrref : r = ref
      · have hEq :
            sumFin m fRef =
            sumFin m (fun s => if hs : s < m then D ⟨s, hs⟩ ⟨s, hs⟩ else 0) := by
          apply sumFin_congr20b
          intro s _
          dsimp only [fRef]
          rw [ite_eq_left hrref]
        rw [hEq, htr_eq]
      · have hEq : sumFin m fRef = sumFin m (fun _ => (0 : Int)) := by
          apply sumFin_congr20b
          intro s _
          dsimp only [fRef]
          rw [ite_eq_right hrref]
        rw [hEq, CliffordOdd.sumFin_zero]
    rw [hpick, href_zero, Int.sub_zero]
  · rw [ite_eq_right hrc]
    have hz :
        sumFin m (fun s =>
          (if hs : s < m then
            blockScale (D ⟨s, hs⟩ ⟨s, hs⟩) (lowerBlock (elemDiagDiff ⟨s, hs⟩ ref))
          else blockZero m).D r c) =
        sumFin m (fun _ => (0 : Int)) := by
      apply sumFin_congr20b
      intro s hs
      have hne1 : ¬(r = ⟨s, hs⟩ ∧ c = ⟨s, hs⟩) := fun h => hrc (h.1.trans h.2.symm)
      have hne2 : ¬(r = ref ∧ c = ref) := fun h => hrc (h.1.trans h.2.symm)
      simp only [hs, ↓reduceDIte, blockScale, lowerBlock, matScale, elemDiagDiff,
        hne1, hne2, ↓reduceIte, Int.sub_zero, Int.mul_zero]
    rw [hz, CliffordOdd.sumFin_zero]

end CliffordOddStep19

namespace CliffordOddStep20a1
open CliffordOdd
open CliffordOdd.CliffordOddStep01
open CliffordOdd.CliffordOddStep01.CliffordOddStep02
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05
open CliffordOddStep14
open CliffordOddStep19

theorem sumFin_add20 :
    ∀ (k : Nat) (f g : Nat → Int),
      sumFin k (fun i => f i + g i) = sumFin k f + sumFin k g
  | 0, _, _ => rfl
  | k + 1, f, g => by
      dsimp only [sumFin]
      rw [sumFin_add20 k f g]
      omega

theorem sumFin_congr20 :
    ∀ (k : Nat) (f g : Nat → Int),
      (∀ i, i < k → f i = g i) → sumFin k f = sumFin k g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
      dsimp only [sumFin]
      rw [sumFin_congr20 k f g (fun i hi => h i (by omega)), h k (by omega)]

theorem sumFin_pick20 {m : Nat} (t : Fin m) (g : Nat → Int) :
    sumFin m (fun k => if k = t.val then g k else 0) = g t.val := by
  have hrew :
      sumFin m (fun k => if k = t.val then g k else 0) =
      sumFin m (fun k => if k = t.val then g t.val else 0) := by
    apply sumFin_congr20
    intro k _
    by_cases h : k = t.val
    · rw [ite_eq_left h, ite_eq_left h]
      exact congrArg g h
    · rw [ite_eq_right h, ite_eq_right h]
  rw [hrew, sumFin_delta, ite_eq_left t.isLt]

theorem mul_pair_ind20 {m : Nat} (a : Int) (r c u v : Fin m) :
    a * (if r = u ∧ c = v then (1 : Int) else 0) =
      if v.val = c.val then (if u.val = r.val then a else 0) else 0 := by
  by_cases hvc : v.val = c.val
  · rw [ite_eq_left hvc]
    by_cases hur : u.val = r.val
    · have hand : r = u ∧ c = v := ⟨Fin.ext hur.symm, Fin.ext hvc.symm⟩
      rw [ite_eq_left hur, ite_eq_left hand, Int.mul_one]
    · have hnot : ¬(r = u ∧ c = v) := fun h => hur (congrArg Fin.val h.1).symm
      rw [ite_eq_right hur, ite_eq_right hnot, Int.mul_zero]
  · have hnot : ¬(r = u ∧ c = v) := fun h => hvc (congrArg Fin.val h.2).symm
    rw [ite_eq_right hvc, ite_eq_right hnot, Int.mul_zero]

/-- `H`-компонента `lowerSymOffDoubleSum D` тождественно равна `0`. -/
theorem lowerSymOffDoubleSum_H {m : Nat} (D : Mat m) (r c : Fin m) :
    (lowerSymOffDoubleSum D).H r c = 0 := by
  dsimp only [lowerSymOffDoubleSum]
  rw [blockSum_H]
  have hz : ∀ k : Nat,
      sumFin k (fun p =>
        (blockSum m (fun q =>
          if hp : p < m then
            if hq : q < m then
              if p = q then blockZero m
              else blockScale (D ⟨p, hp⟩ ⟨q, hq⟩) (lowerBlock (elemD (-1) ⟨p, hp⟩ ⟨q, hq⟩))
            else blockZero m
          else blockZero m)).H r c) = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        dsimp only [sumFin]
        rw [ih, blockSum_H]
        have hz2 : ∀ j : Nat,
            sumFin j (fun q =>
              (if hp : k < m then
                if hq : q < m then
                  if k = q then blockZero m
                  else blockScale (D ⟨k, hp⟩ ⟨q, hq⟩) (lowerBlock (elemD (-1) ⟨k, hp⟩ ⟨q, hq⟩))
                else blockZero m
              else blockZero m).H r c) = 0 := by
          intro j
          induction j with
          | zero => rfl
          | succ j ih2 =>
              dsimp only [sumFin]
              rw [ih2]
              by_cases hk : k < m
              · rw [dite_eq_left hk]
                by_cases hj : j < m
                · rw [dite_eq_left hj]
                  by_cases hkj : k = j
                  · rw [ite_eq_left hkj]
                    simp [blockZero, matZero]
                  · rw [ite_eq_right hkj]
                    simp [blockScale, lowerBlock, matScale, matZero]
                · rw [dite_eq_right hj]
                  simp [blockZero, matZero]
              · rw [dite_eq_right hk]
                simp [blockZero, matZero]
        rw [hz2 m]
        omega
  exact hz m

end CliffordOddStep20a1

namespace CliffordOddStep20a2
open CliffordOdd
open CliffordOdd.CliffordOddStep01
open CliffordOdd.CliffordOddStep01.CliffordOddStep02
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04
open CliffordOddStep19
open CliffordOddStep20a1

/-- `D`-компонента `lowerSymOffDoubleSum D` равна `D r c + D c r` при `r ≠ c`
    и `0` на диагонали `r = c`. -/
theorem lowerSymOffDoubleSum_D {m : Nat} (D : Mat m) (r c : Fin m) :
    (lowerSymOffDoubleSum D).D r c = if r = c then 0 else D r c + D c r := by
  dsimp only [lowerSymOffDoubleSum]
  rw [blockSum_D]
  let rowVal : Nat → Int := fun p =>
    (if p = r.val then (if p = c.val then 0 else D r c) else 0) +
    (if p = c.val then (if p = r.val then 0 else D c r) else 0)
  have houter :
      sumFin m (fun p =>
        (blockSum m (fun q =>
          if hp : p < m then
            if hq : q < m then
              if p = q then blockZero m
              else blockScale (D ⟨p, hp⟩ ⟨q, hq⟩) (lowerBlock (elemD (-1) ⟨p, hp⟩ ⟨q, hq⟩))
            else blockZero m
          else blockZero m)).D r c) =
      sumFin m rowVal := by
    apply sumFin_congr20
    intro p hp
    rw [blockSum_D]
    let colVal : Nat → Int := fun q =>
      (if q = c.val then (if p = r.val then (if p = q then 0 else D r c) else 0) else 0) +
      (if q = r.val then (if p = c.val then (if p = q then 0 else D c r) else 0) else 0)
    have hinner :
        sumFin m (fun q =>
          (if hp' : p < m then
            if hq : q < m then
              if p = q then blockZero m
              else blockScale (D ⟨p, hp'⟩ ⟨q, hq⟩) (lowerBlock (elemD (-1) ⟨p, hp'⟩ ⟨q, hq⟩))
            else blockZero m
          else blockZero m).D r c) =
        sumFin m colVal := by
      apply sumFin_congr20
      intro q hq
      rw [dite_eq_left hp, dite_eq_left hq]
      by_cases hpq : p = q
      · subst hpq
        simp [colVal, blockZero, matZero]
      · rw [ite_eq_right hpq]
        dsimp only [colVal, blockScale, lowerBlock, matScale]
        rw [elemD_neg_one_eq_elemSym]
        dsimp only [CliffordOdd.elemSym]
        rw [Int.mul_add,
            mul_pair_ind20 (D ⟨p, hp⟩ ⟨q, hq⟩) r c ⟨p, hp⟩ ⟨q, hq⟩,
            mul_pair_ind20 (D ⟨p, hp⟩ ⟨q, hq⟩) r c ⟨q, hq⟩ ⟨p, hp⟩]
        dsimp only
        have h1 :
            (if q = c.val then (if p = r.val then D ⟨p, hp⟩ ⟨q, hq⟩ else 0) else 0) =
            (if q = c.val then (if p = r.val then (if p = q then 0 else D r c) else 0) else 0) := by
          by_cases hqc : q = c.val
          · by_cases hpr : p = r.val
            · have ep : (⟨p, hp⟩ : Fin m) = r := Fin.ext hpr
              have eq' : (⟨q, hq⟩ : Fin m) = c := Fin.ext hqc
              rw [ep, eq', ite_eq_right hpq]
            · simp [hqc, hpr]
          · simp [hqc]
        have h2 :
            (if p = c.val then (if q = r.val then D ⟨p, hp⟩ ⟨q, hq⟩ else 0) else 0) =
            (if q = r.val then (if p = c.val then (if p = q then 0 else D c r) else 0) else 0) := by
          by_cases hqr : q = r.val
          · by_cases hpc : p = c.val
                
            · have ep : (⟨p, hp⟩ : Fin m) = c := Fin.ext hpc
              have eq' : (⟨q, hq⟩ : Fin m) = r := Fin.ext hqr
              rw [ep, eq', ite_eq_right hpq]
              rw [ite_eq_left hpc, ite_eq_left hqr, ite_eq_left hqr, ite_eq_left hpc]

            · simp [hqr, hpc]
          · simp [hqr]
        rw [h1, h2]
    rw [hinner]
    dsimp only [colVal, rowVal]
    rw [sumFin_add20, sumFin_pick20 c, sumFin_pick20 r]
  rw [houter]
  dsimp only [rowVal]
  rw [sumFin_add20, sumFin_pick20 r, sumFin_pick20 c]
  by_cases hrc : r = c
  · subst hrc
    simp
  · have hval : r.val ≠ c.val := fun h => hrc (Fin.ext h)
    have hval' : c.val ≠ r.val := fun h => hval h.symm
    simp [hrc, hval, hval']

end CliffordOddStep20a2
namespace CliffordOddStep20b1
open CliffordOdd
open CliffordOdd.CliffordOddStep01
open CliffordOdd.CliffordOddStep01.CliffordOddStep02
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04
open CliffordOddStep13
open CliffordOddStep14
open CliffordOddStep19
open CliffordOddStep20a1
open CliffordOddStep20a2

theorem upperBlock_mem_local {m : Nat} {ε : Int} {gen : BlockHD m → Prop}
    (hskew : ∀ a b : Fin m, a.val < b.val →
      InDyadicLie ε gen (upperBlock (CliffordOdd.elemSkew a b)))
    (H : Mat m) (hH : IsSkew H) :
    InDyadicLie ε gen (upperBlock H) := by
  let term : Nat → Nat → BlockHD m := fun p q =>
    if hp : p < m then
      if hq : q < m then
        if p < q then
          blockScale (H ⟨p, hp⟩ ⟨q, hq⟩) (upperBlock (CliffordOdd.elemSkew ⟨p, hp⟩ ⟨q, hq⟩))
        else blockZero m
      else blockZero m
    else blockZero m
  let S : BlockHD m := blockSum m (fun p => blockSum m (fun q => term p q))
  have hmem : InDyadicLie ε gen S := by
    have hsum : ∀ (k : Nat) (f : Nat → BlockHD m),
        (∀ i, i < k → InDyadicLie ε gen (f i)) →
        InDyadicLie ε gen (blockSum k f) := by
      intro k f hf
      induction k with
      | zero => exact InDyadicLie.zero
      | succ k ih =>
          exact InDyadicLie.add
            (ih (fun i hi => hf i (by omega)))
            (hf k (by omega))
    apply hsum
    intro p _
    apply hsum
    intro q _
    dsimp only [term]
    by_cases hp : p < m
    · rw [dite_eq_left hp]
      by_cases hq : q < m
      · rw [dite_eq_left hq]
        by_cases hpq : p < q
        · rw [ite_eq_left hpq]
          exact InDyadicLie.smul (H ⟨p, hp⟩ ⟨q, hq⟩) (hskew ⟨p, hp⟩ ⟨q, hq⟩ hpq)
        · rw [ite_eq_right hpq]
          exact InDyadicLie.zero
      · rw [dite_eq_right hq]
        exact InDyadicLie.zero
    · rw [dite_eq_right hp]
      exact InDyadicLie.zero
  have heq : S = upperBlock H := by
    cases hS : S with
    | mk HS DS =>
      dsimp only [upperBlock]
      congr 1
      · funext r c
        have hp : HS r c = S.H r c := by rw [hS]
        rw [hp]
        dsimp only [S]
        rw [blockSum_H]
        have hrow : ∀ p, p < m →
            (blockSum m (fun q => term p q)).H r c =
              (if p = r.val then (if p < c.val then H r c else 0) else 0) +
              (if p = c.val then (if p < r.val then -H c r else 0) else 0) := by
          intro p hp'
          rw [blockSum_H]
          have hcol : ∀ q, q < m →
              (term p q).H r c =
                (if q = c.val then (if p = r.val then (if p < q then H r c else 0) else 0) else 0) +
                (if q = r.val then (if p = c.val then (if p < q then -H c r else 0) else 0) else 0) := by
            intro q hq'
            dsimp only [term]
            rw [dite_eq_left hp', dite_eq_left hq']
            by_cases hpq : p < q
            · rw [ite_eq_left hpq]
              dsimp only [blockScale, upperBlock, matScale, CliffordOdd.elemSkew]
              rw [Int.mul_sub,
                  mul_pair_ind20 (H ⟨p, hp'⟩ ⟨q, hq'⟩) r c ⟨p, hp'⟩ ⟨q, hq'⟩,
                  mul_pair_ind20 (H ⟨p, hp'⟩ ⟨q, hq'⟩) r c ⟨q, hq'⟩ ⟨p, hp'⟩]
              dsimp only
              have a1 :
                  (if q = c.val then (if p = r.val then H ⟨p, hp'⟩ ⟨q, hq'⟩ else 0) else 0) =
                  (if q = c.val then (if p = r.val then (if p < q then H r c else 0) else 0) else 0) := by
                by_cases hqc : q = c.val
                · by_cases hpr : p = r.val
                  · have ep : (⟨p, hp'⟩ : Fin m) = r := Fin.ext hpr
                    have eq' : (⟨q, hq'⟩ : Fin m) = c := Fin.ext hqc
                    rw [ep, eq', ite_eq_left hpq]
                  · simp [hqc, hpr]
                · simp [hqc]
              have a2 :
                  -(if p = c.val then (if q = r.val then H ⟨p, hp'⟩ ⟨q, hq'⟩ else 0) else 0) =
                  (if q = r.val then (if p = c.val then (if p < q then -H c r else 0) else 0) else 0) := by
                by_cases hqr : q = r.val
                · by_cases hpc : p = c.val
                  · have ep : (⟨p, hp'⟩ : Fin m) = c := Fin.ext hpc
                    have eq' : (⟨q, hq'⟩ : Fin m) = r := Fin.ext hqr
                    rw [ep, eq', ite_eq_left hpq]
                    rw [ite_eq_left hpc, ite_eq_left hqr, ite_eq_left hqr, ite_eq_left hpc]
                  · simp [hqr, hpc]
                · simp [hqr]
              have hsub : ∀ x y : Int, x - y = x + -y := fun x y => by omega
              rw [hsub, a1, a2]
            · rw [ite_eq_right hpq]
              simp [blockZero, matZero, hpq]
          rw [sumFin_congr20 m _ _ hcol, sumFin_add20, sumFin_pick20 c, sumFin_pick20 r]
        rw [sumFin_congr20 m _ _ hrow, sumFin_add20, sumFin_pick20 r, sumFin_pick20 c]
        by_cases hlt : r.val < c.val
        · have hnot : ¬(c.val < r.val) := by omega
          simp [hlt, hnot]
        · by_cases hgt : c.val < r.val
          · have hsk : -H c r = H r c := by
              have h := hH c r
              omega
            simp [hlt, hgt, hsk]
          · have hrc : r = c := Fin.ext (by omega)
            subst hrc
            have hd : H r r = 0 := by
              have h := hH r r
              omega
            simp [hd]
      · funext r c
        have hp : DS r c = S.D r c := by rw [hS]
        rw [hp]
        dsimp only [S]
        rw [blockSum_D]
        have hz : ∀ k : Nat,
            sumFin k (fun p => (blockSum m (fun q => term p q)).D r c) = 0 := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih =>
              dsimp only [sumFin]
              rw [ih, blockSum_D]
              have hz2 : ∀ j : Nat, sumFin j (fun q => (term k q).D r c) = 0 := by
                intro j
                induction j with
                | zero => rfl
                | succ j ih2 =>
                    dsimp only [sumFin]
                    rw [ih2]
                    dsimp only [term]
                    by_cases hk : k < m
                    · rw [dite_eq_left hk]
                      by_cases hj : j < m
                      · rw [dite_eq_left hj]
                        by_cases hkj : k < j
                        · rw [ite_eq_left hkj]
                          simp [blockScale, upperBlock, matScale, matZero]
                        · rw [ite_eq_right hkj]
                          simp [blockZero, matZero]
                      · rw [dite_eq_right hj]
                        simp [blockZero, matZero]
                    · rw [dite_eq_right hk]
                      simp [blockZero, matZero]
              rw [hz2 m]
              omega
        exact hz m
  rw [← heq]
  exact hmem

end CliffordOddStep20b1
namespace CliffordOddStep20b2
open CliffordOdd
open CliffordOdd.CliffordOddStep01
open CliffordOdd.CliffordOddStep01.CliffordOddStep02
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04
open CliffordOddStep14
open CliffordOddStep19
open CliffordOddStep20a1
open CliffordOddStep20a2
open CliffordOddStep20b1

/-- Разложение произвольного блока `x` в сумму верхней и нижней частей. -/
private theorem block_eq_upper_add_lower {m : Nat} (x : BlockHD m) :
    x = blockAdd (upperBlock x.H) (lowerBlock x.D) := by
  cases x with
  | mk H D =>
    dsimp only [blockAdd, upperBlock, lowerBlock]
    congr 1 <;> (funext r c; simp [matAdd, matZero])

/-- `H`-компонента `diagDiffSum ref D` тождественно равна `0`. -/
theorem diagDiffSum_H {m : Nat} (ref : Fin m) (D : Mat m) (r c : Fin m) :
    (diagDiffSum ref D).H r c = 0 := by
  dsimp only [diagDiffSum]
  rw [blockSum_H]
  have hz : ∀ k : Nat,
      sumFin k (fun s =>
        (if hs : s < m then
          blockScale (D ⟨s, hs⟩ ⟨s, hs⟩) (lowerBlock (elemDiagDiff ⟨s, hs⟩ ref))
        else blockZero m).H r c) = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        dsimp only [sumFin]
        rw [ih]
        by_cases hk : k < m
        · rw [dite_eq_left hk]
          simp [blockScale, lowerBlock, matScale, matZero]
        · rw [dite_eq_right hk]
          simp [blockZero, matZero]
  exact hz m

/-- Для `ε = -1` всякая симметричная бесследовая матрица `D` лежит в `InDyadicLie (-1) gen`
    как `lowerBlock D` (опорный индекс берётся прямо из затравки `v`). -/
theorem lowerBlock_mem_eps_neg_one {m : Nat} {gen : BlockHD m → Prop}
    (hskew : ∀ a b : Fin m, a.val < b.val →
      InDyadicLie (-1) gen (upperBlock (CliffordOdd.elemSkew a b)))
    {v w : Fin m} (hvw : v ≠ w)
    (hseed : InDyadicLie (-1) gen (lowerBlock (elemD (-1) v w)))
    (D : Mat m) (hD : IsEpsSym (-1) D) (htr : matTrace D = 0) :
    InDyadicLie (-1) gen (lowerBlock D) := by
  let offD : Mat m := fun r c => if r = c then 0 else D r c
  have hoff_mem : InDyadicLie (-1) gen (lowerBlock offD) := by
    apply InDyadicLie.half
    have heq : lowerSymOffDoubleSum D = blockScale 2 (lowerBlock offD) := by
      cases hsum : lowerSymOffDoubleSum D with
      | mk Hsum Dsum =>
        dsimp only [blockScale, lowerBlock, offD]
        congr 1
        · funext r c
          have hp : Hsum r c = (lowerSymOffDoubleSum D).H r c := by rw [hsum]
          rw [hp, lowerSymOffDoubleSum_H]
          simp [matScale, matZero]
        · funext r c
          have hp : Dsum r c = (lowerSymOffDoubleSum D).D r c := by rw [hsum]
          rw [hp, lowerSymOffDoubleSum_D]
          dsimp only [matScale]
          by_cases hrc : r = c
          · rw [ite_eq_left hrc, ite_eq_left hrc, Int.mul_zero]
          · have hsym : D c r = D r c := by
              have h := hD r c
              rw [Int.neg_one_mul] at h
              omega
            rw [ite_eq_right hrc, ite_eq_right hrc, hsym]
            omega
    rw [← heq]
    exact lowerSymOffDoubleSum_mem hskew hvw hseed D
  have hdiag_mem : InDyadicLie (-1) gen (diagDiffSum v D) :=
    diagDiffSum_mem hskew hvw hseed v D
  have hdecomp : lowerBlock D = blockAdd (lowerBlock offD) (diagDiffSum v D) := by
    cases hd : diagDiffSum v D with
    | mk Hd Dd =>
      dsimp only [blockAdd, lowerBlock, offD]
      congr 1
      · funext r c
        dsimp only [matAdd, matZero]
        have hp : Hd r c = (diagDiffSum v D).H r c := by rw [hd]
        rw [hp, diagDiffSum_H]
        omega
      · funext r c
        dsimp only [matAdd]
        have hp : Dd r c = (diagDiffSum v D).D r c := by rw [hd]
        rw [hp, diagDiffSum_entry v D htr r c]
        by_cases hrc : r = c
        · subst hrc
          rw [ite_eq_left rfl, ite_eq_left rfl, Int.zero_add]
        · rw [ite_eq_right hrc, ite_eq_right hrc, Int.add_zero]
  rw [hdecomp]
  exact InDyadicLie.add hoff_mem hdiag_mem

/-- Для `ε = -1` каждый допустимый блок `x = (H, D)` лежит в `InDyadicLie (-1) gen`. -/
theorem block_mem_eps_neg_one {m : Nat} {gen : BlockHD m → Prop}
    (hskew : ∀ a b : Fin m, a.val < b.val →
      InDyadicLie (-1) gen (upperBlock (CliffordOdd.elemSkew a b)))
    {v w : Fin m} (hvw : v ≠ w)
    (hseed : InDyadicLie (-1) gen (lowerBlock (elemD (-1) v w)))
    (x : BlockHD m)
    (hH : IsSkew x.H) (hD : IsEpsSym (-1) x.D) (htr : matTrace x.D = 0) :
    InDyadicLie (-1) gen x := by
  rw [block_eq_upper_add_lower x]
  exact InDyadicLie.add
    (upperBlock_mem_local hskew x.H hH)
    (lowerBlock_mem_eps_neg_one hskew hvw hseed x.D hD htr)

/-- Двусторонняя характеризация замыкания `InDyadicLie ε gen` для обоих знаков `ε ∈ {1, -1}`. -/
theorem inDyadicLie_iff_isAdmissibleBlock {m : Nat} {ε : Int}
    (hε : ε = 1 ∨ ε = -1)
    {gen : BlockHD m → Prop}
    (hgen : ∀ x, gen x → IsAdmissibleBlock ε x)
    (hskew : ∀ a b : Fin m, a.val < b.val →
      InDyadicLie ε gen (upperBlock (CliffordOdd.elemSkew a b)))
    {v w : Fin m} (hvw : v ≠ w)
    (hseed : InDyadicLie ε gen (lowerBlock (elemD ε v w)))
    (x : BlockHD m) :
    InDyadicLie ε gen x ↔ IsAdmissibleBlock ε x := by
  constructor
  · exact inDyadicLie_sound hε hgen
  · intro hx
    rcases hε with rfl | rfl
    · have hDskew : ∀ r c : Fin m, x.D c r = -x.D r c := by
        intro r c
        have h := hx.2.1 r c
        rw [Int.one_mul] at h
        exact h
      exact block_mem_eps_one hskew hvw hseed x hx.1 hDskew
    · exact block_mem_eps_neg_one hskew hvw hseed x hx.1 hx.2.1 (hx.2.2 rfl)

end CliffordOddStep20b2
namespace CliffordOddStep21a
open CliffordOdd
open CliffordOdd.CliffordOddStep01
open CliffordOdd.CliffordOddStep01.CliffordOddStep02
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04
open CliffordOddStep19

/-- На строго верхнетреугольных позициях `(r, c)` (`r < c`) базисный элемент
    `elemSkew a b` (`a < b`) равен `1` при `(r, c) = (a, b)` и `0` иначе. -/
theorem elemSkew_upper_coord {m : Nat} (a b r c : Fin m)
    (hab : a.val < b.val) (hrc : r.val < c.val) :
    CliffordOdd.elemSkew a b r c = if r = a ∧ c = b then 1 else 0 := by
  dsimp only [CliffordOdd.elemSkew]
  have hswap : ¬(r = b ∧ c = a) := by
    intro h
    have h1 : r.val = b.val := congrArg Fin.val h.1
    have h2 : c.val = a.val := congrArg Fin.val h.2
    omega
  rw [ite_eq_right hswap]
  by_cases h : r = a ∧ c = b
  · rw [ite_eq_left h]
    omega
  · rw [ite_eq_right h]
    omega

/-- На строго верхнетреугольных позициях `(r, c)` (`r < c`) базисный элемент
    `elemD ε a b` (`a < b`, `ε ∈ {1, -1}`) равен `1` при `(r, c) = (a, b)` и `0` иначе. -/
theorem elemD_upper_coord {m : Nat} {ε : Int} (hε : ε = 1 ∨ ε = -1)
    (a b r c : Fin m) (hab : a.val < b.val) (hrc : r.val < c.val) :
    elemD ε a b r c = if r = a ∧ c = b then 1 else 0 := by
  have hswap : ¬(r = b ∧ c = a) := by
    intro h
    have h1 : r.val = b.val := congrArg Fin.val h.1
    have h2 : c.val = a.val := congrArg Fin.val h.2
    omega
  rcases hε with rfl | rfl
  · dsimp only [elemD, elemUnit]
    by_cases h : r = a ∧ c = b
    · rcases h with ⟨rfl, rfl⟩
      have hne : r ≠ c := by
        intro heq
        have hv : r.val = c.val := congrArg Fin.val heq
        omega
      simp [hne]
    · by_cases hra : r = a
      · have hcb : c ≠ b := fun heq => h ⟨hra, heq⟩
        have hab_ne : a ≠ b := by
          intro heq
          have hv : a.val = b.val := congrArg Fin.val heq
          omega
        simp [hra, hcb, hab_ne]
      · by_cases hrb : r = b
        · have hca : c ≠ a := fun heq => hswap ⟨hrb, heq⟩
          simp [hrb, hca]
        · simp [hra, hrb]
  · rw [elemD_neg_one_eq_elemSym]
    dsimp only [CliffordOdd.elemSym]
    rw [ite_eq_right hswap]
    by_cases h : r = a ∧ c = b
    · rw [ite_eq_left h]
      omega
    · rw [ite_eq_right h]
      omega

/-- На диагональных позициях `(t, t)` (`t ≠ ref`) базисный элемент
    `elemDiagDiff s ref` равен `1` при `t = s` и `0` иначе. -/
theorem elemDiagDiff_coord {m : Nat} (s ref t : Fin m)
    (ht : t ≠ ref) :
    elemDiagDiff s ref t t = if t = s then 1 else 0 := by
  dsimp only [elemDiagDiff, elemUnit]
  by_cases hts : t = s
  · subst hts
    simp [ht]
  · simp [hts, ht]

end CliffordOddStep21a
namespace CliffordOddStep21b
open CliffordOdd
open CliffordOdd.CliffordOddStep01
open CliffordOdd.CliffordOddStep01.CliffordOddStep02
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05
open CliffordOddStep19
open CliffordOddStep20a1
open CliffordOddStep21a

private theorem blockSum_H_zero {m : Nat} (r c : Fin m) :
    ∀ (k : Nat) (f : Nat → BlockHD m),
      (∀ i, i < k → (f i).H r c = 0) →
      (blockSum k f).H r c = 0
  | 0, _, _ => rfl
  | k + 1, f, hf => by
      rw [blockSum_H]; dsimp only [sumFin]; rw [← blockSum_H r c k f]
      rw [blockSum_H_zero r c k f (fun i hi => hf i (by omega)),
          hf k (by omega), Int.add_zero]

private theorem blockSum_D_zero {m : Nat} (r c : Fin m) :
    ∀ (k : Nat) (f : Nat → BlockHD m),
      (∀ i, i < k → (f i).D r c = 0) →
      (blockSum k f).D r c = 0
  | 0, _, _ => rfl
  | k + 1, f, hf => by
      rw [blockSum_D]; dsimp only [sumFin]; rw [← blockSum_D r c k f]
      rw [blockSum_D_zero r c k f (fun i hi => hf i (by omega)),
          hf k (by omega), Int.add_zero]

private theorem blockSum_H_single {m : Nat} (r c : Fin m) :
    ∀ (k j : Nat) (f : Nat → BlockHD m), j < k →
      (∀ i, i < k → i ≠ j → (f i).H r c = 0) →
      (blockSum k f).H r c = (f j).H r c
  | 0, _, _, hj, _ => by omega
  | k + 1, j, f, hj, hf => by
      rw [blockSum_H]; dsimp only [sumFin]; rw [← blockSum_H r c k f]
      by_cases hjk : j = k
      · subst hjk
        rw [blockSum_H_zero r c j f (fun i hi => hf i (by omega) (by omega)), Int.zero_add]
      · rw [blockSum_H_single r c k j f (by omega) (fun i hi h => hf i (by omega) h),
            hf k (by omega) (by omega), Int.add_zero]

private theorem blockSum_D_single {m : Nat} (r c : Fin m) :
    ∀ (k j : Nat) (f : Nat → BlockHD m), j < k →
      (∀ i, i < k → i ≠ j → (f i).D r c = 0) →
      (blockSum k f).D r c = (f j).D r c
  | 0, _, _, hj, _ => by omega
  | k + 1, j, f, hj, hf => by
      rw [blockSum_D]; dsimp only [sumFin]; rw [← blockSum_D r c k f]
      by_cases hjk : j = k
      · subst hjk
        rw [blockSum_D_zero r c j f (fun i hi => hf i (by omega) (by omega)), Int.zero_add]
      · rw [blockSum_D_single r c k j f (by omega) (fun i hi h => hf i (by omega) h),
            hf k (by omega) (by omega), Int.add_zero]

end CliffordOddStep21b
namespace CliffordOddStep21b
open CliffordOdd
open CliffordOdd.CliffordOddStep01
open CliffordOdd.CliffordOddStep01.CliffordOddStep02
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05
open CliffordOddStep19
open CliffordOddStep20a1
open CliffordOddStep21a

inductive BasisTag (m : Nat) (ref : Fin m) where
  | upper (p q : Fin m) (hlt : p.val < q.val)
  | lowerOff (p q : Fin m) (hlt : p.val < q.val)
  | lowerDiag (s : Fin m) (hne : s ≠ ref)
  deriving DecidableEq

def IsValidTag {m : Nat} (ε : Int) {ref : Fin m} : BasisTag m ref → Prop
  | .upper _ _ _ => True
  | .lowerOff _ _ _ => True
  | .lowerDiag _ _ => ε = -1

def basisVec {m : Nat} (ε : Int) (ref : Fin m) : BasisTag m ref → BlockHD m
  | .upper p q _ => upperBlock (CliffordOdd.elemSkew p q)
  | .lowerOff p q _ => lowerBlock (elemD ε p q)
  | .lowerDiag s _ => lowerBlock (elemDiagDiff s ref)

private theorem matTrace_elemDiagDiff {m : Nat} (s ref : Fin m) :
    matTrace (elemDiagDiff s ref) = 0 := by
  unfold matTrace
  have hsub : ∀ k : Nat,
      (if hk : k < m then elemDiagDiff s ref ⟨k, hk⟩ ⟨k, hk⟩ else 0) =
      (if k = s.val then (1 : Int) else 0) +
      (if k = ref.val then (-1 : Int) else 0) := by
    intro k
    by_cases hk : k < m
    · rw [dite_eq_left hk]
      dsimp only [elemDiagDiff]
      have h1 : (⟨k, hk⟩ = s ∧ ⟨k, hk⟩ = s) ↔ k = s.val :=
        ⟨fun h => congrArg Fin.val h.1, fun h => ⟨Fin.ext h, Fin.ext h⟩⟩
      have h2 : (⟨k, hk⟩ = ref ∧ ⟨k, hk⟩ = ref) ↔ k = ref.val :=
        ⟨fun h => congrArg Fin.val h.1, fun h => ⟨Fin.ext h, Fin.ext h⟩⟩
      simp only [h1, h2]
      by_cases hks : k = s.val <;> by_cases hkr : k = ref.val <;> simp [hks, hkr] <;> omega
    · have hns : k ≠ s.val := fun h => hk (h ▸ s.isLt)
      have hnr : k ≠ ref.val := fun h => hk (h ▸ ref.isLt)
      simp [hk, hns, hnr]
  rw [funext hsub, sumFin_add20, sumFin_delta, sumFin_delta,
      ite_eq_left s.isLt, ite_eq_left ref.isLt]
  omega

end CliffordOddStep21b
namespace CliffordOddStep21b
open CliffordOdd
open CliffordOdd.CliffordOddStep01
open CliffordOdd.CliffordOddStep01.CliffordOddStep02
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05
open CliffordOddStep19
open CliffordOddStep20a1
open CliffordOddStep21a

theorem basisVec_isAdmissible {m : Nat} {ε : Int} (hε : ε = 1 ∨ ε = -1)
    (ref : Fin m) (t : BasisTag m ref) (ht : IsValidTag ε t) :
    IsAdmissibleBlock ε (basisVec ε ref t) := by
  have htrZero : matTrace (matZero m) = 0 := by
    unfold matTrace matZero
    have hf : (fun k => if _ : k < m then (0 : Int) else 0) = fun _ => 0 := by
      funext k; by_cases hk : k < m <;> simp [hk]
    rw [hf, CliffordOdd.sumFin_zero]
  cases t with
  | upper p q _ =>
      dsimp only [basisVec]
      exact ⟨elemSkew_isSkew_pred p q,
        fun r c => by simp [upperBlock, matZero], fun _ => htrZero⟩
  | lowerOff p q hpq =>
      dsimp only [basisVec]
      refine ⟨fun r c => by simp [lowerBlock, matZero],
        elemD_isEpsSym (eps_sq_eq_one_of_unit hε) p q, fun hneg => ?_⟩
      unfold matTrace lowerBlock
      dsimp only
      have hne : p ≠ q := fun h => by
        have hv : p.val = q.val := congrArg Fin.val h
        omega
      have hf : (fun k => if hk : k < m then
          elemD ε p q ⟨k, hk⟩ ⟨k, hk⟩ else 0) = fun _ => 0 := by
        funext k
        by_cases hk : k < m
        · rw [dite_eq_left hk, hneg, elemD_neg_one_eq_elemSym]
          dsimp only [CliffordOdd.elemSym]
          have h1 : ¬(⟨k, hk⟩ = p ∧ ⟨k, hk⟩ = q) :=
            fun h => hne (h.1.symm.trans h.2)
          have h2 : ¬(⟨k, hk⟩ = q ∧ ⟨k, hk⟩ = p) :=
            fun h => hne (h.2.symm.trans h.1)
          simp [h1, h2]
        · rw [dite_eq_right hk]
      rw [hf, CliffordOdd.sumFin_zero]
  | lowerDiag s _ =>
      dsimp only [basisVec]
      have hneg : ε = -1 := ht
      refine ⟨fun r c => by simp [lowerBlock, matZero], ?_, fun _ => matTrace_elemDiagDiff s ref⟩
      intro r c
      dsimp only [lowerBlock, elemDiagDiff]
      rw [hneg, Int.neg_one_mul]
      by_cases hrs : r = s <;> by_cases hcs : c = s <;>
        by_cases hrr : r = ref <;> by_cases hcr : c = ref <;>
        simp [hrs, hcs, hrr, hcr]

end CliffordOddStep21b
namespace CliffordOddStep21b
open CliffordOdd
open CliffordOdd.CliffordOddStep01
open CliffordOdd.CliffordOddStep01.CliffordOddStep02
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05
open CliffordOddStep19
open CliffordOddStep20a1
open CliffordOddStep21a

theorem basisVec_coord_off {m : Nat} {ε : Int} (hε : ε = 1 ∨ ε = -1)
    (ref : Fin m) {t₁ t₂ : BasisTag m ref} (hne : t₁ ≠ t₂) :
    match t₂ with
    | .upper a b _ => (basisVec ε ref t₁).H a b = 0
    | .lowerOff a b _ => (basisVec ε ref t₁).D a b = 0
    | .lowerDiag s _ => (basisVec ε ref t₁).D s s = 0 := by
  cases t₂ with
  | upper a b hab =>
      cases t₁ with
      | upper p q hpq =>
          dsimp only [basisVec, upperBlock]
          rw [elemSkew_upper_coord p q a b hpq hab]
          have hpair : ¬(a = p ∧ b = q) := by
            rintro ⟨rfl, rfl⟩; exact hne rfl
          rw [ite_eq_right hpair]
      | lowerOff _ _ _ => rfl
      | lowerDiag _ _ => rfl
  | lowerOff a b hab =>
      cases t₁ with
      | upper _ _ _ => rfl
      | lowerOff p q hpq =>
          dsimp only [basisVec, lowerBlock]
          rw [elemD_upper_coord hε p q a b hpq hab]
          have hpair : ¬(a = p ∧ b = q) := by
            rintro ⟨rfl, rfl⟩; exact hne rfl
          rw [ite_eq_right hpair]
      | lowerDiag s _ =>
          dsimp only [basisVec, lowerBlock, elemDiagDiff]
          have hne_ab : a ≠ b := fun heq => by
            have hv : a.val = b.val := congrArg Fin.val heq; omega
          have h1 : ¬(a = s ∧ b = s) := fun h => hne_ab (h.1.trans h.2.symm)
          have h2 : ¬(a = ref ∧ b = ref) := fun h => hne_ab (h.1.trans h.2.symm)
          simp [h1, h2]
  | lowerDiag s hs =>
      cases t₁ with
      | upper _ _ _ => rfl
      | lowerOff p q hpq =>
          dsimp only [basisVec, lowerBlock]
          have hne_pq : p ≠ q := fun heq => by
            have hv : p.val = q.val := congrArg Fin.val heq; omega
          have h1 : ¬(s = p ∧ s = q) := fun h => hne_pq (h.1.symm.trans h.2)
          have h2 : ¬(s = q ∧ s = p) := fun h => hne_pq (h.2.symm.trans h.1)
          rcases hε with rfl | rfl
          · rw [elemD_one_eq_elemSkew]; dsimp only [CliffordOdd.elemSkew]; simp [h1, h2]
          · rw [elemD_neg_one_eq_elemSym]; dsimp only [CliffordOdd.elemSym]; simp [h1, h2]
      | lowerDiag t _ =>
          dsimp only [basisVec, lowerBlock]
          rw [elemDiagDiff_coord t ref s hs]
          have hst : s ≠ t := fun h => hne (by cases h; rfl)
          rw [ite_eq_right hst]

end CliffordOddStep21b
namespace CliffordOddStep21b
open CliffordOdd
open CliffordOdd.CliffordOddStep01
open CliffordOdd.CliffordOddStep01.CliffordOddStep02
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05
open CliffordOddStep19
open CliffordOddStep20a1
open CliffordOddStep21a

structure BasisListing {m : Nat} (ε : Int) (ref : Fin m) (k : Nat) where
  tag : Nat → BasisTag m ref
  valid : ∀ i, i < k → IsValidTag ε (tag i)
  inj : ∀ i j, i < k → j < k → tag i = tag j → i = j
  surj : ∀ t : BasisTag m ref, IsValidTag ε t → ∃ i, i < k ∧ tag i = t

theorem pick_proj_eq {k j : Nat} (hj : j < k) (g : Nat → Int)
    (hother : ∀ i, i < k → i ≠ j → g i = 0) :
    sumFin k g = g j := by
  have hcongr : sumFin k g = sumFin k (fun i => if i = j then g j else 0) := by
    apply sumFin_congr20
    intro i hi
    by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right hij, hother i hi hij]
  rw [hcongr, sumFin_delta, ite_eq_left hj]

theorem pick_H_eq {m k j : Nat} (r c : Fin m) (hj : j < k)
    (f : Nat → BlockHD m) (val : Int)
    (hother : ∀ i, i < k → i ≠ j → (f i).H r c = 0)
    (hsum : (blockSum k f).H r c = val) : (f j).H r c = val := by
  rw [blockSum_H] at hsum
  rw [pick_proj_eq hj (fun i => (f i).H r c) hother] at hsum
  exact hsum

theorem pick_D_eq {m k j : Nat} (r c : Fin m) (hj : j < k)
    (f : Nat → BlockHD m) (val : Int)
    (hother : ∀ i, i < k → i ≠ j → (f i).D r c = 0)
    (hsum : (blockSum k f).D r c = val) : (f j).D r c = val := by
  rw [blockSum_D] at hsum
  rw [pick_proj_eq hj (fun i => (f i).D r c) hother] at hsum
  exact hsum

end CliffordOddStep21b
namespace CliffordOddStep21b
open CliffordOdd
open CliffordOdd.CliffordOddStep01
open CliffordOdd.CliffordOddStep01.CliffordOddStep02
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05
open CliffordOddStep19
open CliffordOddStep20a1
open CliffordOddStep21a
theorem basis_coeff_unique {m k : Nat} {ε : Int} (hε : ε = 1 ∨ ε = -1) (ref : Fin m)
    (tag : Nat → BasisTag m ref) (hinj : ∀ i j, i < k → j < k → tag i = tag j → i = j)
    (c₁ c₂ : Nat → Int)
    (heq : blockSum k (fun i => blockScale (c₁ i) (basisVec ε ref (tag i))) =
           blockSum k (fun i => blockScale (c₂ i) (basisVec ε ref (tag i)))) :
    ∀ j, j < k → c₁ j = c₂ j := by
  intro j hj
  let f : (Nat → Int) → Nat → BlockHD m := fun c i => blockScale (c i) (basisVec ε ref (tag i))
  have mulZ : ∀ (a b : Int), b = 0 → a * b = 0 := fun _ _ hb => by rw [hb, Int.mul_zero]
  cases htj : tag j with
  | upper a b hab =>
      have ho : ∀ c i, i < k → i ≠ j → (f c i).H a b = 0 := fun c i hi hne =>
        mulZ (c i) ((basisVec ε ref (tag i)).H a b) (basisVec_coord_off hε ref
          (t₁ := tag i) (t₂ := .upper a b hab) (fun he => hne (hinj i j hi hj (he.trans htj.symm))))
      have h2 : (blockSum k (f c₂)).H a b = (f c₂ j).H a b := by
        rw [blockSum_H]; exact pick_proj_eq hj (fun i => (f c₂ i).H a b) (ho c₂)
      have h12 : (blockSum k (f c₁)).H a b = (blockSum k (f c₂)).H a b := by rw [heq]
      have h1 := pick_H_eq a b hj (f c₁) ((f c₂ j).H a b) (ho c₁) (h12.trans h2)
      have hu : CliffordOdd.elemSkew a b a b = 1 :=
        (elemSkew_upper_coord a b a b hab hab).trans (ite_eq_left ⟨rfl, rfl⟩)
      dsimp only [f, blockScale, matScale] at h1; rw [htj] at h1
      dsimp only [basisVec, upperBlock] at h1; rw [hu, Int.mul_one, Int.mul_one] at h1; exact h1
  | lowerOff a b hab =>
      have ho : ∀ c i, i < k → i ≠ j → (f c i).D a b = 0 := fun c i hi hne =>
        mulZ (c i) ((basisVec ε ref (tag i)).D a b) (basisVec_coord_off hε ref
          (t₁ := tag i) (t₂ := .lowerOff a b hab) (fun he => hne (hinj i j hi hj (he.trans htj.symm))))
      have h2 : (blockSum k (f c₂)).D a b = (f c₂ j).D a b := by
        rw [blockSum_D]; exact pick_proj_eq hj (fun i => (f c₂ i).D a b) (ho c₂)
      have h12 : (blockSum k (f c₁)).D a b = (blockSum k (f c₂)).D a b := by rw [heq]
      have h1 := pick_D_eq a b hj (f c₁) ((f c₂ j).D a b) (ho c₁) (h12.trans h2)
      have hu : elemD ε a b a b = 1 :=
        (elemD_upper_coord hε a b a b hab hab).trans (ite_eq_left ⟨rfl, rfl⟩)
      dsimp only [f, blockScale, matScale] at h1; rw [htj] at h1
      dsimp only [basisVec, lowerBlock] at h1; rw [hu, Int.mul_one, Int.mul_one] at h1; exact h1
  | lowerDiag s hs =>
      have ho : ∀ c i, i < k → i ≠ j → (f c i).D s s = 0 := fun c i hi hne =>
        mulZ (c i) ((basisVec ε ref (tag i)).D s s) (basisVec_coord_off hε ref
          (t₁ := tag i) (t₂ := .lowerDiag s hs) (fun he => hne (hinj i j hi hj (he.trans htj.symm))))
      have h2 : (blockSum k (f c₂)).D s s = (f c₂ j).D s s := by
        rw [blockSum_D]; exact pick_proj_eq hj (fun i => (f c₂ i).D s s) (ho c₂)
      have h12 : (blockSum k (f c₁)).D s s = (blockSum k (f c₂)).D s s := by rw [heq]
      have h1 := pick_D_eq s s hj (f c₁) ((f c₂ j).D s s) (ho c₁) (h12.trans h2)
      have hu : elemDiagDiff s ref s s = 1 :=
        (elemDiagDiff_coord s ref s hs).trans (ite_eq_left rfl)
      dsimp only [f, blockScale, matScale] at h1; rw [htj] at h1
      dsimp only [basisVec, lowerBlock] at h1; rw [hu, Int.mul_one, Int.mul_one] at h1; exact h1
end CliffordOddStep21b
namespace CliffordOddStep21b
open CliffordOdd
open CliffordOdd.CliffordOddStep01
open CliffordOdd.CliffordOddStep01.CliffordOddStep02
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06.CliffordOddStep07.CliffordOddStep08.CliffordOddStep09
open CliffordOddStep19
open CliffordOddStep20a1
open CliffordOddStep21a

theorem basis_linear_independent {m k : Nat} {ε : Int}
    (hε : ε = 1 ∨ ε = -1) (ref : Fin m) (B : BasisListing ε ref k)
    (coeff : Nat → Int)
    (hzero :
      blockSum k (fun i => blockScale (coeff i) (basisVec ε ref (B.tag i))) = blockZero m) :
    ∀ j, j < k → coeff j = 0 := by
  have hzSum : ∀ n : Nat,
      blockSum n (fun i => blockScale (0 : Int) (basisVec ε ref (B.tag i))) = blockZero m := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        dsimp only [blockSum]; rw [ih]
        dsimp only [blockAdd, blockZero, blockScale]
        congr 1 <;> (funext r c; dsimp only [matAdd, matScale, matZero]; rw [Int.zero_mul, Int.add_zero])
  exact basis_coeff_unique hε ref B.tag B.inj coeff (fun _ => 0) (hzero.trans (hzSum k).symm)

theorem basis_dim_eq_oddLieDimChecked {n : Nat} (hn : 3 ≤ n) (hodd : n % 2 = 1) :
    let m := pairCount n
    oddLieDimChecked n =
      some (if n % 4 = 3 then skewParamCount m + skewParamCount m
            else skewParamCount m + (symParamCount m - 1)) := by
  dsimp only [oddLieDimChecked]; rw [ite_eq_left ⟨hn, hodd⟩]; congr 1
  by_cases h3 : n % 4 = 3
  · rw [ite_eq_left h3, ite_eq_left h3]
    exact (dim_eps_one_eq (pairCount n)).symm
  · rw [ite_eq_right h3, ite_eq_right h3]
    have h4 : 4 ≤ 2 ^ (n - 1) := by
      calc
        4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hm : 1 ≤ pairCount n := by dsimp only [pairCount]; omega
    exact (dim_eps_neg_one_eq hm).symm

end CliffordOddStep21b
namespace CliffordOddStep22a
open CliffordOdd
open CliffordOdd.CliffordOddStep01
open CliffordOdd.CliffordOddStep01.CliffordOddStep02
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05
open CliffordOddStep19
open CliffordOddStep20a1
open CliffordOddStep21a
open CliffordOddStep21b

def extractCoord {m : Nat} {ref : Fin m} (x : BlockHD m) : BasisTag m ref → Int
  | .upper a b _ => x.H a b
  | .lowerOff a b _ => x.D a b
  | .lowerDiag s _ => x.D s s

theorem extractCoord_blockSum {m k : Nat} {ref : Fin m}
    (f : Nat → BlockHD m) (t : BasisTag m ref) :
    extractCoord (blockSum k f) t = sumFin k (fun i => extractCoord (f i) t) := by
  cases t with
  | upper a b _ => exact blockSum_H a b k f
  | lowerOff a b _ => exact blockSum_D a b k f
  | lowerDiag s _ => exact blockSum_D s s k f

theorem extractCoord_blockScale {m : Nat} {ref : Fin m}
    (c : Int) (x : BlockHD m) (t : BasisTag m ref) :
    extractCoord (blockScale c x) t = c * extractCoord x t := by
  cases t <;> rfl

theorem extractCoord_basisVec_self {m : Nat} {ε : Int} (hε : ε = 1 ∨ ε = -1)
    (ref : Fin m) (t : BasisTag m ref) :
    extractCoord (basisVec ε ref t) t = 1 := by
  cases t with
  | upper a b hab =>
      dsimp only [extractCoord, basisVec, upperBlock]
      exact (elemSkew_upper_coord a b a b hab hab).trans (ite_eq_left ⟨rfl, rfl⟩)
  | lowerOff a b hab =>
      dsimp only [extractCoord, basisVec, lowerBlock]
      exact (elemD_upper_coord hε a b a b hab hab).trans (ite_eq_left ⟨rfl, rfl⟩)
  | lowerDiag s hs =>
      dsimp only [extractCoord, basisVec, lowerBlock]
      exact (elemDiagDiff_coord s ref s hs).trans (ite_eq_left rfl)

theorem extractCoord_basisVec_ne {m : Nat} {ε : Int} (hε : ε = 1 ∨ ε = -1)
    (ref : Fin m) {t₁ t₂ : BasisTag m ref} (hne : t₁ ≠ t₂) :
    extractCoord (basisVec ε ref t₁) t₂ = 0 := by
  cases t₂ with
  | upper a b hab =>
      exact basisVec_coord_off hε ref (t₁ := t₁) (t₂ := .upper a b hab) hne
  | lowerOff a b hab =>
      exact basisVec_coord_off hε ref (t₁ := t₁) (t₂ := .lowerOff a b hab) hne
  | lowerDiag s hs =>
      exact basisVec_coord_off hε ref (t₁ := t₁) (t₂ := .lowerDiag s hs) hne

end CliffordOddStep22a
namespace CliffordOddStep22b
open CliffordOdd
open CliffordOdd.CliffordOddStep01
open CliffordOdd.CliffordOddStep01.CliffordOddStep02
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05
open CliffordOddStep19
open CliffordOddStep20a1
open CliffordOddStep21a
open CliffordOddStep21b
open CliffordOddStep22a

/-- Точное восстановление `j`-й координаты линейной комбинации по инъективному семейству тегов. -/
theorem extractCoord_linear_comb {m k j : Nat} {ε : Int}
    (hε : ε = 1 ∨ ε = -1) (ref : Fin m)
    (tag : Nat → BasisTag m ref)
    (hinj : ∀ i₁ i₂, i₁ < k → i₂ < k → tag i₁ = tag i₂ → i₁ = i₂)
    (coeff : Nat → Int) (hj : j < k) :
    extractCoord
      (blockSum k (fun i => blockScale (coeff i) (basisVec ε ref (tag i))))
      (tag j) = coeff j := by
  rw [extractCoord_blockSum]
  have hpick := pick_proj_eq hj
    (fun i => extractCoord (blockScale (coeff i) (basisVec ε ref (tag i))) (tag j))
    (fun i hi hne => by
      rw [extractCoord_blockScale,
          extractCoord_basisVec_ne hε ref (fun he => hne (hinj i j hi hj he)),
          Int.mul_zero])
  rw [hpick, extractCoord_blockScale, extractCoord_basisVec_self hε ref (tag j), Int.mul_one]

/-- Вне образа `tag 0, …, tag (k - 1)` любая координата линейной комбинации равна `0`. -/
theorem extractCoord_linear_comb_of_not_mem {m k : Nat} {ε : Int}
    (hε : ε = 1 ∨ ε = -1) (ref : Fin m)
    (tag : Nat → BasisTag m ref) (coeff : Nat → Int) (t : BasisTag m ref)
    (hmiss : ∀ i, i < k → tag i ≠ t) :
    extractCoord
      (blockSum k (fun i => blockScale (coeff i) (basisVec ε ref (tag i))))
      t = 0 := by
  rw [extractCoord_blockSum]
  have hzero : sumFin k
      (fun i => extractCoord (blockScale (coeff i) (basisVec ε ref (tag i))) t) =
      sumFin k (fun _ => (0 : Int)) := by
    apply sumFin_congr20
    intro i hi
    rw [extractCoord_blockScale, extractCoord_basisVec_ne hε ref (hmiss i hi), Int.mul_zero]
  rw [hzero, CliffordOdd.sumFin_zero]

/-- На любом недопустимом теге (`¬IsValidTag ε t`) координата комбинации по `BasisListing` равна `0`. -/
theorem extractCoord_listing_eq_zero_of_invalid {m k : Nat} {ε : Int}
    (hε : ε = 1 ∨ ε = -1) (ref : Fin m) (B : BasisListing ε ref k)
    (coeff : Nat → Int) (t : BasisTag m ref) (hinv : ¬IsValidTag ε t) :
    extractCoord
      (blockSum k (fun i => blockScale (coeff i) (basisVec ε ref (B.tag i))))
      t = 0 :=
  extractCoord_linear_comb_of_not_mem hε ref B.tag coeff t
    (fun i hi he => hinv (he ▸ B.valid i hi))

end CliffordOddStep22b
namespace CliffordOddStep22c
open CliffordOdd
open CliffordOdd.CliffordOddStep01
open CliffordOdd.CliffordOddStep01.CliffordOddStep02
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05
open CliffordOddStep19
open CliffordOddStep20a1
open CliffordOddStep21a
open CliffordOddStep21b
open CliffordOddStep22a
private theorem sumFin_sub22 : ∀ (k : Nat) (f g : Nat → Int),
    sumFin k (fun i => f i - g i) = sumFin k f - sumFin k g
  | 0, _, _ => rfl
  | k + 1, f, g => by dsimp only [sumFin]; rw [sumFin_sub22 k f g]; omega
private theorem mat_eq_of_upper {m : Nat} {ε : Int} (hε : ε = 1 ∨ ε = -1)
    {A B : Mat m} (hA : IsEpsSym ε A) (hB : IsEpsSym ε B)
    (hup : ∀ r c : Fin m, r.val < c.val → A r c = B r c)
    (hdg : ε = -1 → ∀ s : Fin m, A s s = B s s) : A = B := by
  funext r c
  by_cases hlt : r.val < c.val
  · exact hup r c hlt
  · by_cases hgt : c.val < r.val
    · rw [hA c r, hB c r, hup c r hgt]
    · have hrc : r = c := Fin.ext (by omega)
      subst hrc
      rcases hε with rfl | rfl
      · have ha := hA r r; have hb := hB r r
        rw [Int.one_mul] at ha hb; omega
      · exact hdg rfl r
private theorem diag_eq_of_ne_ref {m : Nat} (ref : Fin m)
    {A B : Mat m} (htrA : matTrace A = 0) (htrB : matTrace B = 0)
    (hne : ∀ s : Fin m, s ≠ ref → A s s = B s s) : ∀ s : Fin m, A s s = B s s := by
  have hsub : sumFin m (fun k => if hk : k < m then A ⟨k, hk⟩ ⟨k, hk⟩ - B ⟨k, hk⟩ ⟨k, hk⟩ else 0) = 0 := by
    have heq : sumFin m (fun k => if hk : k < m then A ⟨k, hk⟩ ⟨k, hk⟩ - B ⟨k, hk⟩ ⟨k, hk⟩ else 0) =
        matTrace A - matTrace B := by
      unfold matTrace; rw [← sumFin_sub22]
      apply sumFin_congr20; intro k hk; rw [dite_eq_left hk, dite_eq_left hk, dite_eq_left hk]
    rw [heq, htrA, htrB]; omega
  have hpick : sumFin m (fun k => if hk : k < m then A ⟨k, hk⟩ ⟨k, hk⟩ - B ⟨k, hk⟩ ⟨k, hk⟩ else 0) =
      A ref ref - B ref ref := by
    rw [pick_proj_eq ref.isLt _ (fun k hk hkr => by
      rw [dite_eq_left hk, hne ⟨k, hk⟩ (fun h => hkr (congrArg Fin.val h))]; omega),
      dite_eq_left ref.isLt]
  intro s; by_cases hs : s = ref
  · subst hs; omega
  · exact hne s hs
theorem eq_of_extractCoord_eq {m : Nat} {ε : Int} (hε : ε = 1 ∨ ε = -1)
    (ref : Fin m) {x y : BlockHD m} (hx : IsAdmissibleBlock ε x) (hy : IsAdmissibleBlock ε y)
    (hcoord : ∀ t : BasisTag m ref, IsValidTag ε t → extractCoord x t = extractCoord y t) : x = y := by
  cases x with | mk xH xD => cases y with | mk yH yD =>
    have hH1 : IsEpsSym 1 xH := fun r c => by rw [Int.one_mul]; exact hx.1 r c
    have hH2 : IsEpsSym 1 yH := fun r c => by rw [Int.one_mul]; exact hy.1 r c
    congr 1
    · exact mat_eq_of_upper (Or.inl rfl) hH1 hH2
        (fun r c hlt => hcoord (.upper r c hlt) trivial) (fun h => by cases h)
    · exact mat_eq_of_upper hε hx.2.1 hy.2.1 (fun r c hlt => hcoord (.lowerOff r c hlt) trivial)
        (fun hneg => diag_eq_of_ne_ref ref (hx.2.2 hneg) (hy.2.2 hneg) (fun s hs => hcoord (.lowerDiag s hs) hneg))
end CliffordOddStep22c
namespace CliffordOddStep22d
open CliffordOdd
open CliffordOdd.CliffordOddStep01
open CliffordOdd.CliffordOddStep01.CliffordOddStep02
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05
open CliffordOddStep19
open CliffordOddStep20a1
open CliffordOddStep21a
open CliffordOddStep21b
open CliffordOddStep22a
open CliffordOddStep22b
open CliffordOddStep22c

def synthByListing {m k : Nat} (ε : Int) (ref : Fin m)
    (B : BasisListing ε ref k) (coeff : Nat → Int) : BlockHD m :=
  blockSum k (fun i => blockScale (coeff i) (basisVec ε ref (B.tag i)))

theorem synthByListing_isAdmissible {m k : Nat} {ε : Int} (hε : ε = 1 ∨ ε = -1)
    (ref : Fin m) (B : BasisListing ε ref k) (coeff : Nat → Int) :
    IsAdmissibleBlock ε (synthByListing ε ref B coeff) := by
  let gen : BlockHD m → Prop := fun y => ∃ i, i < k ∧ y = basisVec ε ref (B.tag i)
  apply inDyadicLie_sound hε (gen := gen)
  · rintro _ ⟨i, hi, rfl⟩
    exact basisVec_isAdmissible hε ref (B.tag i) (B.valid i hi)
  · exact blockSum_mem k _ (fun i hi =>
      InDyadicLie.smul (coeff i) (InDyadicLie.ofGen ⟨i, hi, rfl⟩))

theorem eq_synth_extractCoord {m k : Nat} {ε : Int} (hε : ε = 1 ∨ ε = -1)
    (ref : Fin m) (B : BasisListing ε ref k) {x : BlockHD m}
    (hx : IsAdmissibleBlock ε x) :
    x = synthByListing ε ref B (fun i => extractCoord x (B.tag i)) := by
  apply eq_of_extractCoord_eq hε ref hx
    (synthByListing_isAdmissible hε ref B (fun i => extractCoord x (B.tag i)))
  intro t ht
  rcases B.surj t ht with ⟨j, hj, rfl⟩
  exact (extractCoord_linear_comb hε ref B.tag B.inj
    (fun i => extractCoord x (B.tag i)) hj).symm

theorem coeff_eq_extractCoord_of_eq {m k j : Nat} {ε : Int}
    (hε : ε = 1 ∨ ε = -1) (ref : Fin m) (B : BasisListing ε ref k)
    {x : BlockHD m} (hx : IsAdmissibleBlock ε x) (coeff : Nat → Int)
    (hrep : x = synthByListing ε ref B coeff) (hj : j < k) :
    coeff j = extractCoord x (B.tag j) :=
  basis_coeff_unique hε ref B.tag B.inj coeff (fun i => extractCoord x (B.tag i))
    (hrep.symm.trans (eq_synth_extractCoord hε ref B hx)) j hj

end CliffordOddStep22d
namespace CliffordOddStep23a
open CliffordOdd
open CliffordOdd.CliffordOddStep01
open CliffordOdd.CliffordOddStep01.CliffordOddStep02
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06.CliffordOddStep07.CliffordOddStep08.CliffordOddStep09
open CliffordOddStep19
open CliffordOddStep20a1
open CliffordOddStep21a
open CliffordOddStep21b

def triNum (q : Nat) : Nat := q * (q - 1) / 2

def triIdx (p q : Nat) : Nat := triNum q + p

theorem triNum_eq_skewParamCount (m : Nat) : triNum m = skewParamCount m := rfl

theorem triNum_succ (q : Nat) : triNum (q + 1) = triNum q + q := by
  cases q with
  | zero => rfl
  | succ r =>
      rcases even_mul_succ r with ⟨t, ht⟩
      have h1 : (r + 2) * (r + 1) = 2 * (t + (r + 1)) := by
        calc
          (r + 2) * (r + 1) = r * (r + 1) + 2 * (r + 1) := Nat.add_mul r 2 (r + 1)
          _ = 2 * (t + (r + 1)) := by rw [ht]; omega
      have h2 : (r + 1) * r = 2 * t := by rw [Nat.mul_comm (r + 1) r]; exact ht
      dsimp only [triNum]
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel, h1, h2]
      omega

theorem triNum_mono {a b : Nat} (hab : a ≤ b) : triNum a ≤ triNum b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step k _ ih => rw [triNum_succ k]; omega

theorem triIdx_lt {p q m : Nat} (hpq : p < q) (hqm : q < m) :
    triIdx p q < triNum m := by
  dsimp only [triIdx]
  have h1 : triNum q + p < triNum (q + 1) := by
    rw [triNum_succ q]; omega
  exact Nat.lt_of_lt_of_le h1 (triNum_mono hqm)

end CliffordOddStep23a
namespace CliffordOddStep23b
open CliffordOdd
open CliffordOddStep23a

theorem triIdx_inj {p₁ q₁ p₂ q₂ : Nat}
    (h₁ : p₁ < q₁) (h₂ : p₂ < q₂)
    (heq : triIdx p₁ q₁ = triIdx p₂ q₂) : p₁ = p₂ ∧ q₁ = q₂ := by
  have hq : q₁ = q₂ := by
    by_cases hlt : q₁ < q₂
    · have hb : triIdx p₁ q₁ < triNum q₂ := triIdx_lt h₁ hlt
      dsimp only [triIdx] at hb heq; omega
    · by_cases hgt : q₂ < q₁
      · have hb : triIdx p₂ q₂ < triNum q₁ := triIdx_lt h₂ hgt
        dsimp only [triIdx] at hb heq; omega
      · omega
  subst hq
  dsimp only [triIdx] at heq
  exact ⟨by omega, rfl⟩

/-- Вычислимая распаковка индекса `i < triNum m` в пару `(p, q)` с `p < q < m`. -/
def triUnpackBound : Nat → Nat → Nat × Nat
  | 0, _ => (0, 1)
  | m + 1, i =>
      if i < triNum m then triUnpackBound m i
      else (i - triNum m, m)

theorem triUnpackBound_spec : ∀ (m i : Nat), i < triNum m →
    let pq := triUnpackBound m i
    pq.1 < pq.2 ∧ pq.2 < m ∧ triIdx pq.1 pq.2 = i
  | 0, _, hi => by cases hi
  | m + 1, i, hi => by
      dsimp only [triUnpackBound]
      by_cases hlt : i < triNum m
      · rw [if_pos hlt]
        rcases triUnpackBound_spec m i hlt with ⟨hpq, hqm, hidx⟩
        exact ⟨hpq, by omega, hidx⟩
      · rw [if_neg hlt]
        rw [triNum_succ m] at hi
        refine ⟨by omega, by omega, ?_⟩
        dsimp only [triIdx]; omega

end CliffordOddStep23b
namespace CliffordOddStep23d
open CliffordOdd
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06.CliffordOddStep07.CliffordOddStep08.CliffordOddStep09
open CliffordOddStep19
open CliffordOddStep21b
open CliffordOddStep23a
open CliffordOddStep23b

theorem upper_ext {m : Nat} {ref p₁ q₁ p₂ q₂ : Fin m}
    {h₁ : p₁.val < q₁.val} {h₂ : p₂.val < q₂.val}
    (hp : p₁.val = p₂.val) (hq : q₁.val = q₂.val) :
    (BasisTag.upper p₁ q₁ h₁ : BasisTag m ref) = BasisTag.upper p₂ q₂ h₂ := by
  have ep : p₁ = p₂ := Fin.ext hp
  have eq' : q₁ = q₂ := Fin.ext hq
  subst ep; subst eq'; rfl

theorem lowerOff_ext {m : Nat} {ref p₁ q₁ p₂ q₂ : Fin m}
    {h₁ : p₁.val < q₁.val} {h₂ : p₂.val < q₂.val}
    (hp : p₁.val = p₂.val) (hq : q₁.val = q₂.val) :
    (BasisTag.lowerOff p₁ q₁ h₁ : BasisTag m ref) = BasisTag.lowerOff p₂ q₂ h₂ := by
  have ep : p₁ = p₂ := Fin.ext hp
  have eq' : q₁ = q₂ := Fin.ext hq
  subst ep; subst eq'; rfl

def tagEpsOne {m : Nat} (ref : Fin m) (hm : 2 ≤ m) (i : Nat) : BasisTag m ref :=
  let _ := ref
  if h1 : i < triNum m then
    .upper ⟨(triUnpackBound m i).1,
        Nat.lt_trans (triUnpackBound_spec m i h1).1 (triUnpackBound_spec m i h1).2.1⟩
      ⟨(triUnpackBound m i).2, (triUnpackBound_spec m i h1).2.1⟩
      (triUnpackBound_spec m i h1).1
  else if h2 : i - triNum m < triNum m then
    .lowerOff ⟨(triUnpackBound m (i - triNum m)).1,
        Nat.lt_trans (triUnpackBound_spec m (i - triNum m) h2).1
          (triUnpackBound_spec m (i - triNum m) h2).2.1⟩
      ⟨(triUnpackBound m (i - triNum m)).2, (triUnpackBound_spec m (i - triNum m) h2).2.1⟩
      (triUnpackBound_spec m (i - triNum m) h2).1
  else
    .upper ⟨0, by omega⟩ ⟨1, by omega⟩ Nat.zero_lt_one

theorem lowerDiag_ext {m : Nat} {ref s₁ s₂ : Fin m}
    {h₁ : s₁ ≠ ref} {h₂ : s₂ ≠ ref} (hs : s₁.val = s₂.val) :
    (BasisTag.lowerDiag s₁ h₁ : BasisTag m ref) = BasisTag.lowerDiag s₂ h₂ := by
  have es : s₁ = s₂ := Fin.ext hs
  subst es; rfl

def skipRefVal {m : Nat} (ref : Fin m) (d : Nat) : Nat :=
  if d < ref.val then d else d + 1

def unskipRefVal {m : Nat} (ref s : Fin m) : Nat :=
  if s.val < ref.val then s.val else s.val - 1

theorem skipRefVal_lt {m : Nat} (ref : Fin m) {d : Nat} (hd : d < m - 1) :
    skipRefVal ref d < m := by
  dsimp only [skipRefVal]
  by_cases h : d < ref.val
  · rw [ite_eq_left h]; omega
  · rw [ite_eq_right h]; omega

theorem skipRefVal_ne {m : Nat} (ref : Fin m) (d : Nat) :
    skipRefVal ref d ≠ ref.val := by
  dsimp only [skipRefVal]
  by_cases h : d < ref.val
  · rw [ite_eq_left h]; omega
  · rw [ite_eq_right h]; omega


theorem skipRefVal_strictMono {m : Nat} (ref : Fin m) {d₁ d₂ : Nat}
    (hlt : d₁ < d₂) : skipRefVal ref d₁ < skipRefVal ref d₂ := by
  dsimp only [skipRefVal]
  by_cases h1 : d₁ < ref.val <;> by_cases h2 : d₂ < ref.val
  · rw [ite_eq_left h1, ite_eq_left h2]; omega
  · rw [ite_eq_left h1, ite_eq_right h2]; omega
  · rw [ite_eq_right h1, ite_eq_left h2]; omega
  · rw [ite_eq_right h1, ite_eq_right h2]; omega

theorem skipRefVal_inj {m : Nat} (ref : Fin m) {d₁ d₂ : Nat}
    (heq : skipRefVal ref d₁ = skipRefVal ref d₂) : d₁ = d₂ := by
  by_cases h1 : d₁ < d₂
  · have hlt := skipRefVal_strictMono ref h1; omega
  · by_cases h2 : d₂ < d₁
    · have hlt := skipRefVal_strictMono ref h2; omega
    · omega

theorem unskip_skip {m : Nat} (ref s : Fin m) {d : Nat}
    (hs : s.val = skipRefVal ref d) : unskipRefVal ref s = d := by
  dsimp only [unskipRefVal]
  rw [hs]
  by_cases h : d < ref.val
  · have hv : skipRefVal ref d = d := by dsimp only [skipRefVal]; rw [ite_eq_left h]
    rw [hv, ite_eq_left h]
  · have hv : skipRefVal ref d = d + 1 := by dsimp only [skipRefVal]; rw [ite_eq_right h]
    have hge : ¬(d + 1 < ref.val) := by omega
    rw [hv, ite_eq_right hge]; omega

theorem skip_unskip {m : Nat} (ref s : Fin m) (hs : s ≠ ref) :
    unskipRefVal ref s < m - 1 ∧ skipRefVal ref (unskipRefVal ref s) = s.val := by
  have hsLt : s.val < m := s.isLt
  have hrLt : ref.val < m := ref.isLt
  have hne : s.val ≠ ref.val := fun h => hs (Fin.ext h)
  by_cases h : s.val < ref.val
  · have hu : unskipRefVal ref s = s.val := by dsimp only [unskipRefVal]; rw [ite_eq_left h]
    rw [hu]
    refine ⟨by omega, ?_⟩
    dsimp only [skipRefVal]; rw [ite_eq_left h]
  · have hgt : ref.val < s.val := by omega
    have hu : unskipRefVal ref s = s.val - 1 := by dsimp only [unskipRefVal]; rw [ite_eq_right h]
    have hge : ¬(s.val - 1 < ref.val) := by omega
    rw [hu]
    refine ⟨by omega, ?_⟩
    dsimp only [skipRefVal]; rw [ite_eq_right hge]; omega

theorem dim_eps_neg_one_split {m : Nat} (hm : 1 ≤ m) :
    m * m - 1 = (triNum m + triNum m) + (m - 1) := by
  have h1 : triNum m + triNum m = m * (m - 1) := by
    rw [triNum_eq_skewParamCount]; exact dim_eps_one_eq m
  have h2 : m * (m - 1) + m = m * m := by
    calc
      m * (m - 1) + m = m * (m - 1) + m * 1 := by rw [Nat.mul_one]
      _ = m * ((m - 1) + 1) := (Nat.mul_add m (m - 1) 1).symm
      _ = m * m := by rw [Nat.sub_add_cancel hm]
  omega

def tagEpsNegOne {m : Nat} (ref : Fin m) (hm : 2 ≤ m) (i : Nat) : BasisTag m ref :=
  if i < triNum m + triNum m then
    tagEpsOne ref hm i
  else if hd : i - (triNum m + triNum m) < m - 1 then
    let d := i - (triNum m + triNum m)
    .lowerDiag ⟨skipRefVal ref d, skipRefVal_lt ref hd⟩
      (fun h => skipRefVal_ne ref d (congrArg Fin.val h))
  else
    .upper ⟨0, by omega⟩ ⟨1, by omega⟩ Nat.zero_lt_one

theorem tagEpsOne_ne_lowerDiag {m : Nat} (ref : Fin m) (hm : 2 ≤ m)
    (i : Nat) (s : Fin m) (hs : s ≠ ref) :
    tagEpsOne ref hm i ≠ .lowerDiag s hs := by
  dsimp only [tagEpsOne]
  by_cases h1 : i < triNum m
  · rw [dite_eq_left h1]; intro h; cases h
  · rw [dite_eq_right h1]
    by_cases h2 : i - triNum m < triNum m
    · rw [dite_eq_left h2]; intro h; cases h
    · rw [dite_eq_right h2]; intro h; cases h

def listingEpsNegOne {m : Nat} (ref : Fin m) (hm : 2 ≤ m) :
    BasisListing (-1) ref (m * m - 1) where
  tag := tagEpsNegOne ref hm
  valid i _ := by
    dsimp only [tagEpsNegOne]
    by_cases h1 : i < triNum m + triNum m
    · rw [ite_eq_left h1]; dsimp only [tagEpsOne]
      by_cases ha : i < triNum m
      · rw [dite_eq_left ha]; trivial
      · rw [dite_eq_right ha]
        by_cases hb : i - triNum m < triNum m
        · rw [dite_eq_left hb]; trivial
        · rw [dite_eq_right hb]; trivial
    · rw [ite_eq_right h1]
      by_cases hd : i - (triNum m + triNum m) < m - 1
      · rw [dite_eq_left hd]; rfl
      · rw [dite_eq_right hd]; trivial
  inj i j hi hj heq := by
    have hsplit := dim_eps_neg_one_split (m := m) (by omega)
    rw [hsplit] at hi hj; dsimp only [tagEpsNegOne] at heq
    by_cases hi1 : i < triNum m + triNum m <;> by_cases hj1 : j < triNum m + triNum m
    · rw [ite_eq_left hi1, ite_eq_left hj1] at heq; dsimp only [tagEpsOne] at heq
      by_cases ia : i < triNum m <;> by_cases ja : j < triNum m
      · rw [dite_eq_left ia, dite_eq_left ja] at heq; injection heq with hp hq
        have h1 : (triUnpackBound m i).1 = (triUnpackBound m j).1 := congrArg Fin.val hp
        have h2 : (triUnpackBound m i).2 = (triUnpackBound m j).2 := congrArg Fin.val hq
        rw [← (triUnpackBound_spec m i ia).2.2, ← (triUnpackBound_spec m j ja).2.2, h1, h2]
      · have jb : j - triNum m < triNum m := by omega
        rw [dite_eq_left ia, dite_eq_right ja, dite_eq_left jb] at heq; cases heq
      · have ib : i - triNum m < triNum m := by omega
        rw [dite_eq_right ia, dite_eq_left ib, dite_eq_left ja] at heq; cases heq
      · have ib : i - triNum m < triNum m := by omega
        have jb : j - triNum m < triNum m := by omega
        rw [dite_eq_right ia, dite_eq_left ib, dite_eq_right ja, dite_eq_left jb] at heq
        injection heq with hp hq
        have h1 : (triUnpackBound m (i - triNum m)).1 = (triUnpackBound m (j - triNum m)).1 :=
          congrArg Fin.val hp
        have h2 : (triUnpackBound m (i - triNum m)).2 = (triUnpackBound m (j - triNum m)).2 :=
          congrArg Fin.val hq
        have hs : i - triNum m = j - triNum m := by
          rw [← (triUnpackBound_spec m (i - triNum m) ib).2.2,
              ← (triUnpackBound_spec m (j - triNum m) jb).2.2, h1, h2]
        omega
    · have hjd : j - (triNum m + triNum m) < m - 1 := by omega
      rw [ite_eq_left hi1, ite_eq_right hj1, dite_eq_left hjd] at heq
      exact False.elim (tagEpsOne_ne_lowerDiag ref hm i _ _ heq)
    · have hid : i - (triNum m + triNum m) < m - 1 := by omega
      rw [ite_eq_right hi1, dite_eq_left hid, ite_eq_left hj1] at heq
      exact False.elim (tagEpsOne_ne_lowerDiag ref hm j _ _ heq.symm)
    · have hid : i - (triNum m + triNum m) < m - 1 := by omega
      have hjd : j - (triNum m + triNum m) < m - 1 := by omega
      rw [ite_eq_right hi1, dite_eq_left hid, ite_eq_right hj1, dite_eq_left hjd] at heq
      injection heq with hs
      have hdiff := skipRefVal_inj ref (congrArg Fin.val hs)
      omega
  surj t _ := by
    have hsplit := dim_eps_neg_one_split (m := m) (by omega)
    cases t with
    | upper p q hpq =>
        have hlt := triIdx_lt hpq q.isLt
        have hlt2 : triIdx p.val q.val < triNum m + triNum m := by omega
        refine ⟨triIdx p.val q.val, by rw [hsplit]; omega, ?_⟩
        dsimp only [tagEpsNegOne]; rw [ite_eq_left hlt2]
        dsimp only [tagEpsOne]; rw [dite_eq_left hlt]
        have hs := triUnpackBound_spec m (triIdx p.val q.val) hlt
        rcases triIdx_inj hs.1 hpq hs.2.2 with ⟨hp, hq⟩
        exact upper_ext hp hq
    | lowerOff p q hpq =>
        have hlt := triIdx_lt hpq q.isLt
        let idx := triNum m + triIdx p.val q.val
        have hidx1 : idx < triNum m + triNum m := by dsimp only [idx]; omega
        have hidx2 : ¬(idx < triNum m) := by dsimp only [idx]; omega
        have hsub : idx - triNum m = triIdx p.val q.val := Nat.add_sub_cancel_left _ _
        have hlt2 : idx - triNum m < triNum m := by rw [hsub]; exact hlt
        refine ⟨idx, by rw [hsplit]; dsimp only [idx]; omega, ?_⟩
        dsimp only [tagEpsNegOne]; rw [ite_eq_left hidx1]
        dsimp only [tagEpsOne]; rw [dite_eq_right hidx2, dite_eq_left hlt2]
        have hs := triUnpackBound_spec m (idx - triNum m) hlt2
        rcases triIdx_inj hs.1 hpq (hs.2.2.trans hsub) with ⟨hp, hq⟩
        exact lowerOff_ext hp hq
    | lowerDiag s hs =>
        rcases skip_unskip ref s hs with ⟨hd, hskip⟩
        let idx := (triNum m + triNum m) + unskipRefVal ref s
        have hnot : ¬(idx < triNum m + triNum m) := by dsimp only [idx]; omega
        have hsub : idx - (triNum m + triNum m) = unskipRefVal ref s := Nat.add_sub_cancel_left _ _
        have hd' : idx - (triNum m + triNum m) < m - 1 := by rw [hsub]; exact hd
        refine ⟨idx, by rw [hsplit]; dsimp only [idx]; omega, ?_⟩
        dsimp only [tagEpsNegOne]; rw [ite_eq_right hnot, dite_eq_left hd']
        apply lowerDiag_ext
        change skipRefVal ref (idx - (triNum m + triNum m)) = s.val
        rw [hsub]; exact hskip

#print axioms listingEpsNegOne
def listingEpsOne {m : Nat} (ref : Fin m) (hm : 2 ≤ m) :
    BasisListing 1 ref (m * (m - 1)) where
  tag := tagEpsOne ref hm
  valid i _ := by
    dsimp only [tagEpsOne]
    if ha : i < triNum m then
      rw [dite_eq_left ha]; trivial
    else
      rw [dite_eq_right ha]
      if hb : i - triNum m < triNum m then
        rw [dite_eq_left hb]; trivial
      else
        rw [dite_eq_right hb]; trivial
  inj i j hi hj heq := by
    have hdim : triNum m + triNum m = m * (m - 1) := by
      rw [triNum_eq_skewParamCount]; exact dim_eps_one_eq m
    rw [← hdim] at hi hj
    dsimp only [tagEpsOne] at heq
    if ia : i < triNum m then
      if ja : j < triNum m then
        rw [dite_eq_left ia, dite_eq_left ja] at heq
        injection heq with hp hq
        have h1 : (triUnpackBound m i).1 = (triUnpackBound m j).1 := congrArg Fin.val hp
        have h2 : (triUnpackBound m i).2 = (triUnpackBound m j).2 := congrArg Fin.val hq
        rw [← (triUnpackBound_spec m i ia).2.2,
            ← (triUnpackBound_spec m j ja).2.2, h1, h2]
      else
        have jb : j - triNum m < triNum m := by omega
        rw [dite_eq_left ia, dite_eq_right ja, dite_eq_left jb] at heq
        cases heq
    else
      have ib : i - triNum m < triNum m := by omega
      if ja : j < triNum m then
        rw [dite_eq_right ia, dite_eq_left ib, dite_eq_left ja] at heq
        cases heq
      else
        have jb : j - triNum m < triNum m := by omega
        rw [dite_eq_right ia, dite_eq_left ib, dite_eq_right ja, dite_eq_left jb] at heq
        injection heq with hp hq
        have h1 : (triUnpackBound m (i - triNum m)).1 =
            (triUnpackBound m (j - triNum m)).1 := congrArg Fin.val hp
        have h2 : (triUnpackBound m (i - triNum m)).2 =
            (triUnpackBound m (j - triNum m)).2 := congrArg Fin.val hq
        have hs : i - triNum m = j - triNum m := by
          rw [← (triUnpackBound_spec m (i - triNum m) ib).2.2,
              ← (triUnpackBound_spec m (j - triNum m) jb).2.2, h1, h2]
        omega
  surj t ht := by
    have hdim : triNum m + triNum m = m * (m - 1) := by
      rw [triNum_eq_skewParamCount]; exact dim_eps_one_eq m
    cases t with
    | upper p q hpq =>
        have hlt := triIdx_lt hpq q.isLt
        refine ⟨triIdx p.val q.val, by rw [← hdim]; omega, ?_⟩
        dsimp only [tagEpsOne]
        rw [dite_eq_left hlt]
        have hs := triUnpackBound_spec m (triIdx p.val q.val) hlt
        rcases triIdx_inj hs.1 hpq hs.2.2 with ⟨hp, hq⟩
        exact upper_ext hp hq
    | lowerOff p q hpq =>
        have hlt := triIdx_lt hpq q.isLt
        let idx := triNum m + triIdx p.val q.val
        have hnot : ¬(idx < triNum m) := by dsimp only [idx]; omega
        have hsub : idx - triNum m = triIdx p.val q.val := Nat.add_sub_cancel_left _ _
        have hlt2 : idx - triNum m < triNum m := by rw [hsub]; exact hlt
        refine ⟨idx, by rw [← hdim]; dsimp only [idx]; omega, ?_⟩
        dsimp only [tagEpsOne]
        rw [dite_eq_right hnot, dite_eq_left hlt2]
        have hs := triUnpackBound_spec m (idx - triNum m) hlt2
        rcases triIdx_inj hs.1 hpq (hs.2.2.trans hsub) with ⟨hp, hq⟩
        exact lowerOff_ext hp hq
    | lowerDiag _ _ =>
        dsimp only [IsValidTag] at ht
        omega

#print axioms listingEpsOne
end CliffordOddStep23d




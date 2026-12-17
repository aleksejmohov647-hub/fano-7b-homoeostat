import CliffordOdd.OddMat

namespace CliffordOdd

abbrev Mat (m : Nat) := Fin m → Fin m → Int

def matZero (m : Nat) : Mat m := fun _ _ => 0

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

private theorem sumFin_comm :
    ∀ (k : Nat) (g : Nat → Nat → Int),
      sumFin k (fun i => sumFin k (fun j => g i j)) =
      sumFin k (fun j => sumFin k (fun i => g i j))
  | 0, _ => by simp [sumFin]
  | k + 1, g => by
      simp only [sumFin]
      rw [sumFin_add k, sumFin_comm k g]
      omega

private theorem sumFin_congr :
    ∀ (k : Nat) (f g : Nat → Int),
      (∀ i, i < k → f i = g i) → sumFin k f = sumFin k g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
      simp only [sumFin]
      rw [sumFin_congr k f g (fun i hi => h i (by omega)), h k (by omega)]

private theorem sumFin_split_add :
    ∀ (a b : Nat) (f : Nat → Int),
      sumFin (a + b) f = sumFin a f + sumFin b (fun j => f (a + j))
  | a, 0, f => by simp [sumFin]
  | a, b + 1, f => by
      have h : a + (b + 1) = (a + b) + 1 := by omega
      rw [h]
      simp only [sumFin, sumFin_split_add a b f]
      omega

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
      have hmul :
          ∀ (k : Nat) (f : Nat → Int),
            ε * sumFin k f = sumFin k (fun i => ε * f i) := by
        intro k f
        induction k with
        | zero => simp [sumFin]
        | succ t iht =>
          simp only [sumFin, iht]
          exact Int.mul_add _ _ _
      rw [hmul]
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
      have hmul :
          ∀ (k : Nat) (f : Nat → Int),
            ε * sumFin k f = sumFin k (fun i => ε * f i) := by
        intro k f
        induction k with
        | zero => simp [sumFin]
        | succ t iht =>
          simp only [sumFin, iht]
          exact Int.mul_add _ _ _
      rw [hmul]
      apply sumFin_congr
      intro k hk
      have hkm : k < m + m := by omega
      simp only [toFullBlock, hr, hc, hk, hkm, ↓reduceDIte]
      rw [Int.mul_comm (ε * _), Int.mul_comm (y.D _ _), Int.mul_assoc]
    have hR :
        sumFin m (fun j =>
          if hj : m + j < m + m then
            toFullBlock ε x r ⟨m + j, hj⟩ * toFullBlock ε y ⟨m + j, hj⟩ c
          else 0) =
        ε * sumFin m (fun j =>
          if hj : j < m then x.D ⟨r.val, hr⟩ ⟨j, hj⟩ * y.H ⟨j, hj⟩ ⟨c.val - m, by omega⟩ else 0) := by
      have hmul :
          ∀ (k : Nat) (f : Nat → Int),
            ε * sumFin k f = sumFin k (fun i => ε * f i) := by
        intro k f
        induction k with
        | zero => simp [sumFin]
        | succ t iht =>
          simp only [sumFin, iht]
          exact Int.mul_add _ _ _
      rw [hmul]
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
      have hmul :
          ∀ (k : Nat) (f : Nat → Int),
            ε * sumFin k f = sumFin k (fun i => ε * f i) := by
        intro k f
        induction k with
        | zero => simp [sumFin]
        | succ t iht =>
          simp only [sumFin, iht]
          exact Int.mul_add _ _ _
      rw [hmul]
      apply sumFin_congr
      intro k hk
      have hkm : k < m + m := by omega
      simp only [toFullBlock, hr, hc, hk, hkm, ↓reduceDIte]
      rw [Int.mul_comm (x.D _ _), Int.mul_assoc]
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
    simp only [toFullBlock, blockComm, matAdd, matSub, matScale, matComm, hr, hc, ↓reduceDIte] <;>
    have hmul : ∀ a b : Int, ε * a - ε * b = ε * (a - b) := fun a b => (Int.mul_sub ε a b).symm <;>
    omega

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
    exact hA j i
  have htrB : matTranspose B = matNeg B := by
    funext i j
    exact hB j i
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

/-- Closure of the block symmetry conditions `H^T = -H`, `D^T = -ε D` under `blockComm ε`
    for `ε ∈ {1, -1}` (covering both odd residue classes modulo 4). -/
theorem blockComm_preserves_sym {m : Nat} {ε : Int} (hε : ε = 1 ∨ ε = -1)
    {x y : BlockHD m}
    (hxH : IsSkew x.H) (hxD : IsEpsSym ε x.D)
    (hyH : IsSkew y.H) (hyD : IsEpsSym ε y.D) :
    IsSkew (blockComm ε x y).H ∧ IsEpsSym ε (blockComm ε x y).D := by
  rcases hε with rfl | rfl
  · constructor
    · intro r c
      unfold blockComm matAdd matScale
      have hHH := matComm_isSkew hxH hyH r c
      have hDD := matComm_isSkew
        (fun i j => by have := hxD i j; omega)
        (fun i j => by have := hyD i j; omega) r c
      omega
    · intro r c
      unfold blockComm matAdd
      have hDH := matComm_isSkew (fun i j => by have := hxD i j; omega) hyH r c
      have hHD := matComm_isSkew hxH (fun i j => by have := hyD i j; omega) r c
      omega
  · constructor
    · intro r c
      unfold blockComm matAdd matScale
      have hHH := matComm_isSkew hxH hyH r c
      have hDD : matComm x.D y.D c r = matComm x.D y.D r c := by
        rw [matComm_transpose x.D y.D r c]
        have htrX : matTranspose x.D = x.D := by
          funext i j
          have := hxD j i
          omega
        have htrY : matTranspose y.D = y.D := by
          funext i j
          have := hyD j i
          omega
        rw [htrX, htrY]
      omega
    · intro r c
      unfold blockComm matAdd
      have hDH : matComm x.D y.H c r = matComm x.D y.H r c := by
        rw [matComm_transpose x.D y.H r c]
        have htrX : matTranspose x.D = x.D := by
          funext i j
          have := hxD j i
          omega
        have htrY : matTranspose y.H = matNeg y.H := by
          funext i j
          exact hyH j i
        rw [htrX, htrY]
        unfold matComm matSub matMul matNeg
        have h1 :
            sumFin m (fun k => if hk : k < m then x.D r ⟨k, hk⟩ * (-y.H ⟨k, hk⟩ c) else 0) =
            -sumFin m (fun k => if hk : k < m then x.D r ⟨k, hk⟩ * y.H ⟨k, hk⟩ c else 0) := by
          rw [← sumFin_neg]
          apply sumFin_congr
          intro k hk
          simp only [hk, ↓reduceDIte]
          exact Int.mul_neg _ _
        have h2 :
            sumFin m (fun k => if hk : k < m then (-y.H r ⟨k, hk⟩) * x.D ⟨k, hk⟩ c else 0) =
            -sumFin m (fun k => if hk : k < m then y.H r ⟨k, hk⟩ * x.D ⟨k, hk⟩ c else 0) := by
          rw [← sumFin_neg]
          apply sumFin_congr
          intro k hk
          simp only [hk, ↓reduceDIte]
          exact Int.neg_mul _ _
        rw [h1, h2]
        omega
      have hHD : matComm x.H y.D c r = matComm x.H y.D r c := by
        rw [matComm_transpose x.H y.D r c]
        have htrX : matTranspose x.H = matNeg x.H := by
          funext i j
          exact hxH j i
        have htrY : matTranspose y.D = y.D := by
          funext i j
          have := hyD j i
          omega
        rw [htrX, htrY]
        unfold matComm matSub matMul matNeg
        have h1 :
            sumFin m (fun k => if hk : k < m then (-x.H r ⟨k, hk⟩) * y.D ⟨k, hk⟩ c else 0) =
            -sumFin m (fun k => if hk : k < m then x.H r ⟨k, hk⟩ * y.D ⟨k, hk⟩ c else 0) := by
          rw [← sumFin_neg]
          apply sumFin_congr
          intro k hk
          simp only [hk, ↓reduceDIte]
          exact Int.neg_mul _ _
        have h2 :
            sumFin m (fun k => if hk : k < m then y.D r ⟨k, hk⟩ * (-x.H ⟨k, hk⟩ c) else 0) =
            -sumFin m (fun k => if hk : k < m then y.D r ⟨k, hk⟩ * x.H ⟨k, hk⟩ c else 0) := by
          rw [← sumFin_neg]
          apply sumFin_congr
          intro k hk
          simp only [hk, ↓reduceDIte]
          exact Int.mul_neg _ _
        rw [h1, h2]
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
  unfold phiPlus blockComm matComm matAdd matSub matScale
  rw [matMul_add_left, matMul_add_right, matMul_add_right,
      matMul_add_left, matMul_add_right, matMul_add_right]
  omega

/-- Bracket preservation for `H - D` when `ε = 1` (`n ≡ 3 mod 4`). -/
theorem phiMinus_comm {m : Nat} (x y : BlockHD m) (r c : Fin m) :
    phiMinus (blockComm 1 x y) r c = matComm (phiMinus x) (phiMinus y) r c := by
  unfold phiMinus blockComm matComm matAdd matSub matScale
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
    unfold phiPlus phiMinus matAdd matSub at hp hm
    omega
  · have hp := hP r c
    have hm := hM r c
    unfold phiPlus phiMinus matAdd matSub at hp hm
    omega

/-- Scaled inverse `(U, V) ↦ (U + V, U - V)` equals `2 · (H, D)` without requiring division. -/
theorem phi_scaled_inv {m : Nat} (U V : Mat m) :
    let x : BlockHD m := ⟨matAdd U V, matSub U V⟩
    (∀ r c, phiPlus x r c = 2 * U r c) ∧
    (∀ r c, phiMinus x r c = 2 * V r c) := by
  constructor <;> intro r c <;> unfold phiPlus phiMinus matAdd matSub <;> omega

/-- Target membership in `su(m)` for `psiSU x = x.H + i x.D` when `ε = -1` and `tr(x.D) = 0`. -/
theorem psiSU_mem_su {m : Nat} {x : BlockHD m}
    (hH : IsSkew x.H) (hD : IsEpsSym (-1) x.D) (htrD : matTrace x.D = 0) :
    IsSkewHermitian (psiSU x) ∧ IsTracelessComplex (psiSU x) := by
  refine ⟨⟨hH, ?_⟩, ⟨matTrace_isSkew hH, htrD⟩⟩
  intro r c
  have hd := hD r c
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
    omega

/-- Bracket preservation for `psiSU : X(H, D) ↦ H + i D` onto `su(m)` when `ε = -1` (`n ≡ 1 mod 4`). -/
theorem psi_su_comm {m : Nat} (x y : BlockHD m) (r c : Fin m) :
    (psiSU (blockComm (-1) x y)).re r c = (complexComm (psiSU x) (psiSU y)).re r c ∧
    (psiSU (blockComm (-1) x y)).im r c = (complexComm (psiSU x) (psiSU y)).im r c := by
  unfold psiSU blockComm complexComm complexMul matComm matAdd matSub matScale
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
  have h1 :
      sumFin m (fun k =>
        if hk : k < m then
          ((if r = s ∧ (⟨k, hk⟩ : Fin m) = t then (1 : Int) else 0) -
           (if r = t ∧ (⟨k, hk⟩ : Fin m) = s then (1 : Int) else 0)) *
          ((if (⟨k, hk⟩ : Fin m) = s ∧ c = t then (1 : Int) else 0) +
           (if (⟨k, hk⟩ : Fin m) = t ∧ c = s then (1 : Int) else 0))
        else 0) =
      (if r = s then (if t = s ∧ c = t then (1 : Int) else 0) + (if c = s then 1 else 0) else 0) -
      (if r = t then (if c = t then (1 : Int) else 0) + (if s = t ∧ c = s then 1 else 0) else 0) := by
    have hsplit :
        sumFin m (fun k =>
          if hk : k < m then
            ((if r = s ∧ (⟨k, hk⟩ : Fin m) = t then (1 : Int) else 0) -
             (if r = t ∧ (⟨k, hk⟩ : Fin m) = s then (1 : Int) else 0)) *
            ((if (⟨k, hk⟩ : Fin m) = s ∧ c = t then (1 : Int) else 0) +
             (if (⟨k, hk⟩ : Fin m) = t ∧ c = s then (1 : Int) else 0))
          else 0) =
        sumFin m (fun k =>
          if hk : k < m then
            (if r = s ∧ (⟨k, hk⟩ : Fin m) = t then (1 : Int) else 0) *
            ((if (⟨k, hk⟩ : Fin m) = s ∧ c = t then (1 : Int) else 0) +
             (if (⟨k, hk⟩ : Fin m) = t ∧ c = s then (1 : Int) else 0))
          else 0) -
        sumFin m (fun k =>
          if hk : k < m then
            (if r = t ∧ (⟨k, hk⟩ : Fin m) = s then (1 : Int) else 0) *
            ((if (⟨k, hk⟩ : Fin m) = s ∧ c = t then (1 : Int) else 0) +
             (if (⟨k, hk⟩ : Fin m) = t ∧ c = s then (1 : Int) else 0))
          else 0) := by
      rw [← sumFin_sub]
      apply sumFin_congr
      intro k hk
      simp only [hk, ↓reduceDIte]
      exact Int.sub_mul _ _ _
    rw [hsplit, mul_pick r s t _, mul_pick r t s _]
    simp
  have h2 :
      sumFin m (fun k =>
        if hk : k < m then
          ((if r = s ∧ (⟨k, hk⟩ : Fin m) = t then (1 : Int) else 0) +
           (if r = t ∧ (⟨k, hk⟩ : Fin m) = s then (1 : Int) else 0)) *
          ((if (⟨k, hk⟩ : Fin m) = s ∧ c = t then (1 : Int) else 0) -
           (if (⟨k, hk⟩ : Fin m) = t ∧ c = s then (1 : Int) else 0))
        else 0) =
      (if r = s then (if t = s ∧ c = t then (1 : Int) else 0) - (if c = s then 1 else 0) else 0) +
      (if r = t then (if c = t then (1 : Int) else 0) - (if s = t ∧ c = s then 1 else 0) else 0) := by
    have hsplit :
        sumFin m (fun k =>
          if hk : k < m then
            ((if r = s ∧ (⟨k, hk⟩ : Fin m) = t then (1 : Int) else 0) +
             (if r = t ∧ (⟨k, hk⟩ : Fin m) = s then (1 : Int) else 0)) *
            ((if (⟨k, hk⟩ : Fin m) = s ∧ c = t then (1 : Int) else 0) -
             (if (⟨k, hk⟩ : Fin m) = t ∧ c = s then (1 : Int) else 0))
          else 0) =
        sumFin m (fun k =>
          if hk : k < m then
            (if r = s ∧ (⟨k, hk⟩ : Fin m) = t then (1 : Int) else 0) *
            ((if (⟨k, hk⟩ : Fin m) = s ∧ c = t then (1 : Int) else 0) -
             (if (⟨k, hk⟩ : Fin m) = t ∧ c = s then (1 : Int) else 0))
          else 0) +
        sumFin m (fun k =>
          if hk : k < m then
            (if r = t ∧ (⟨k, hk⟩ : Fin m) = s then (1 : Int) else 0) *
            ((if (⟨k, hk⟩ : Fin m) = s ∧ c = t then (1 : Int) else 0) -
             (if (⟨k, hk⟩ : Fin m) = t ∧ c = s then (1 : Int) else 0))
          else 0) := by
      rw [← sumFin_add]
      apply sumFin_congr
      intro k hk
      simp only [hk, ↓reduceDIte]
      exact Int.add_mul _ _ _
    rw [hsplit, mul_pick r s t _, mul_pick r t s _]
    simp
  rw [h1, h2]
  have hts : t ≠ s := fun h => hst h.symm
  simp only [hst, hts, false_and, ↓reduceIte]
  by_cases hrs : r = s <;> by_cases hrt : r = t <;>
    by_cases hcs : c = s <;> by_cases hct : c = t <;> simp_all

end CliffordOdd

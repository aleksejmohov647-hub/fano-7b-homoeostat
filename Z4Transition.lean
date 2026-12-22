/-!
# Z4Transition (Part 1): Гиперкуб `𝔽₂ⁿ`, калибровки и 3-кограница
Автономный верифицированный модуль на чистом ядре Lean 4 (`Init`).
-/

namespace CliffordOdd.Z4Transition

abbrev CubeIdx (n : Nat) := Fin (2 ^ n)
def workDim (n : Nat) : Nat := 2 ^ n - 2
abbrev WorkIdx (n : Nat) := Fin (workDim n)

def xorIdx {n : Nat} (x y : CubeIdx n) : CubeIdx n :=
  ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow x.isLt y.isLt⟩

theorem xorIdx_assoc {n : Nat} (x y z : CubeIdx n) :
    xorIdx (xorIdx x y) z = xorIdx x (xorIdx y z) :=
  Fin.ext (Nat.xor_assoc x.val y.val z.val)

def inWorkMask {n : Nat} (x : CubeIdx n) : Bool :=
  decide (0 < x.val ∧ x.val + 1 < 2 ^ n)

def embedWork {n : Nat} (j : WorkIdx n) : CubeIdx n :=
  ⟨j.val + 1, by have hj : j.val < 2 ^ n - 2 := j.isLt; omega⟩

theorem inWorkMask_embedWork {n : Nat} (j : WorkIdx n) : inWorkMask (embedWork j) = true := by
  dsimp [inWorkMask, embedWork]; have hj : j.val < 2 ^ n - 2 := j.isLt
  simp only [decide_eq_true_eq]; omega

theorem embedWork_inj {n : Nat} {i j : WorkIdx n} (h : embedWork i = embedWork j) : i = j :=
  Fin.ext (by have hv := congrArg Fin.val h; dsimp [embedWork] at hv; omega)

def genIdx {n : Nat} (a : Fin n) : CubeIdx n :=
  ⟨2 ^ a.val, Nat.pow_lt_pow_right (by decide : 1 < 2) a.isLt⟩

def SignCochain (n : Nat) := CubeIdx n → CubeIdx n → Int
def SignGauge (n : Nat) := CubeIdx n → Int

def IsValidCochain {n : Nat} (F : SignCochain n) : Prop :=
  (∀ x y : CubeIdx n, F x y = 1 ∨ F x y = -1) ∧
  (∀ x : CubeIdx n, F ⟨0, Nat.two_pow_pos n⟩ x = 1 ∧ F x ⟨0, Nat.two_pow_pos n⟩ = 1)

def IsValidGauge {n : Nat} (s : SignGauge n) : Prop :=
  (∀ x : CubeIdx n, s x = 1 ∨ s x = -1) ∧ s ⟨0, Nat.two_pow_pos n⟩ = 1

def applyGauge {n : Nat} (s : SignGauge n) (F : SignCochain n) : SignCochain n :=
  fun x y => s x * s y * s (xorIdx x y) * F x y

def coboundary3 {n : Nat} (F : SignCochain n) (x y z : CubeIdx n) : Int :=
  F y z * F (xorIdx x y) z * F x (xorIdx y z) * F x y

theorem pm_mul {a b : Int} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem pm_sq_one {a : Int} (ha : a = 1 ∨ a = -1) : a * a = 1 := by
  rcases ha with rfl | rfl <;> rfl

theorem coboundary3_pm_one {n : Nat} {F : SignCochain n} (hF : IsValidCochain F)
    (x y z : CubeIdx n) : coboundary3 F x y z = 1 ∨ coboundary3 F x y z = -1 :=
  pm_mul (pm_mul (pm_mul (hF.1 y z) (hF.1 (xorIdx x y) z)) (hF.1 x (xorIdx y z))) (hF.1 x y)

theorem coboundary3_applyGauge {n : Nat} {s : SignGauge n} (hs : IsValidGauge s)
    (F : SignCochain n) (x y z : CubeIdx n) :
    coboundary3 (applyGauge s F) x y z = coboundary3 F x y z := by
  unfold coboundary3 applyGauge
  rw [xorIdx_assoc x y z]
  calc
    (s y * s z * s (xorIdx y z) * F y z) *
    (s (xorIdx x y) * s z * s (xorIdx x (xorIdx y z)) * F (xorIdx x y) z) *
    (s x * s (xorIdx y z) * s (xorIdx x (xorIdx y z)) * F x (xorIdx y z)) *
    (s x * s y * s (xorIdx x y) * F x y)
      = (F y z * F (xorIdx x y) z * F x (xorIdx y z) * F x y) *
        ((s x * s x) * (s y * s y) * (s z * s z) *
         (s (xorIdx x y) * s (xorIdx x y)) *
         (s (xorIdx y z) * s (xorIdx y z)) *
         (s (xorIdx x (xorIdx y z)) * s (xorIdx x (xorIdx y z)))) := by ac_rfl
    _ = (F y z * F (xorIdx x y) z * F x (xorIdx y z) * F x y) * (1 * 1 * 1 * 1 * 1 * 1) := by
      rw [pm_sq_one (hs.1 x), pm_sq_one (hs.1 y), pm_sq_one (hs.1 z),
          pm_sq_one (hs.1 (xorIdx x y)), pm_sq_one (hs.1 (xorIdx y z)),
          pm_sq_one (hs.1 (xorIdx x (xorIdx y z)))]
    _ = F y z * F (xorIdx x y) z * F x (xorIdx y z) * F x y := by simp only [Int.mul_one]

end CliffordOdd.Z4Transition

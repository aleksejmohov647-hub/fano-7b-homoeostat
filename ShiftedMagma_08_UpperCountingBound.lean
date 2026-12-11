/-
  ShiftedMagma_08_UpperCountingBound.lean
  Автономный модуль 08: Количественная верхняя граница функции распределения атомов `π_ε(N)`
  и мостовая теорема связи исключительного остатка `Exc_ε(M)` со структурной классификацией
  модуля 04 (`Ω(k) ≥ 3` без сбалансированного делителя, с выделением вырожденного сдвига `k = 1`).
  Без импортов, без Mathlib, без `sorry`, без предупреждений линтера.
-/

namespace ShiftedMagma08

/-- Коммутативная сдвиговая операция на ℕ. -/
def op (eps a b : Nat) : Nat :=
  if a ≥ b then a * b + eps * (a - b) else a * b + eps * (b - a)

def primeLoop (n d fuel : Nat) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else primeLoop n (d + 1) fuel'

def isPrimeBool (n : Nat) : Bool :=
  if n < 2 then false
  else primeLoop n 2 n

def primeCounting (X : Nat) : Nat :=
  match X with
  | 0 => 0
  | x + 1 => primeCounting x + if isPrimeBool (x + 1) then 1 else 0

def checkB (eps n cur bLim : Nat) : Bool :=
  match bLim with
  | 0 | 1 => false
  | b' + 2 =>
    if op eps cur (b' + 2) == n then true
    else checkB eps n cur (b' + 1)

def hasFactorPair (eps n a : Nat) : Bool :=
  match a with
  | 0 | 1 => false
  | a' + 2 =>
    if checkB eps n (a' + 2) n then true
    else hasFactorPair eps n (a' + 1)

def isAtomBool (eps n : Nat) : Bool :=
  decide (n ≥ 2) && !(hasFactorPair eps n n)

def countAtoms (eps N : Nat) : Nat :=
  match N with
  | 0 => 0
  | n + 1 => countAtoms eps n + if isAtomBool eps (n + 1) then 1 else 0

/-- Вычислимый предикат гармонической ветви `d`: `k` делится на `d` и `k / d` простое (`1 ≤ d ≤ ε + 1`). -/
def isHarmonicBranchHit (d k : Nat) : Bool :=
  (d ≥ 1) && (k % d == 0) && isPrimeBool (k / d)

/-- Счётчик попаданий в гармоническую ветвь `d` для `k ∈ [1, M]`: равен `π(M / d)`. -/
def branchHits (d M : Nat) : Nat :=
  match M with
  | 0 => 0
  | k + 1 => branchHits d k + if isHarmonicBranchHit d (k + 1) then 1 else 0

/-- Сумма попаданий по всем гармоническим ветвям `1 ≤ d ≤ D`. -/
def harmonicBranchesSum (D M : Nat) : Nat :=
  match D with
  | 0 => 0
  | d' + 1 => harmonicBranchesSum d' M + branchHits (d' + 1) M

/-- Классическая сумма гармоники Плана `∑_{d=1}^D π(M / d)`. -/
def piHarmonicSum (D M : Nat) : Nat :=
  match D with
  | 0 => 0
  | d' + 1 => piHarmonicSum d' M + primeCounting (M / (d' + 1))

/-- Счётчик исключительных небалансных составных атомов (`Ω(k) ≥ 3` без сбалансированного делителя,
    а также вырожденного шага `k = 1`, где `k / 1 = 1` не является простым) на отрезке `k ∈ [1, M]`. -/
def exceptionalAtomsCount (eps M : Nat) : Nat :=
  match M with
  | 0 => 0
  | k + 1 =>
    let isHarm := (List.range' 1 (eps + 1)).any fun d => isHarmonicBranchHit d (k + 1)
    let isExc := isAtomBool eps (eps * eps + (k + 1)) && !isHarm
    exceptionalAtomsCount eps k + if isExc then 1 else 0

/-- Вычислимый индикатор суммы по ветвям `1 ≤ d ≤ D` для одного элемента `x`. -/
def branchIndicatorSum (D x : Nat) : Nat :=
  match D with
  | 0 => 0
  | d' + 1 => branchIndicatorSum d' x + if isHarmonicBranchHit (d' + 1) x then 1 else 0

-- 1. Точное тождество счётчика одной гармонической ветви: `branchHits d M = primeCounting (M / d)` для `d ≥ 1`.
theorem branchHits_eq_primeCounting (d M : Nat) (hd : 1 ≤ d) :
    branchHits d M = primeCounting (M / d) := by
  induction M with
  | zero =>
    have h0 : 0 / d = 0 := Nat.zero_div d
    simp only [branchHits, h0, primeCounting]
  | succ k ih =>
    simp only [branchHits, isHarmonicBranchHit]
    have hd_dec : decide (d ≥ 1) = true := decide_eq_true hd
    simp only [hd_dec, Bool.true_and]
    by_cases hd1 : d = 1
    · subst hd1
      simp only [Nat.mod_one, beq_self_eq_true, Bool.true_and, Nat.div_one, primeCounting, ih]
    · have hd2 : 2 ≤ d := by omega
      have h1_mod : 1 % d = 1 := Nat.mod_eq_of_lt hd2
      have hmod_eq : (k + 1) % d = (k % d + 1) % d := by
        rw [Nat.add_mod k 1 d, h1_mod]
      have hlt_k : k % d < d := Nat.mod_lt k (by omega)
      by_cases hmod : (k + 1) % d = 0
      · have hbeq : ((k + 1) % d == 0) = true := beq_iff_eq.mpr hmod
        have hmod_k : k % d + 1 = d := by
          by_cases heq : k % d + 1 = d
          · exact heq
          · have hlt3 : k % d + 1 < d := by omega
            rw [Nat.mod_eq_of_lt hlt3] at hmod_eq
            omega
        have hdiv_step : (k + 1) / d = k / d + 1 := by
          have h1 : d * ((k + 1) / d) + (k + 1) % d = k + 1 := Nat.div_add_mod (k + 1) d
          have h2 : d * (k / d) + k % d = k := Nat.div_add_mod k d
          have hmul : d * ((k + 1) / d) = d * (k / d + 1) := by
            rw [Nat.mul_add, Nat.mul_one]
            omega
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) hmul
        rw [hdiv_step]
        simp only [primeCounting, hbeq, Bool.true_and, ih]
      · have hbeq : ((k + 1) % d == 0) = false := beq_eq_false_iff_ne.mpr hmod
        have hmod_k : k % d + 1 < d := by
          by_cases heq : k % d + 1 = d
          · rw [heq, Nat.mod_self] at hmod_eq
            exact absurd hmod_eq hmod
          · omega
        rw [Nat.mod_eq_of_lt hmod_k] at hmod_eq
        have hdiv_same : (k + 1) / d = k / d := by
          have h1 : d * ((k + 1) / d) + (k + 1) % d = k + 1 := Nat.div_add_mod (k + 1) d
          have h2 : d * (k / d) + k % d = k := Nat.div_add_mod k d
          have hmul : d * ((k + 1) / d) = d * (k / d) := by
            omega
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) hmul
        rw [hdiv_same]
        simp only [hbeq, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih]

-- 2. Выражение суммы гармонических ветвей через классическую функцию `π(X)`:
--    `harmonicBranchesSum D M = ∑_{d=1}^D π(M / d)`.
theorem harmonicBranchesSum_eq_piHarmonicSum (D M : Nat) :
    harmonicBranchesSum D M = piHarmonicSum D M := by
  induction D with
  | zero => rfl
  | succ d' ih =>
    simp only [harmonicBranchesSum, piHarmonicSum, ih]
    rw [branchHits_eq_primeCounting (d' + 1) M (by omega)]

-- 3. Вспомогательная лемма о принадлежности списку `List.range' start len`.
private theorem any_range'_imp_exists (P : Nat → Bool) (start len : Nat)
    (h : (List.range' start len).any P = true) :
    ∃ d, start ≤ d ∧ d < start + len ∧ P d = true := by
  induction len generalizing start with
  | zero =>
    simp only [List.range', List.any_nil] at h
    cases h
  | succ l ih =>
    simp only [List.range', List.any_cons, Bool.or_eq_true] at h
    cases h with
    | inl hp =>
      exact ⟨start, Nat.le_refl start, by omega, hp⟩
    | inr hrest =>
      rcases ih (start + 1) hrest with ⟨d, hd1, hd2, hpd⟩
      exact ⟨d, by omega, by omega, hpd⟩

-- 4. Точечное мажорирование индикатора атома суммой гармонических ветвей и исключительного остатка.
private theorem atom_indicator_le_harmonic_plus_exc (eps k : Nat) :
    (if isAtomBool eps (eps * eps + k + 1) then 1 else 0) ≤
    (if (List.range' 1 (eps + 1)).any (fun d => isHarmonicBranchHit d (k + 1)) then 1 else 0) +
    (if isAtomBool eps (eps * eps + (k + 1)) &&
        !((List.range' 1 (eps + 1)).any (fun d => isHarmonicBranchHit d (k + 1))) then 1 else 0) := by
  have hassoc : eps * eps + k + 1 = eps * eps + (k + 1) := Nat.add_assoc (eps * eps) k 1
  rw [hassoc]
  cases isAtomBool eps (eps * eps + (k + 1)) <;>
    cases (List.range' 1 (eps + 1)).any (fun d => isHarmonicBranchHit d (k + 1)) <;>
    simp

-- 5. Оценка индикатора гармонического списка сверху суммой по ветвям `1 ≤ d ≤ D`.
theorem any_range'_le_branchIndicatorSum (D x : Nat) :
    (if (List.range' 1 D).any (fun d => isHarmonicBranchHit d x) then 1 else 0) ≤
    branchIndicatorSum D x := by
  by_cases hany : (List.range' 1 D).any (fun d => isHarmonicBranchHit d x) = true
  · simp only [hany, ↓reduceIte]
    rcases any_range'_imp_exists (fun d => isHarmonicBranchHit d x) 1 D hany with ⟨d, hd1, hd2, hpd⟩
    have h_pos_of_mem : ∀ m : Nat, 1 ≤ d → d ≤ m → 1 ≤ branchIndicatorSum m x := by
      intro m h1 h2
      induction m with
      | zero => omega
      | succ m' ih =>
        simp only [branchIndicatorSum]
        by_cases heq : d = m' + 1
        · subst heq
          simp only [hpd, ↓reduceIte]
          omega
        · have ih' := ih (by omega)
          omega
    exact h_pos_of_mem D hd1 (by omega)
  · have hany_f : (List.range' 1 D).any (fun d => isHarmonicBranchHit d x) = false :=
      Bool.eq_false_iff.mpr hany
    simp only [hany_f, Bool.false_eq_true, ↓reduceIte]
    exact Nat.zero_le _

private theorem branch_step_comm (D M : Nat) :
    harmonicBranchesSum D (M + 1) = harmonicBranchesSum D M + branchIndicatorSum D (M + 1) := by
  induction D with
  | zero => rfl
  | succ d' ih =>
    simp only [harmonicBranchesSum, branchHits, branchIndicatorSum, ih]
    omega

-- 6. Промежуточная количественная граница на отрезке `[ε² + 1, ε² + M]`.
theorem shifted_atoms_le_harmonic_plus_exceptional (eps M : Nat) :
    countAtoms eps (eps * eps + M) ≤
      countAtoms eps (eps * eps) + piHarmonicSum (eps + 1) M + exceptionalAtomsCount eps M := by
  rw [← harmonicBranchesSum_eq_piHarmonicSum]
  induction M with
  | zero =>
    simp only [Nat.add_zero, exceptionalAtomsCount]
    have h0 : ∀ D : Nat, harmonicBranchesSum D 0 = 0 := by
      intro D
      induction D with
      | zero => rfl
      | succ d ih =>
        simp only [harmonicBranchesSum, branchHits, ih, Nat.add_zero]
    rw [h0 (eps + 1)]
    omega
  | succ k ih =>
    have hstep : eps * eps + (k + 1) = (eps * eps + k) + 1 := by omega
    rw [hstep]
    simp only [countAtoms, exceptionalAtomsCount]
    rw [branch_step_comm (eps + 1) k]
    have hind := atom_indicator_le_harmonic_plus_exc eps k
    have hlist := any_range'_le_branchIndicatorSum (eps + 1) (k + 1)
    omega

-- 7. ГЛАВНАЯ ТЕОРЕМА ВЕРХНЕЙ КОЛИЧЕСТВЕННОЙ ГРАНИЦЫ ДЛЯ `π_ε(N)`:
--    для любого `N ≥ ε²` выполнено:
--    `π_ε(N) ≤ π_ε(ε²) + ∑_{d=1}^{ε+1} π((N - ε²) / d) + Exc_ε(N - ε²)`.
theorem full_harmonic_asymptotic_upper_bound (eps N : Nat) (hN : eps * eps ≤ N) :
    countAtoms eps N ≤
      countAtoms eps (eps * eps) +
      piHarmonicSum (eps + 1) (N - eps * eps) +
      exceptionalAtomsCount eps (N - eps * eps) := by
  have h_eq : eps * eps + (N - eps * eps) = N := Nat.add_sub_of_le hN
  have h_bound := shifted_atoms_le_harmonic_plus_exceptional eps (N - eps * eps)
  rw [h_eq] at h_bound
  exact h_bound

-- 8. Структурно-счётчиковый мост: каждый вклад в `exceptionalAtomsCount` на шаге `k`
--    означает, что `k` НЕ представимо ни как простое `p`, ни как полупростое `d * q` (`1 ≤ d ≤ ε + 1`),
--    и при этом `ε² + k` является вычислимым атомом.
theorem exceptional_step_excludes_harmonic_branches (eps k : Nat)
    (hexc : (isAtomBool eps (eps * eps + k) &&
      !((List.range' 1 (eps + 1)).any fun d => isHarmonicBranchHit d k)) = true) :
    isAtomBool eps (eps * eps + k) = true ∧
    ∀ d, 1 ≤ d → d ≤ eps + 1 → d ∣ k → isPrimeBool (k / d) = false := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hexc
  rcases hexc with ⟨hatom, hnot_any⟩
  refine ⟨hatom, ?_⟩
  intro d hd1 hd2 hdvd
  by_cases hp : isPrimeBool (k / d) = true
  · have hmem : ∀ start len : Nat, start ≤ d → d < start + len →
        (List.range' start len).any (fun x => isHarmonicBranchHit x k) = true := by
      intro start len
      induction len generalizing start with
      | zero => intro _ hlt; omega
      | succ l ih =>
        intro h1 h2
        simp only [List.range', List.any_cons, Bool.or_eq_true]
        by_cases heq : start = d
        · subst heq
          left
          unfold isHarmonicBranchHit
          have hdec : decide (start ≥ 1) = true := decide_eq_true hd1
          have hmod : (k % start == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd)
          simp only [hdec, hmod, hp, Bool.and_self]
        · right
          exact ih (start + 1) (by omega) (by omega)
    have hany_true := hmem 1 (eps + 1) hd1 (by omega)
    rw [hany_true] at hnot_any
    cases hnot_any
  · cases hb : isPrimeBool (k / d) with
    | false => rfl
    | true => exact absurd hb hp

-- 9. Вычислительная верификация верхней формулы для `ε = 2, N = 50`:
--    проверяет согласованность счётчиков `countAtoms`, `piHarmonicSum` и `exceptionalAtomsCount`
--    (учитывая два исключительных шага на [1, 46]: вырожденный сдвиг `k = 1`, `n = 5`, и атом `k = 27`, `n = 31 = 2² + 3³`).
theorem verified_upper_bound_eps2_N50 :
    countAtoms 2 50 ≤
      countAtoms 2 4 + piHarmonicSum 3 46 + exceptionalAtomsCount 2 46 ∧
    exceptionalAtomsCount 2 46 = 2 := by
  decide

end ShiftedMagma08

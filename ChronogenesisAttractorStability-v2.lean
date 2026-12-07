/-!
### Аналитическая устойчивость асимптотического предела $\pi^*$ на полном ряде Каталана
    Самодостаточный модуль на чистом Lean 4 (`Init`), без `Mathlib` и без `sorry`.
    Отдельный файл `ChronogenesisAttractorStability.lean` в корень репозитория.

    Включает:
    • Точный сертификат частичной суммы $4^{14} L_{14}$ и остаточной массы хвоста
      $\varepsilon_{14} = 2^{27} - 4^{14} \sum_{i=1}^{14} \lambda_i = 20\,058\,300$;
    • Монотонные целочисленные оценки сверху и снизу для ненормированного собственного
      вектора $\tilde{\pi}(L_{14} + E)$ при произвольном допустимом остатке хвоста
      $E = (e_0, e_1, e_2)$ с условием $e_0 + e_1 + e_2 = \varepsilon_{14}$;
    • Точное алгебраическое тождество для суммы компонент собственного вектора:
      $Z(L) = S^2 + S \cdot L_1 - L_0 \cdot L_2$, дающее двустороннюю вилку
      $26895635648419776 \le Z(L_\infty) \le 30734167486661376$;
    • Безусловную локализацию истинного предела $\pi^*$ (без подстановки приближённого `L_star`):
      - $\pi^*_0 \in (0.2632,\; 0.5309)$
      - $\pi^*_1 \in (0.3945,\; 0.5510)$
      - $\pi^*_2 \in (0.3365,\; 0.4847)$
    • Строгую теорему отделения истинного предела $\pi^*$ от кубической точки
      mean-field $\pi_{\mathrm{MF}} \approx (0.260092, 0.452536, 0.287372)$ для любого
      допустимого хвоста $E$ ($\pi^*_0 > 0.2632 > 0.2601 > \pi_{\mathrm{MF}, 0}$).
-/

namespace Chronogenesis.AttractorStability

structure Cnt where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  deriving DecidableEq, Repr

def addCnt (A B : Cnt) : Cnt := ⟨A.c0 + B.c0, A.c1 + B.c1, A.c2 + B.c2⟩

def scaleCnt (k : Nat) (A : Cnt) : Cnt := ⟨k * A.c0, k * A.c1, k * A.c2⟩

def cntSum (A : Cnt) : Nat := A.c0 + A.c1 + A.c2

def step (A B : Cnt) : Cnt :=
  { c0 := A.c1 * B.c2 + A.c2 * B.c1
    c1 := A.c0 * B.c0 + A.c0 * B.c1 + A.c0 * B.c2 + A.c1 * B.c0 + A.c2 * B.c0
    c2 := A.c1 * B.c1 + A.c2 * B.c2 }

def linOp (L pi : Cnt) : Cnt :=
  scaleCnt 2 (step L pi)

def eigenVec (L : Cnt) : Cnt :=
  let S := cntSum L
  { c0 := L.c2 * (L.c0 + L.c1) + L.c1 * L.c1
    c1 := S * (L.c0 + L.c1)
    c2 := S * L.c1 }

theorem linOp_eigenVec_exact (L : Cnt) :
    linOp L (eigenVec L) = scaleCnt (2 * cntSum L) (eigenVec L) := by
  unfold linOp eigenVec scaleCnt step cntSum
  dsimp only
  congr 1
  · simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    omega
  · simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    omega
  · simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    omega

/-! #### 1. Точный сертификат частичной суммы L₁₄ · 4¹⁴ и массы остатка ε₁₄ -/

def convolveRev : List Cnt → List Cnt → Cnt
  | [], _ => ⟨0, 0, 0⟩
  | _, [] => ⟨0, 0, 0⟩
  | x :: xs, y :: ys => addCnt (step x y) (convolveRev xs ys)

def cntHist : Nat → List Cnt
  | 0 => []
  | 1 => [⟨0, 1, 0⟩]
  | k + 2 =>
    let prev := cntHist (k + 1)
    let next := convolveRev prev prev.reverse
    next :: prev

def cnt (n : Nat) : Cnt :=
  match cntHist n with
  | [] => ⟨0, 0, 0⟩
  | x :: _ => x

def scaledPartialL : Nat → Cnt
  | 0 => ⟨0, 0, 0⟩
  | n + 1 => addCnt (scaleCnt 4 (scaledPartialL n)) (cnt (n + 1))

def L14_scaled : Cnt := ⟨13270080, 77066704, 23822644⟩

def eps14_mass : Nat := 20058300

theorem partialL14_matches_exact :
    scaledPartialL 14 = L14_scaled ∧
    cntSum L14_scaled + eps14_mass = 2 ^ 27 := by
  decide

/-! #### 2. Монотонные оценки компонент собственного вектора на симплексе хвоста -/

def IsValidTail14 (E : Cnt) : Prop :=
  cntSum E = eps14_mass

theorem full_L_sum_exact (E : Cnt) (hE : IsValidTail14 E) :
    cntSum (addCnt L14_scaled E) = 134217728 := by
  unfold IsValidTail14 at hE
  unfold cntSum addCnt L14_scaled eps14_mass at hE ⊢
  omega

theorem eigenVec_full_component_bounds (E : Cnt) (hE : IsValidTail14 E) :
    let L_full := addCnt L14_scaled E
    let pi := eigenVec L_full
    (8091337910760512 ≤ pi.c0 ∧ pi.c0 ≤ 14277506900879312) ∧
    (12124797903306752 ≤ pi.c1 ∧ pi.c1 ≤ 14816977356849152) ∧
    (10343717915328512 ≤ pi.c2 ∧ pi.c2 ≤ 13035897368870912) := by
  have hsumE : E.c0 + E.c1 + E.c2 = 20058300 := hE
  have hS : cntSum (addCnt L14_scaled E) = 134217728 := full_L_sum_exact E hE
  dsimp only
  unfold eigenVec
  rw [hS]
  dsimp only [addCnt, L14_scaled]
  have h0_lo : 8091337910760512 ≤
      (23822644 + E.c2) * (13270080 + E.c0 + (77066704 + E.c1)) +
      (77066704 + E.c1) * (77066704 + E.c1) := by
    have p1 : 23822644 * (13270080 + 77066704) ≤
        (23822644 + E.c2) * (13270080 + E.c0 + (77066704 + E.c1)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have p2 : 77066704 * 77066704 ≤ (77066704 + E.c1) * (77066704 + E.c1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hconst : 8091337910760512 ≤
        23822644 * (13270080 + 77066704) + 77066704 * 77066704 := by decide
    omega
  have h0_hi : (23822644 + E.c2) * (13270080 + E.c0 + (77066704 + E.c1)) +
      (77066704 + E.c1) * (77066704 + E.c1) ≤ 14277506900879312 := by
    have p1 : (23822644 + E.c2) * (13270080 + E.c0 + (77066704 + E.c1)) ≤
        (23822644 + 20058300) * (13270080 + 77066704 + 20058300) :=
      Nat.mul_le_mul (by omega) (by omega)
    have p2 : (77066704 + E.c1) * (77066704 + E.c1) ≤
        (77066704 + 20058300) * (77066704 + 20058300) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hconst : (23822644 + 20058300) * (13270080 + 77066704 + 20058300) +
        (77066704 + 20058300) * (77066704 + 20058300) ≤ 14277506900879312 := by decide
    omega
  have h1_lo : 12124797903306752 ≤ 134217728 * (13270080 + E.c0 + (77066704 + E.c1)) := by
    have p1 : 134217728 * (13270080 + 77066704) ≤
        134217728 * (13270080 + E.c0 + (77066704 + E.c1)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hconst : 12124797903306752 ≤ 134217728 * (13270080 + 77066704) := by decide
    omega
  have h1_hi : 134217728 * (13270080 + E.c0 + (77066704 + E.c1)) ≤ 14816977356849152 := by
    have p1 : 134217728 * (13270080 + E.c0 + (77066704 + E.c1)) ≤
        134217728 * (13270080 + 77066704 + 20058300) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hconst : 134217728 * (13270080 + 77066704 + 20058300) ≤ 14816977356849152 := by decide
    omega
  have h2_lo : 10343717915328512 ≤ 134217728 * (77066704 + E.c1) := by
    have p1 : 134217728 * 77066704 ≤ 134217728 * (77066704 + E.c1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hconst : 10343717915328512 ≤ 134217728 * 77066704 := by decide
    omega
  have h2_hi : 134217728 * (77066704 + E.c1) ≤ 13035897368870912 := by
    have p1 : 134217728 * (77066704 + E.c1) ≤ 134217728 * (77066704 + 20058300) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hconst : 134217728 * (77066704 + 20058300) ≤ 13035897368870912 := by decide
    omega
  exact ⟨⟨h0_lo, h0_hi⟩, ⟨h1_lo, h1_hi⟩, ⟨h2_lo, h2_hi⟩⟩

/-! #### 3. Точное алгебраическое тождество суммы компонент `cntSum (eigenVec L)` -/

theorem cntSum_eigenVec_identity (L : Cnt) :
    cntSum (eigenVec L) + L.c0 * L.c2 = cntSum L * cntSum L + cntSum L * L.c1 := by
  unfold cntSum eigenVec
  dsimp only
  have h1 : (L.c0 + L.c1 + L.c2) * (L.c0 + L.c1 + L.c2) =
      L.c0 * L.c0 + L.c1 * L.c1 + L.c2 * L.c2 +
      2 * (L.c0 * L.c1) + 2 * (L.c0 * L.c2) + 2 * (L.c1 * L.c2) := by
    simp only [Nat.add_mul, Nat.mul_add]
    have c1 : L.c1 * L.c0 = L.c0 * L.c1 := Nat.mul_comm _ _
    have c2 : L.c2 * L.c0 = L.c0 * L.c2 := Nat.mul_comm _ _
    have c3 : L.c2 * L.c1 = L.c1 * L.c2 := Nat.mul_comm _ _
    rw [c1, c2, c3]
    omega
  have h2 : (L.c0 + L.c1 + L.c2) * (L.c0 + L.c1) =
      L.c0 * L.c0 + L.c1 * L.c1 + 2 * (L.c0 * L.c1) + L.c0 * L.c2 + L.c1 * L.c2 := by
    simp only [Nat.add_mul, Nat.mul_add]
    have c1 : L.c1 * L.c0 = L.c0 * L.c1 := Nat.mul_comm _ _
    have c2 : L.c2 * L.c0 = L.c0 * L.c2 := Nat.mul_comm _ _
    have c3 : L.c2 * L.c1 = L.c1 * L.c2 := Nat.mul_comm _ _
    rw [c1, c2, c3]
    omega
  have h3 : (L.c0 + L.c1 + L.c2) * L.c1 = L.c0 * L.c1 + L.c1 * L.c1 + L.c1 * L.c2 := by
    simp only [Nat.add_mul]
    have c3 : L.c2 * L.c1 = L.c1 * L.c2 := Nat.mul_comm _ _
    rw [c3]
  have h4 : L.c2 * (L.c0 + L.c1) = L.c0 * L.c2 + L.c1 * L.c2 := by
    simp only [Nat.mul_add]
    have c2 : L.c2 * L.c0 = L.c0 * L.c2 := Nat.mul_comm _ _
    have c3 : L.c2 * L.c1 = L.c1 * L.c2 := Nat.mul_comm _ _
    rw [c2, c3]
  dsimp only [cntSum]
  rw [h1, h2, h3, h4]
  omega

theorem eigenVec_full_norm_tight_bounds (E : Cnt) (hE : IsValidTail14 E) :
    let Z := cntSum (eigenVec (addCnt L14_scaled E))
    26895635648419776 ≤ Z ∧ Z ≤ 30734167486661376 := by
  have hsumE : E.c0 + E.c1 + E.c2 = 20058300 := hE
  have hS : cntSum (addCnt L14_scaled E) = 134217728 := full_L_sum_exact E hE
  have hid := cntSum_eigenVec_identity (addCnt L14_scaled E)
  rw [hS] at hid
  dsimp only [addCnt, L14_scaled] at hid ⊢
  have hprod_lo : 13270080 * 23822644 ≤ (13270080 + E.c0) * (23822644 + E.c2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hprod_hi : (13270080 + E.c0) * (23822644 + E.c2) ≤
      (13270080 + 20058300) * (23822644 + 20058300) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hL1_lo : 134217728 * 77066704 ≤ 134217728 * (77066704 + E.c1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hL1_hi : 134217728 * (77066704 + E.c1) ≤ 134217728 * (77066704 + 20058300) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hc1 : 26895635648419776 ≤
      134217728 * 134217728 + 134217728 * 77066704 -
      (13270080 + 20058300) * (23822644 + 20058300) := by decide
  have hc2 : 134217728 * 134217728 + 134217728 * (77066704 + 20058300) -
      13270080 * 23822644 ≤ 30734167486661376 := by decide
  omega

/-! #### 4. Главная теорема аналитической устойчивости и локализации π* -/

theorem rigorous_pi_star_localization_from_L14 (E : Cnt) (hE : IsValidTail14 E) :
    let pi := eigenVec (addCnt L14_scaled E)
    let Z := cntSum pi
    (2632 * Z < 10000 * pi.c0 ∧ 10000 * pi.c0 < 5309 * Z) ∧
    (3945 * Z < 10000 * pi.c1 ∧ 10000 * pi.c1 < 5510 * Z) ∧
    (3365 * Z < 10000 * pi.c2 ∧ 10000 * pi.c2 < 4847 * Z) := by
  obtain ⟨⟨h0_lo, h0_hi⟩, ⟨h1_lo, h1_hi⟩, ⟨h2_lo, h2_hi⟩⟩ :=
    eigenVec_full_component_bounds E hE
  obtain ⟨hZ_lo, hZ_hi⟩ := eigenVec_full_norm_tight_bounds E hE
  dsimp only
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have hc : 2632 * 30734167486661376 < 10000 * 8091337910760512 := by decide
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2632 hZ_hi)
      (Nat.lt_of_lt_of_le hc (Nat.mul_le_mul_left 10000 h0_lo))
  · have hc : 10000 * 14277506900879312 < 5309 * 26895635648419776 := by decide
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 10000 h0_hi)
      (Nat.lt_of_lt_of_le hc (Nat.mul_le_mul_left 5309 hZ_lo))
  · have hc : 3945 * 30734167486661376 < 10000 * 12124797903306752 := by decide
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 3945 hZ_hi)
      (Nat.lt_of_lt_of_le hc (Nat.mul_le_mul_left 10000 h1_lo))
  · have hc : 10000 * 14816977356849152 < 5510 * 26895635648419776 := by decide
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 10000 h1_hi)
      (Nat.lt_of_lt_of_le hc (Nat.mul_le_mul_left 5510 hZ_lo))
  · have hc : 3365 * 30734167486661376 < 10000 * 10343717915328512 := by decide
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 3365 hZ_hi)
      (Nat.lt_of_lt_of_le hc (Nat.mul_le_mul_left 10000 h2_lo))
  · have hc : 10000 * 13035897368870912 < 4847 * 26895635648419776 := by decide
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 10000 h2_hi)
      (Nat.lt_of_lt_of_le hc (Nat.mul_le_mul_left 4847 hZ_lo))

theorem rigorous_separation_from_mean_field (E : Cnt) (hE : IsValidTail14 E) :
    let pi := eigenVec (addCnt L14_scaled E)
    let Z := cntSum pi
    let pi_mf : Cnt := ⟨260092, 452536, 287372⟩
    linOp (addCnt L14_scaled E) pi_mf ≠ scaleCnt (2 * 134217728) pi_mf ∧
    2601 * Z < 10000 * pi.c0 := by
  obtain ⟨⟨h0_lo, _⟩, _, _⟩ := eigenVec_full_component_bounds E hE
  obtain ⟨_, hZ_hi⟩ := eigenVec_full_norm_tight_bounds E hE
  dsimp only
  refine ⟨?_, ?_⟩
  · intro heq
    have hc0 := congrArg Cnt.c0 heq
    unfold linOp scaleCnt step addCnt L14_scaled at hc0
    dsimp only at hc0
    have hsumE : E.c0 + E.c1 + E.c2 = 20058300 := hE
    omega
  · have hc : 2601 * 30734167486661376 < 10000 * 8091337910760512 := by decide
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2601 hZ_hi)
      (Nat.lt_of_lt_of_le hc (Nat.mul_le_mul_left 10000 h0_lo))

end Chronogenesis.AttractorStability

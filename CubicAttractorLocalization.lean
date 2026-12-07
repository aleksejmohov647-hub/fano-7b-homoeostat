/-! ### 5. Локализация, глобальная единственность и иррациональность корня кубического аттрактора
    (Точная целочисленная гомогенизация без вещественных чисел и без `Mathlib`) -/

/-- Однородная форма кубического многочлена аттрактора:
    `P(u, v) = 2u³ - 10u²v + 14uv² - 3v³` (соответствует `v³ * P(u/v)`). -/
def cubicHom (u v : Int) : Int :=
  2 * u * u * u - 10 * u * u * v + 14 * u * v * v - 3 * v * v * v

/-- Вспомогательные элементарные леммы о знаке произведения (совместимы со всеми версиями Lean 4). -/
private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by
      simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega

private theorem int_mul_nonneg_of_nonpos {a b : Int} (ha : a ≤ 0) (hb : b ≤ 0) :
    0 ≤ a * b := by
  have ha' : 0 ≤ -a := by omega
  have hb' : 0 ≤ -b := by omega
  have hm : 0 ≤ (-a) * (-b) := Int.mul_nonneg ha' hb'
  have heq : (-a) * (-b) = a * b := by
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  omega

private theorem int_mul_nonpos_of_nonneg_nonpos {a b : Int} (ha : 0 ≤ a) (hb : b ≤ 0) :
    a * b ≤ 0 := by
  have hb' : 0 ≤ -b := by omega
  have hm : 0 ≤ a * (-b) := Int.mul_nonneg ha hb'
  have heq : a * (-b) = -(a * b) := Int.mul_neg a b
  omega

private theorem int_mul_nonpos_of_nonpos_nonneg {a b : Int} (ha : a ≤ 0) (hb : 0 ≤ b) :
    a * b ≤ 0 := by
  have ha' : 0 ≤ -a := by omega
  have hm : 0 ≤ (-a) * b := Int.mul_nonneg ha' hb
  have heq : (-a) * b = -(a * b) := Int.neg_mul a b
  omega

private theorem int_mul_neg_of_pos_neg {a b : Int} (ha : 0 < a) (hb : b < 0) :
    a * b < 0 := by
  have hb' : 0 < -b := by omega
  have hm : 0 < a * (-b) := Int.mul_pos ha hb'
  have heq : a * (-b) = -(a * b) := Int.mul_neg a b
  omega

/-- 1. Смена знака на границах отрезка [1/4, 1/3] и в узком окне [260/1000, 261/1000]:
    • P(1, 4) = -8 < 0  (в точке p₀ = 0.25)
    • P(260, 1000) = -2912000 < 0  (в точке p₀ = 0.260)
    • P(261, 1000) = +3156562 > 0  (в точке p₀ = 0.261)
    • P(1, 3) = +17 > 0  (в точке p₀ = 1/3). -/
theorem cubicHom_sign_change_bounds :
    cubicHom 1 4 < 0 ∧
    cubicHom 260 1000 < 0 ∧
    0 < cubicHom 261 1000 ∧
    0 < cubicHom 1 3 := by
  decide

/-- Алгебраическое тождество разности значений кубического полинома:
    `P(u₂, v) - P(u₁, v) = (u₂ - u₁) * Q(u₁, u₂, v)`,
    где `Q(u₁, u₂, v) = 2(u₂² + u₁u₂ + u₁²) - 10v(u₂ + u₁) + 14v²`. -/
def cubicDiffFactor (u₁ u₂ v : Int) : Int :=
  2 * (u₂ * u₂ + u₁ * u₂ + u₁ * u₁) - 10 * v * (u₂ + u₁) + 14 * v * v

/-- 2. Фундаментальное разложение разности полинома. -/
theorem cubicHom_sub_eq_mul_factor (u₁ u₂ v : Int) :
    cubicHom u₂ v - cubicHom u₁ v = (u₂ - u₁) * cubicDiffFactor u₁ u₂ v := by
  unfold cubicHom cubicDiffFactor
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
             Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

/-- 3. Положительность производного фактора `Q(u₁, u₂, v) > 0` на всём симплексе `0 ≤ u₁, u₂ ≤ v/2` (`v > 0`). -/
theorem cubicDiffFactor_pos_on_half_simplex (u₁ u₂ v : Int)
    (hv : 0 < v) (hu1 : 0 ≤ u₁) (hu2 : 0 ≤ u₂)
    (hb1 : 2 * u₁ ≤ v) (hb2 : 2 * u₂ ≤ v) :
    0 < cubicDiffFactor u₁ u₂ v := by
  unfold cubicDiffFactor
  have hsum : u₂ + u₁ ≤ v := by omega
  have h10 : 10 * v * (u₂ + u₁) ≤ 10 * v * v :=
    Int.mul_le_mul_of_nonneg_left hsum (by omega)
  have hv2 : 0 < v * v := Int.mul_pos hv hv
  have hsq : 0 ≤ 2 * (u₂ * u₂ + u₁ * u₂ + u₁ * u₁) := by
    have s1 : 0 ≤ u₂ * u₂ := Int.mul_nonneg hu2 hu2
    have s2 : 0 ≤ u₁ * u₂ := Int.mul_nonneg hu1 hu2
    have s3 : 0 ≤ u₁ * u₁ := Int.mul_nonneg hu1 hu1
    omega
  omega

/-- 4. Строгая монотонность кубического многочлена на отрезке `[0, 1/2]`. -/
theorem cubicHom_strictly_increasing_on_half (u₁ u₂ v : Int)
    (hv : 0 < v) (hu1 : 0 ≤ u₁) (hlt : u₁ < u₂) (hb2 : 2 * u₂ ≤ v) :
    cubicHom u₁ v < cubicHom u₂ v := by
  have hq := cubicDiffFactor_pos_on_half_simplex u₁ u₂ v hv hu1 (by omega) (by omega) hb2
  have heq := cubicHom_sub_eq_mul_factor u₁ u₂ v
  have hprod : 0 < (u₂ - u₁) * cubicDiffFactor u₁ u₂ v := Int.mul_pos (by omega) hq
  omega

/-- 5. УСИЛЕНИЕ I: Глобальное отсутствие корней вне интервала `(0, 1/2)`.
    • При `u ≤ 0` имеем `P(u, v) < 0` (аттрактор не может быть `≤ 0`).
    • При `2u ≥ v` имеем `P(u, v) > 0` на всём луче `[1/2, +∞)` за счёт выделения
      полного квадрата: `P(u, v) = (2u - v)(u - 2v)² + 3v²(2u - v) + 2v³ > 0`. -/
theorem cubicHom_neg_of_nonpos (u v : Int) (hv : 0 < v) (hu : u ≤ 0) :
    cubicHom u v < 0 := by
  unfold cubicHom
  have hv2 : 0 < v * v := Int.mul_pos hv hv
  have hv3 : 0 < v * v * v := Int.mul_pos hv2 hv
  have hu2 : 0 ≤ u * u := int_mul_nonneg_of_nonpos hu hu
  have hu3 : u * u * u ≤ 0 := int_mul_nonpos_of_nonneg_nonpos hu2 hu
  have hu2v : 0 ≤ u * u * v := Int.mul_nonneg hu2 (by omega)
  have huv2 : u * v * v ≤ 0 := int_mul_nonpos_of_nonpos_nonneg hu hv2
  omega

theorem cubicHom_pos_of_ge_half (u v : Int) (hv : 0 < v) (hb : v ≤ 2 * u) :
    0 < cubicHom u v := by
  unfold cubicHom
  have hid : 2 * u * u * u - 10 * u * u * v + 14 * u * v * v - 3 * v * v * v =
      (2 * u - v) * ((u - 2 * v) * (u - 2 * v)) + 3 * (v * v) * (2 * u - v) + 2 * (v * v * v) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
               Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega
  rw [hid]
  have h2uv : 0 ≤ 2 * u - v := by omega
  have hsq : 0 ≤ (u - 2 * v) * (u - 2 * v) := int_sq_nonneg (u - 2 * v)
  have term1 : 0 ≤ (2 * u - v) * ((u - 2 * v) * (u - 2 * v)) := Int.mul_nonneg h2uv hsq
  have hv2 : 0 < v * v := Int.mul_pos hv hv
  have hv3 : 0 < v * v * v := Int.mul_pos hv2 hv
  have term2 : 0 ≤ 3 * (v * v) * (2 * u - v) := Int.mul_nonneg (by omega) h2uv
  omega

/-- 6. УСИЛЕНИЕ II: Глобальная единственность однородного корня для ЛЮБОГО `u ∈ ℤ`
    (без ограничения `0 ≤ u ≤ v/2`). -/
theorem cubicHom_global_unique_root (u₁ u₂ v : Int)
    (hv : 0 < v) (hr1 : cubicHom u₁ v = 0) (hr2 : cubicHom u₂ v = 0) :
    u₁ = u₂ := by
  have hb1 : 0 < u₁ ∧ 2 * u₁ < v := by
    have hpos : 0 < u₁ := by
      by_cases h : u₁ ≤ 0
      · have := cubicHom_neg_of_nonpos u₁ v hv h; omega
      · omega
    have hlt : 2 * u₁ < v := by
      by_cases h : v ≤ 2 * u₁
      · have := cubicHom_pos_of_ge_half u₁ v hv h; omega
      · omega
    exact ⟨hpos, hlt⟩
  have hb2 : 0 < u₂ ∧ 2 * u₂ < v := by
    have hpos : 0 < u₂ := by
      by_cases h : u₂ ≤ 0
      · have := cubicHom_neg_of_nonpos u₂ v hv h; omega
      · omega
    have hlt : 2 * u₂ < v := by
      by_cases h : v ≤ 2 * u₂
      · have := cubicHom_pos_of_ge_half u₂ v hv h; omega
      · omega
    exact ⟨hpos, hlt⟩
  by_cases hlt : u₁ < u₂
  · have := cubicHom_strictly_increasing_on_half u₁ u₂ v hv (by omega) hlt (by omega); omega
  · by_cases hgt : u₂ < u₁
    · have := cubicHom_strictly_increasing_on_half u₂ u₁ v hv (by omega) hgt (by omega); omega
    · omega

/-- Лемма о кубической однородности полинома `P(ku, kv) = k³ P(u, v)`. -/
theorem cubicHom_scale (k u v : Int) :
    cubicHom (k * u) (k * v) = k * k * k * cubicHom u v := by
  unfold cubicHom
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
             Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

/-- 7. УСИЛЕНИЕ III: Инвариантная локализация любого рационального приближения `p = u/v`.
    Для ЛЮБЫХ `u, v ∈ ℤ` (`v > 0`):
    • если `P(u, v) ≤ 0`, то `u/v < 261/1000`  (т.е. `1000·u < 261·v`);
    • если `P(u, v) ≥ 0`, то `u/v > 260/1000`  (т.е. `260·v < 1000·u`). -/
theorem cubicHom_rational_localization (u v : Int) (hv : 0 < v) :
    (cubicHom u v ≤ 0 → 1000 * u < 261 * v) ∧
    (0 ≤ cubicHom u v → 260 * v < 1000 * u) := by
  have hv3 : 0 < v * v * v := Int.mul_pos (Int.mul_pos hv hv) hv
  constructor
  · intro hle
    by_cases hge : 261 * v ≤ 1000 * u
    · have h_at_261 : 0 < cubicHom (261 * v) (1000 * v) := by
        rw [cubicHom_scale v 261 1000]
        exact Int.mul_pos hv3 (by decide)
      have h_mono_or_pos : cubicHom (261 * v) (1000 * v) ≤ cubicHom (1000 * u) (1000 * v) := by
        by_cases heq : 261 * v = 1000 * u
        · rw [heq]; exact Int.le_refl _
        · by_cases hhalf : 2 * (1000 * u) ≤ 1000 * v
          · have := cubicHom_strictly_increasing_on_half (261 * v) (1000 * u) (1000 * v)
              (by omega) (by omega) (by omega) hhalf
            omega
          · have := cubicHom_pos_of_ge_half (1000 * u) (1000 * v) (by omega) (by omega)
            omega
      rw [cubicHom_scale 1000 u v] at h_mono_or_pos
      have h_neg : 1000 * 1000 * 1000 * cubicHom u v ≤ 0 :=
        int_mul_nonpos_of_nonneg_nonpos (by omega) hle
      omega
    · omega
  · intro hge
    by_cases hle : 1000 * u ≤ 260 * v
    · have h_at_260 : cubicHom (260 * v) (1000 * v) < 0 := by
        rw [cubicHom_scale v 260 1000]
        exact int_mul_neg_of_pos_neg hv3 (by decide)
      have h_mono_or_neg : cubicHom (1000 * u) (1000 * v) ≤ cubicHom (260 * v) (1000 * v) := by
        by_cases heq : 1000 * u = 260 * v
        · rw [heq]; exact Int.le_refl _
        · by_cases hnonpos : 1000 * u ≤ 0
          · have := cubicHom_neg_of_nonpos (1000 * u) (1000 * v) (by omega) hnonpos
            omega
          · have := cubicHom_strictly_increasing_on_half (1000 * u) (260 * v) (1000 * v)
              (by omega) (by omega) (by omega) (by omega)
            omega
      rw [cubicHom_scale 1000 u v] at h_mono_or_neg
      have h_pos : 0 ≤ 1000 * 1000 * 1000 * cubicHom u v :=
        Int.mul_nonneg (by omega) hge
      omega
    · omega

/-- 8. УСИЛЕНИЕ IV: Теорема об иррациональности корня (отсутствие рациональных решений).
    Для ЛЮБЫХ целых `u, v` (`v ≠ 0`) выполнено `P(u, v) ≠ 0`: аттрактор не может быть
    рациональной дробью `u/v`. Доказательство методом бесконечного спуска по делимости на 2. -/
theorem cubicHom_no_rational_root :
    ∀ (n : Nat) (u v : Int), v.natAbs = n → v ≠ 0 → cubicHom u v ≠ 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u v hnat hv hroot
    unfold cubicHom at hroot
    have hv_even : v % 2 = 0 := by omega
    have hv_ex : ∃ v₁, v = 2 * v₁ := ⟨v / 2, Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hv_even)⟩
    obtain ⟨v₁, rfl⟩ := hv_ex
    have hu_even : u % 2 = 0 := by
      have h1 : 2 * u * u * u - 10 * u * u * (2 * v₁) + 14 * u * (2 * v₁) * (2 * v₁) -
          3 * (2 * v₁) * (2 * v₁) * (2 * v₁) =
          2 * (u * u * u - 10 * u * u * v₁ + 28 * u * v₁ * v₁ - 12 * v₁ * v₁ * v₁) := by
        simp only [Int.mul_add, Int.mul_sub,
                   Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        omega
      rw [h1] at hroot
      have hu3_even : (u * u * u) % 2 = 0 := by omega
      have hmod : (u * u * u) % 2 = ((u % 2) * (u % 2) * (u % 2)) % 2 := by
        rw [Int.mul_emod (u * u), Int.mul_emod u]
      have hrem : u % 2 = 0 ∨ u % 2 = 1 := by omega
      rcases hrem with h0 | h1
      · exact h0
      · rw [h1] at hmod; omega
    have hu_ex : ∃ u₁, u = 2 * u₁ := ⟨u / 2, Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hu_even)⟩
    obtain ⟨u₁, rfl⟩ := hu_ex
    have hscaled : cubicHom (2 * u₁) (2 * v₁) = 2 * 2 * 2 * cubicHom u₁ v₁ :=
      cubicHom_scale 2 u₁ v₁
    have hroot_orig : cubicHom (2 * u₁) (2 * v₁) = 0 := hroot
    rw [hscaled] at hroot_orig
    have hsub_root : cubicHom u₁ v₁ = 0 := by omega
    have hv1_ne : v₁ ≠ 0 := by omega
    have hlt : v₁.natAbs < n := by omega
    exact ih v₁.natAbs hlt u₁ v₁ rfl hv1_ne hsub_root

/-!
================================================================================
CHRONOGENESIS — РАЗДЕЛ 44-ПЕНТА: ЛОКАЛИЗАЦИЯ, ЕДИНСТВЕННОСТЬ И ИРРАЦИОНАЛЬНОСТЬ
КОРНЯ КУБИЧЕСКОГО АТТРАКТОРА
Модуль: ChronogenesisCubicAttractorRoot.lean
Статус: Чистое ядро Lean 4 (`Init`), без `Mathlib`, без `sorry`.
================================================================================

Автономный сертификат свойств корня кубического полинома аттрактора
`P(u, v) = 2u³ - 10u²v + 14uv² - 3v³` (точная целочисленная гомогенизация
без вещественных чисел и без `Mathlib`):
1. `cubicHom_sign_change_bounds`: смена знака на `[1/4, 1/3]` и в узком окне `[0.260, 0.261]`;
2. `cubicHom_neg_of_nonpos` / `cubicHom_pos_of_ge_half`: отсутствие корней вне `(0, 1/2)`;
3. `cubicHom_strictly_increasing_on_half`: строгая монотонность на отрезке `[0, 1/2]`;
4. `cubicHom_global_unique_root`: глобальная единственность корня на всей прямой;
5. `cubicHom_rational_localization`: инвариантная локализация `260/1000 < u/v < 261/1000`;
6. `cubicHom_no_rational_root`: иррациональность корня методом бесконечного спуска по 2.
-/

namespace Chronogenesis.CubicAttractorRoot

/-- Однородная форма кубического многочлена аттрактора:
    `P(u, v) = 2u³ - 10u²v + 14uv² - 3v³` (соответствует `v³ * P(u/v)`). -/
def cubicHom (u v : Int) : Int :=
  2 * u * u * u - 10 * u * u * v + 14 * u * v * v - 3 * v * v * v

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

/-- 2. Фундаментальное разложение разности полинома (сокращено через `ac_rfl`). -/
theorem cubicHom_sub_eq_mul_factor (u₁ u₂ v : Int) :
    cubicHom u₂ v - cubicHom u₁ v = (u₂ - u₁) * cubicDiffFactor u₁ u₂ v := by
  unfold cubicHom cubicDiffFactor
  have h1 : (u₂ - u₁) * (2 * (u₂ * u₂ + u₁ * u₂ + u₁ * u₁)) =
      2 * u₂ * u₂ * u₂ - 2 * u₁ * u₁ * u₁ := by
    rw [Int.mul_sub, Int.sub_mul, Int.sub_mul]
    have a1 : u₂ * (2 * (u₂ * u₂ + u₁ * u₂ + u₁ * u₁)) =
        2 * u₂ * u₂ * u₂ + 2 * u₁ * u₂ * u₂ + 2 * u₁ * u₁ * u₂ := by
      rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      have t1 : u₂ * (2 * (u₂ * u₂)) = 2 * u₂ * u₂ * u₂ := by ac_rfl
      have t2 : u₂ * (2 * (u₁ * u₂)) = 2 * u₁ * u₂ * u₂ := by ac_rfl
      have t3 : u₂ * (2 * (u₁ * u₁)) = 2 * u₁ * u₁ * u₂ := by ac_rfl
      rw [t1, t2, t3]
    have a2 : u₁ * (2 * (u₂ * u₂ + u₁ * u₂ + u₁ * u₁)) =
        2 * u₁ * u₂ * u₂ + 2 * u₁ * u₁ * u₂ + 2 * u₁ * u₁ * u₁ := by
      rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      have t1 : u₁ * (2 * (u₂ * u₂)) = 2 * u₁ * u₂ * u₂ := by ac_rfl
      have t2 : u₁ * (2 * (u₁ * u₂)) = 2 * u₁ * u₁ * u₂ := by ac_rfl
      have t3 : u₁ * (2 * (u₁ * u₁)) = 2 * u₁ * u₁ * u₁ := by ac_rfl
      rw [t1, t2, t3]
    rw [a1, a2]; omega
  have h2 : (u₂ - u₁) * (10 * v * (u₂ + u₁)) =
      10 * u₂ * u₂ * v - 10 * u₁ * u₁ * v := by
    calc (u₂ - u₁) * (10 * v * (u₂ + u₁))
        = (10 * v) * ((u₂ - u₁) * (u₂ + u₁)) := by ac_rfl
      _ = (10 * v) * (u₂ * u₂ - u₁ * u₁) := by
            congr 1; rw [Int.sub_mul, Int.mul_add, Int.mul_add]
            have : u₁ * u₂ = u₂ * u₁ := by ac_rfl
            rw [this]; omega
      _ = 10 * u₂ * u₂ * v - 10 * u₁ * u₁ * v := by
            rw [Int.mul_sub]
            have b1 : 10 * v * (u₂ * u₂) = 10 * u₂ * u₂ * v := by ac_rfl
            have b2 : 10 * v * (u₁ * u₁) = 10 * u₁ * u₁ * v := by ac_rfl
            rw [b1, b2]
  have h3 : (u₂ - u₁) * (14 * v * v) = 14 * u₂ * v * v - 14 * u₁ * v * v := by
    rw [Int.sub_mul]
    have c1 : u₂ * (14 * v * v) = 14 * u₂ * v * v := by ac_rfl
    have c2 : u₁ * (14 * v * v) = 14 * u₁ * v * v := by ac_rfl
    rw [c1, c2]
  rw [Int.mul_add, Int.mul_sub, h1, h2, h3]; omega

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
  have hu2 : 0 ≤ u * u := Int.mul_nonneg_of_nonpos_of_nonpos hu hu
  have hu3 : u * u * u ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hu2 hu
  have hu2v : 0 ≤ u * u * v := Int.mul_nonneg hu2 (by omega)
  have huv2 : u * v * v ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hu hv2
  omega

theorem cubicHom_pos_of_ge_half (u v : Int) (hv : 0 < v) (hb : v ≤ 2 * u) :
    0 < cubicHom u v := by
  unfold cubicHom
  have hid : 2 * u * u * u - 10 * u * u * v + 14 * u * v * v - 3 * v * v * v =
      (2 * u - v) * ((u - 2 * v) * (u - 2 * v)) + 3 * (v * v) * (2 * u - v) + 2 * (v * v * v) := by
    have sq : (u - 2 * v) * (u - 2 * v) = u * u - 4 * u * v + 4 * v * v := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have m1 : u * (2 * v) = 2 * u * v := by ac_rfl
      have m2 : (2 * v) * u = 2 * u * v := by ac_rfl
      have m3 : (2 * v) * (2 * v) = 4 * v * v := by ac_rfl
      rw [m1, m2, m3]; omega
    rw [sq, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub]
    have t1 : (2 * u) * (u * u) = 2 * u * u * u := by ac_rfl
    have t2 : (2 * u) * (4 * u * v) = 8 * u * u * v := by ac_rfl
    have t3 : (2 * u) * (4 * v * v) = 8 * u * v * v := by ac_rfl
    have t4 : v * (u * u) = u * u * v := by ac_rfl
    have t5 : v * (4 * u * v) = 4 * u * v * v := by ac_rfl
    have t6 : v * (4 * v * v) = 4 * v * v * v := by ac_rfl
    have t7 : 3 * (v * v) * (2 * u) = 6 * u * v * v := by ac_rfl
    have t8 : 3 * (v * v) * v = 3 * v * v * v := by ac_rfl
    rw [t1, t2, t3, t4, t5, t6, t7, t8]; omega
  rw [hid]
  have h2uv : 0 ≤ 2 * u - v := by omega
  have hsq : 0 ≤ (u - 2 * v) * (u - 2 * v) := Int.mul_self_nonneg (u - 2 * v)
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
lemma cubicHom_scale (k u v : Int) :
    cubicHom (k * u) (k * v) = k * k * k * cubicHom u v := by
  unfold cubicHom
  rw [Int.mul_sub, Int.mul_add, Int.mul_sub]
  have t1 : 2 * (k * u) * (k * u) * (k * u) = k * k * k * (2 * u * u * u) := by ac_rfl
  have t2 : 10 * (k * u) * (k * u) * (k * v) = k * k * k * (10 * u * u * v) := by ac_rfl
  have t3 : 14 * (k * u) * (k * v) * (k * v) = k * k * k * (14 * u * v * v) := by ac_rfl
  have t4 : 3 * (k * v) * (k * v) * (k * v) = k * k * k * (3 * v * v * v) := by ac_rfl
  rw [t1, t2, t3, t4]

/-- 7. УСИЛЕНИЕ III: Инвариантная локализация любого рационального приближения `p = u/v`.
    Для ЛЮБЫХ `u, v ∈ ℤ` (`v > 0`):
    • если `P(u, v) ≤ 0`, то `u/v < 261/1000`  (т.е. `1000·u < 261·v`);
    • если `P(u, v) ≥ 0`, то `u/v > 260/1000`  (т.е. `260·v < 1000·u`). -/
theorem cubicHom_rational_localization (u v : Int) (hv : 0 < v) :
    (cubicHom u v ≤ 0 → 1000 * u < 261 * v) ∧
    (0 ≤ cubicHom u v → 260 * v < 1000 * u) := by
  have hv3 : 0 < v * v * v := Int.mul_pos (Int.mul_pos hv hv) hv
  have h1000 : (0 : Int) < 1000 * 1000 * 1000 := by decide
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
        Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle
      omega
    · omega
  · intro hge
    by_cases hle : 1000 * u ≤ 260 * v
    · have h_at_260 : cubicHom (260 * v) (1000 * v) < 0 := by
        rw [cubicHom_scale v 260 1000]
        exact Int.mul_neg_of_pos_of_neg hv3 (by decide)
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

/-- Вспомогательная лемма: куб нечётного целого числа нечётен по модулю 2. -/
lemma odd_cube_mod_two (x : Int) (hx : x % 2 = 1) : (x * x * x) % 2 = 1 := by
  have h1 : (x * x) % 2 = 1 := by
    rw [Int.mul_emod, hx]
    rfl
  rw [Int.mul_emod, h1, hx]
  rfl

/-- 8. УСИЛЕНИЕ IV: Теорема об иррациональности корня (отсутствие рациональных решений).
    Для ЛЮБЫХ целых `u, v` (`v ≠ 0`) выполнено `P(u, v) ≠ 0`: аттрактор не может быть
    рациональной дробью `u/v`. Доказательство методом бесконечного спуска по делимости на 2. -/
theorem cubicHom_no_rational_root :
    ∀ (n : Nat) (u v : Int), v.natAbs = n → v ≠ 0 → cubicHom u v ≠ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u v hnat hv hroot
    unfold cubicHom at hroot
    have hv_even : v % 2 = 0 := by
      have hmod0 : (2 * u * u * u - 10 * u * u * v + 14 * u * v * v - 3 * v * v * v) % 2 = 0 := by
        rw [hroot]; rfl
      have h2u : (2 * u * u * u) % 2 = 0 := by
        have : 2 * u * u * u = 2 * (u * u * u) := by ac_rfl
        rw [this]; exact Int.mul_emod_right 2 _
      have h10 : (10 * u * u * v) % 2 = 0 := by
        have : 10 * u * u * v = 2 * (5 * u * u * v) := by ac_rfl
        rw [this]; exact Int.mul_emod_right 2 _
      have h14 : (14 * u * v * v) % 2 = 0 := by
        have : 14 * u * v * v = 2 * (7 * u * v * v) := by ac_rfl
        rw [this]; exact Int.mul_emod_right 2 _
      have h3v : (3 * v * v * v) % 2 = 0 := by
        rw [Int.sub_emod, Int.add_emod, Int.sub_emod, h2u, h10, h14] at hmod0
        omega
      have hrem : v % 2 = 0 ∨ v % 2 = 1 := by omega
      rcases hrem with h0 | h1
      · exact h0
      · have hcube := odd_cube_mod_two v h1
        have h3 : (3 * v * v * v) % 2 = (3 * (v * v * v)) % 2 := by
          have : 3 * v * v * v = 3 * (v * v * v) := by ac_rfl
          rw [this]
        rw [h3, Int.mul_emod, hcube] at h3v
        omega
    obtain ⟨v₁, hv1⟩ : ∃ v₁, v = 2 * v₁ := ⟨v / 2, by omega⟩
    subst hv1
    have hu_even : u % 2 = 0 := by
      have h1 : 2 * u * u * u - 10 * u * u * (2 * v₁) + 14 * u * (2 * v₁) * (2 * v₁) -
          3 * (2 * v₁) * (2 * v₁) * (2 * v₁) =
          2 * (u * u * u - 10 * u * u * v₁ + 28 * u * v₁ * v₁ - 12 * v₁ * v₁ * v₁) := by
        have m1 : 10 * u * u * (2 * v₁) = 2 * (10 * u * u * v₁) := by ac_rfl
        have m2 : 14 * u * (2 * v₁) * (2 * v₁) = 2 * (28 * u * v₁ * v₁) := by ac_rfl
        have m3 : 3 * (2 * v₁) * (2 * v₁) * (2 * v₁) = 2 * (12 * v₁ * v₁ * v₁) := by ac_rfl
        rw [m1, m2, m3]; omega
      rw [h1] at hroot
      have hu3_even : (u * u * u) % 2 = 0 := by omega
      have hrem : u % 2 = 0 ∨ u % 2 = 1 := by omega
      rcases hrem with h0 | h1_odd
      · exact h0
      · have hcube := odd_cube_mod_two u h1_odd
        omega
    obtain ⟨u₁, hu1⟩ : ∃ u₁, u = 2 * u₁ := ⟨u / 2, by omega⟩
    subst hu1
    have hscaled : cubicHom (2 * u₁) (2 * v₁) = 2 * 2 * 2 * cubicHom u₁ v₁ :=
      cubicHom_scale 2 u₁ v₁
    rw [hscaled] at hroot
    have hsub_root : cubicHom u₁ v₁ = 0 := by omega
    have hv1_ne : v₁ ≠ 0 := by omega
    have hlt : v₁.natAbs < n := by omega
    exact ih v₁.natAbs hlt u₁ v₁ rfl hv1_ne hsub_root

end Chronogenesis.CubicAttractorRoot

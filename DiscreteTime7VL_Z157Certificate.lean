/-!
  DiscreteTime7VL_Z157Certificate.lean
  7VL: Сертификат кольца Z_157. Универсальное покрытие БЕЗ коллизий (все q >= 1),
  инверсионное зеркало тактов, конкретные сертификаты порядка 12 (N = 157),
  честная диагностика наивной разностной схемы (110 дыр, чётные кратности, зеркало).

  Стандарт строгости: Standalone Lean 4 (только Init), ноль зависимостей,
  ноль sorry, ноль кастомных аксиом. CI (lean_verify.yml) пересчитывает всё
  при каждом push.

  Автор: Alex Mokhov (ORCID: 0009-0005-7759-1974)
-/

namespace DiscreteTime7VL_Z157Certificate
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

/-! ### 1. Базовые функции проективного порядка -/

def projPoints (q : Int) : Int :=
  q * q + q + 1

def projOffsets (q : Int) : Int :=
  q * (q + 1)

/-! ### 2. Единственность разложения: кодовая книга БЕЗ КОЛЛИЗИЙ (все q >= 1) -/

theorem baseRep_unique (q a a' b b' : Nat) (hq : 1 ≤ q)
    (hb : b ≤ q) (hb' : b' ≤ q)
    (h : b + a * (q + 1) = b' + a' * (q + 1)) : b = b' ∧ a = a' := by
  have hmod : (b + a * (q + 1)) % (q + 1) = (b' + a' * (q + 1)) % (q + 1) := by
    rw [h]
  rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at hmod
  have hblt : b < q + 1 := by omega
  have hb'lt : b' < q + 1 := by omega
  rw [Nat.mod_eq_of_lt hblt, Nat.mod_eq_of_lt hb'lt] at hmod
  subst hmod
  refine ⟨rfl, ?_⟩
  have hmul : a * (q + 1) = a' * (q + 1) := by omega
  exact Nat.eq_of_mul_eq_mul_right (by omega) hmul

theorem universal_cover_unique (q d : Nat) (hq : 1 ≤ q) (hd : d ≤ q * q + q) :
    ∃ x : Nat, x ≤ q ∧ ∃ a : Nat, a ≤ q ∧
      x + a * (q + 1) = d ∧
      ∀ x' : Nat, x' ≤ q → ∀ a' : Nat, a' ≤ q →
        x' + a' * (q + 1) = d → x' = x ∧ a' = a := by
  have hq1_pos : 0 < q + 1 := Nat.succ_pos q
  have hb_lt : d % (q + 1) < q + 1 := Nat.mod_lt d hq1_pos
  have hb_le : d % (q + 1) ≤ q := Nat.le_of_lt_succ hb_lt
  have ha_le : d / (q + 1) ≤ q := by
    have hlt_mul : d < (q + 1) * (q + 1) := by
      have hexp : (q + 1) * (q + 1) = q * q + q + q + 1 := by
        simp only [Nat.add_mul, Nat.mul_add]
        omega
      omega
    have ha_lt : d / (q + 1) < q + 1 := Nat.div_lt_of_lt_mul hlt_mul
    exact Nat.le_of_lt_succ ha_lt
  have hsum : d % (q + 1) + (d / (q + 1)) * (q + 1) = d := by
    have h := Nat.mod_add_div d (q + 1)
    rw [Nat.mul_comm (q + 1) (d / (q + 1))] at h
    exact h
  refine ⟨d % (q + 1), hb_le, d / (q + 1), ha_le, hsum, ?_⟩
  intro x' hx' a' ha' heq
  exact baseRep_unique q a' (d / (q + 1)) x' (d % (q + 1)) hq hx' hb_le
    (by omega)

/-! ### 3. Инверсионное зеркало (все q >= 1) -/

theorem inversion_flips_offset (q N x y : Nat) (hq : 1 ≤ q)
    (hN : N = q * q + q + 1) (hx : x ≤ q) (hy : y ≤ q * q + q)
    (hd1 : 1 ≤ (x + y) % N) :
    ((N - x) + (N - y)) % N = N - (x + y) % N := by
  cases Nat.lt_or_ge (x + y) N with
  | inl hlt =>
      have hmod : (x + y) % N = x + y := Nat.mod_eq_of_lt hlt
      rw [hmod]
      have hsplit : (N - x) + (N - y) = (N - (x + y)) + N := by omega
      have hlt1 : N - (x + y) < N := by omega
      rw [hsplit, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt hlt1
  | inr hge =>
      have hsplit0 : x + y = ((x + y) - N) + N := by omega
      have hlt2 : x + y - N < N := by omega
      have hmod : (x + y) % N = (x + y) - N := by
        rw [hsplit0, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
        omega

      rw [hmod]
      have hsplit : (N - x) + (N - y) = N - ((x + y) - N) := by omega
      have hlt3 : N - ((x + y) - N) < N := by omega
      rw [hsplit]
      exact Nat.mod_eq_of_lt hlt3
/-! ### 4. Конкретные сертификаты q = 12, N = 157 (ядро пересчитывает само) -/

theorem q12_certificate :
    (12 * 12 + 12 + 1 = 157) ∧
    (10 * 10 + 10 + 1 = 111) ∧
    (6 * 6 + 6 + 1 = 43) ∧
    (111 + 43 + 3 = 157) ∧
    (4 * 157 = 628) ∧
    (157 * 156 = 24492) ∧
    (4 * 156 = 624) ∧
    (156 = 12 * 13) := by
  decide

set_option maxRecDepth 200000 in
theorem inversion_identity_q12 :
    ((List.range 13).all fun x =>
      (List.range 157).all fun y =>
        (((157 - x) + (157 - y)) % 157 == (157 - (x + y) % 157) % 157)) = true := by
  decide

set_option maxRecDepth 200000 in
theorem q12_unique_rep_certificate :
    ((List.range 157).all fun d =>
      (((List.range 13).flatMap
          (fun x => (List.range 13).map (fun a => x + 13 * a))).count d) == 1) = true := by
  decide

theorem q12_cover_unique (d : Nat) (hd : d ≤ 156) :
    ∃ x : Nat, x ≤ 12 ∧ ∃ a : Nat, a ≤ 12 ∧ x + a * 13 = d ∧
      ∀ x' : Nat, x' ≤ 12 → ∀ a' : Nat, a' ≤ 12 →
        x' + a' * 13 = d → x' = x ∧ a' = a :=
  universal_cover_unique 12 d (by decide) hd

/-! ### 5. Наивная разностная схема: честная диагностика (q = 12) -/

def blockD1 : List Nat := List.range 13
def blockD2 : List Nat := (List.range 13).map (fun a => 13 * a)
def blockD3 : List Nat := (List.range 13).map (fun x => 157 - x)
def blockD4 : List Nat := (List.range 13).map (fun a => 157 - 13 * a)

def diffsOf (B : List Nat) : List Nat :=
  (B.map fun x => (B.map fun y => (x + 157 - y) % 157)).flatten

def allDiffs : List Nat :=
  diffsOf blockD1 ++ diffsOf blockD2 ++ diffsOf blockD3 ++ diffsOf blockD4

def mult157 (d : Nat) : Nat := allDiffs.count d

set_option maxRecDepth 200000 in
theorem mirror_q12_diff_schedule :
    ((List.range 156).all fun d =>
      mult157 (d + 1) == mult157 (157 - (d + 1))) = true := by
  decide

set_option maxRecDepth 200000 in
theorem diff_schedule_holes_q12 :
    ((List.range 156).filter (fun d => mult157 (d + 1) == 0)).length = 110 := by
  decide

set_option maxRecDepth 200000 in
theorem diff_schedule_mults_even_q12 :
    ((List.range 156).all fun d => mult157 (d + 1) % 2 == 0) = true := by
  decide

/-! ### 6. Калиброванная книга D1*..D4* (миграция Tier II -> Tier I) -/

def calD1 : List Nat := [1, 14, 16, 39, 46, 67, 75, 93, 99, 101, 108, 130, 153]
def calD2 : List Nat := [0, 5, 21, 22, 24, 34, 61, 69, 70, 73, 80, 137, 151]
def calD3 : List Nat := [13, 25, 31, 33, 36, 51, 57, 86, 105, 110, 120, 127, 148]
def calD4 : List Nat := [7, 8, 23, 54, 65, 79, 98, 112, 116, 125, 128, 129, 155]

def calAllDiffs : List Nat :=
  diffsOf calD1 ++ diffsOf calD2 ++ diffsOf calD3 ++ diffsOf calD4

def calMult (d : Nat) : Nat := calAllDiffs.count d

/-- Ядерный сертификат профиля 26/104/26 и отсутствия дыр для калиброванной книги. -/
theorem cal_profile_q12 :
    ((List.range 156).filter (fun d => calMult (d + 1) == 3)).length = 26 ∧
    ((List.range 156).filter (fun d => calMult (d + 1) == 4)).length = 104 ∧
    ((List.range 156).filter (fun d => calMult (d + 1) == 5)).length = 26 ∧
    ((List.range 156).filter (fun d => calMult (d + 1) == 0)).length = 0 := by
  decide

/-- Ядерный сертификат зеркального закона калиброванной книги:
    calMult(d) = calMult(157 - d) для всех d = 1..156 (ноль нарушений). -/
theorem cal_mirror_q12 :
    ((List.range 156).all fun d =>
      calMult (d + 1) == calMult (157 - (d + 1))) = true := by
  decide

end DiscreteTime7VL_Z157Certificate


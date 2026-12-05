/-!
  DiscreteTime7VL_Z157Certificate.lean
  7VL: Сертификат кольца Z_157. Универсальное покрытие БЕЗ коллизий (все q >= 1),
  инверсионное зеркало тактов, конкретные сертификаты порядка 12 (N = 157),
  честная диагностика наивной разностной схемы (110 дыр, чётные кратности, зеркало).

  Стандарт строгости: Standalone Lean 4 (только Init), ноль зависимостей,
  ноль sorry, ноль кастомных аксиом. CI (lean_verify.yml) пересчитывает всё
  при каждом push.

  Автор: Alex Mokhov (ORCID: 0009-0005-7759-1974)

  ЧЕСТНАЯ ГРАНИЦА ЗНАНИЯ (не прятать!):
  * Доказано ядром для ВСЕХ q >= 1: покрытие без дыр И без коллизий; инверсия
    такта переворачивает смещение (зеркало на уровне конструкции).
  * Доказано ядром для q = 12: арифметические сертификаты; чётность кратностей
    и ровно 110 дыр наивной разностной схемы.
  * НЕ доказано здесь: профиль 26/104/26 и зеркальный закон на 24 492 парах
    КАЛИБРОВАННОЙ книги D1*-D4* — это Tier II (исчерпывающий перебор Python,
    verify_7vl_tier2.py). Калиброванные смещения вставляются в раздел 6 и
    проверяются через decide — после этого они становятся ядерным фактом.
-/

namespace DiscreteTime7VL_Z157Certificate

/-! ### 1. Базовые функции проективного порядка -/

/-- Число точек проективной плоскости порядка q: N(q) = q^2 + q + 1 -/
def projPoints (q : Int) : Int :=
  q * q + q + 1

/-- Число ненулевых разностных смещений: Φ(q) = q^2 + q = q * (q + 1) -/
def projOffsets (q : Int) : Int :=
  q * (q + 1)

/-! ### 2. Единственность разложения: кодовая книга БЕЗ КОЛЛИЗИЙ (все q >= 1) -/

/-- Ключевая лемма: представление в базе (q + 1) единственно.
    Если b + a*(q+1) = b' + a'*(q+1) при 0 <= b, b' <= q, то b = b' и a = a'. -/
theorem baseRep_unique (q a a' b b' : Nat) (hq : 1 ≤ q)
    (hb : b ≤ q) (hb' : b' ≤ q)
    (h : b + a * (q + 1) = b' + a' * (q + 1)) : b = b' ∧ a = a' := by
  have hmod : (b + a * (q + 1)) % (q + 1) = (b' + a' * (q + 1)) % (q + 1) := by
    rw [h]
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at hmod
  rw [Nat.mod_eq_of_lt (by omega : b < q + 1),
      Nat.mod_eq_of_lt (by omega : b' < q + 1)] at hmod
  subst hmod
  refine ⟨rfl, ?_⟩
  have hmul : a * (q + 1) = a' * (q + 1) := by omega
  exact Nat.eq_of_mul_eq_mul_right (by omega) hmul

/-- ГЛАВНАЯ ТЕОРЕМА (усиление универсального покрытия):
    Для КАЖДОГО q >= 1 и КАЖДОГО смещения d <= q^2 + q существует РОВНО ОДНА
    пара (x, a): x <= q, a <= q, x + a*(q+1) = d.
    Ноль дыр и ноль коллизий одновременно — доказано ядром для всех q. -/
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
  exact baseRep_unique q (d / (q + 1)) a' (d % (q + 1)) x' hq hx' hb_le
    (by omega)

/-! ### 3. Инверсионное зеркало (все q >= 1):
    пара (x, y), обслуживающая смещение d, отображается инверсией слотов
    (x, y) -> (N - x, N - y) в пару, обслуживающую смещение N - d.
    Конструктивный механизм полнодуплексности: у каждого такта прямого канала
    есть точный зеркальный партнёр в обратном. -/

theorem inversion_flips_offset (q N x y : Nat) (hq : 1 ≤ q)
    (hN : N = q * q + q + 1) (hx : x ≤ q) (hy : y ≤ q * q + q)
    (hd1 : 1 ≤ (x + y) % N) :
    ((N - x) + (N - y)) % N = N - (x + y) % N := by
  have hNq : q < N := by omega
  have hxN : x < N := by omega
  have hyN : y < N := by omega
  have h2N : x + y < 2 * N := by omega
  cases Nat.lt_or_ge (x + y) N with
  | inl hlt =>
      have hmod : (x + y) % N = x + y := Nat.mod_eq_of_lt hlt
      rw [hmod]
      have hsplit : (N - x) + (N - y) = (N - (x + y)) + N := by omega
      rw [hsplit, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  | inr hge =>
      have hsplit0 : x + y = ((x + y) - N) + N := by omega
      have hmod : (x + y) % N = (x + y) - N := by
        rw [hsplit0, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have hsplit : (N - x) + (N - y) = N - ((x + y) - N) := by omega
      rw [hsplit]
      exact Nat.mod_eq_of_lt (by omega)
/-! ### 4. Конкретные сертификаты q = 12, N = 157 (ядро пересчитывает само) -/

/-- Арифметическое ядро склейки: 111 + 43 + 3 = 157, суперкадр 628, пары 24492. -/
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

/-- Инверсионное тождество для всех 13 x 157 = 2041 пар слотов: ядро проверяет. -/
theorem inversion_identity_q12 :
    ((List.range 13).all fun x =>
      (List.range 157).all fun y =>
        (((157 - x) + (157 - y)) % 157 == (157 - (x + y) % 157) % 157)) = true := by
  decide

/-- Сертификат уникальности для q = 12: каждое смещение 0..156 имеет РОВНО ОДНО
    представление x + 13*a = d с x <= 12, a <= 12 — полный перебор 157 x 169. -/
theorem q12_unique_rep_certificate :
    ((List.range 157).all fun d =>
      (((List.range 13).flatMap
          (fun x => (List.range 13).map (fun a => x + 13 * a))).count d) == 1) = true := by
  decide

/-- Инстанс общей теоремы для q = 12 (без перебора — прямой вызов). -/
theorem q12_cover_unique (d : Nat) (hd : d ≤ 156) :
    ∃ x : Nat, x ≤ 12 ∧ ∃ a : Nat, a ≤ 12 ∧ x + a * 13 = d ∧
      ∀ x' : Nat, x' ≤ 12 → ∀ a' : Nat, a' ≤ 12 →
        x' + a' * 13 = d → x' = x ∧ a' = a :=
  universal_cover_unique 12 d (by decide) hd

/-! ### 5. Наивная разностная схема: честная диагностика (q = 12)
    Блоки D1 = {0..12}, D2 = {0,13,...,156}, D3 = -D1, D4 = -D2.
    Разностная схема на наивных блоках имеет ДЫРЫ — это документируется здесь
    как сертификат того, что калибровка книги есть нетривиальная работа. -/

def blockD1 : List Nat := List.range 13
def blockD2 : List Nat := (List.range 13).map (fun a => 13 * a)
def blockD3 : List Nat := (List.range 13).map (fun x => 157 - x)
def blockD4 : List Nat := (List.range 13).map (fun a => 157 - 13 * a)

def diffsOf (B : List Nat) : List Nat :=
  (B.map fun x => (B.map fun y => (x + 157 - y) % 157)).flatten

def allDiffs : List Nat :=
  diffsOf blockD1 ++ diffsOf blockD2 ++ diffsOf blockD3 ++ diffsOf blockD4

def mult157 (d : Nat) : Nat := allDiffs.count d

/-- Зеркало разностной схемы на наивных блоках: mult(d) = mult(N-d) для всех
    d = 1..156 — ноль нарушений, проверено ядром. -/
theorem mirror_q12_diff_schedule :
    ((List.range 156).all fun d =>
      mult157 (d + 1) == mult157 (157 - (d + 1))) = true := by
  decide

/-- Честная диагностика: наивная разностная схема имеет РОВНО 110 дыр.
    Именно поэтому калиброванная книга D1*-D4* — результат перебора, а не
    бесплатное следствие универсальной конструкции. -/
theorem diff_schedule_holes_q12 :
    ((List.range 156).filter (fun d => mult157 (d + 1) == 0)).length = 110 := by
  decide

/-- Все кратности наивной разностной схемы ЧЁТНЫЕ (2..26) — следствие
    зеркальной симметрии каждого разностного множества. -/
theorem diff_schedule_mults_even_q12 :
    ((List.range 156).all fun d => mult157 (d + 1) % 2 == 0) = true := by
  decide

/-! ### 6. Слот для калиброванной книги (миграция Tier II -> Tier I)
    Когда смещения из verify_7vl_tier2.py будут вставлены сюда,
    следующие определения и decide-проверки дадут ядерный сертификат
    профиля 26/104/26 и зеркального закона на всех 24 492 парах:

    def calD1 : List Nat := [ ... калиброванные смещения ... ]
    ... аналогично calD2, calD3, calD4 ...
    def calMult (d : Nat) : Nat :=
      (diffsOf calD1 ++ diffsOf calD2 ++ diffsOf calD3 ++ diffsOf calD4).count d
    theorem cal_profile : ((List.range 156).countP (fun d => calMult (d+1) == 3)) = 26
                      ∧ ((List.range 156).countP (fun d => calMult (d+1) == 4)) = 104
                      ∧ ((List.range 156).countP (fun d => calMult (d+1) == 5)) = 26 := by
      decide
    theorem cal_mirror : ((List.range 156).all fun d =>
      calMult (d + 1) == calMult (157 - (d + 1))) = true := by decide
-/

end DiscreteTime7VL_Z157Certificate

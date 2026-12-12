set_option maxHeartbeats 2000000

namespace ChronogenesisCoreV27

namespace Level0_Difference

abbrev Bit := Bool

def distinguish (a b : Bit) : Bit := a != b

theorem distinguish_group_axioms (a b c : Bit) :
    distinguish a a = false ∧
    distinguish a b = distinguish b a ∧
    distinguish (distinguish a b) c = distinguish a (distinguish b c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem cantor_diagonal_observer_split {α : Type} (obs : α → α → Bit) :
    ¬ ∃ s : α, ∀ x : α, obs s x = !(obs x x) := by
  rintro ⟨s, hs⟩
  have h := hs s
  cases obs s s <;> simp at h

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def subfact : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n + 2 => (n + 1) * (subfact (n + 1) + subfact n)

def delta (n : Nat) : Nat := fact n - subfact n

def channelCapacity (n : Nat) : Nat := n * (n + 1) - 1

theorem subfact_pos_of_ge_two : ∀ n : Nat, n ≥ 2 → subfact n ≥ 1
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by decide
  | 3, _ => by decide
  | n + 4, _ => by
    have h1 := subfact_pos_of_ge_two (n + 3) (by omega)
    have h2 := subfact_pos_of_ge_two (n + 2) (by omega)
    simp only [subfact]
    omega

theorem subfact_le_fact : ∀ n : Nat, subfact n ≤ fact n
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    have h1 := subfact_le_fact (n + 1)
    have h2 := subfact_le_fact n
    have hf : fact (n + 1) = (n + 1) * fact n := rfl
    have hf2 : fact (n + 2) = (n + 2) * fact (n + 1) := rfl
    simp only [subfact]
    nlinarith

theorem delta_step_lower_bound (n : Nat) (hn : n ≥ 2) :
    delta (n + 1) - delta n + 1 ≥ n * delta n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h_le2 := subfact_le_fact (m + 2)
  have h_le3 := subfact_le_fact (m + 3)
  have h_le4 := subfact_le_fact (m + 4)
  have h_f3 : fact (m + 3) = (m + 3) * fact (m + 2) := rfl
  have h_f4 : fact (m + 4) = (m + 4) * fact (m + 3) := rfl
  have h_s4 : subfact (m + 4) = (m + 3) * (subfact (m + 3) + subfact (m + 2)) := rfl
  simp only [delta] at *
  nlinarith

theorem delta_growth_bounds : ∀ n : Nat, n ≥ 4 →
    delta n ≥ n * (n + 1) ∧ delta (n + 1) - delta n > channelCapacity n
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by decide
  | k + 5, _ => by
    have ih := delta_growth_bounds (k + 4) (by omega)
    have h_step : delta (k + 5) - delta (k + 4) > channelCapacity (k + 4) := ih.2
    have h_d4 : delta (k + 4) ≥ (k + 4) * (k + 5) := ih.1
    dsimp [channelCapacity] at h_step
    have h_d5 : delta (k + 5) ≥ (k + 5) * (k + 6) := by nlinarith
    refine ⟨h_d5, ?_⟩
    have h_lb := delta_step_lower_bound (k + 5) (by omega)
    dsimp [channelCapacity]
    nlinarith

def saturationDim : Nat := 3
def stateSpaceCard : Nat := 2 ^ saturationDim
def activeLogicValency : Nat := stateSpaceCard - 1
def hurwitzSystemCount : Nat := saturationDim + 1
def derivedFrictionQuantum : Nat := subfact saturationDim

theorem structural_minimality_of_n3 :
    (2 ^ 1 - 1 = 1 ∧ 2 ^ 2 - 1 = 3) ∧
    (stateSpaceCard = 8 ∧ activeLogicValency = 7 ∧ hurwitzSystemCount = 4) ∧
    (derivedFrictionQuantum = 2 ∧ Nat.Prime derivedFrictionQuantum) ∧
    (∀ n : Nat, n ≥ 3 → (delta (n + 1) - delta n = channelCapacity n ↔ n = saturationDim)) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro n hn
  constructor
  · intro heq
    by_cases h3 : n = 3
    · exact h3
    · have hgt : n ≥ 4 := by omega
      have h_strict := (delta_growth_bounds n hgt).2
      omega
  · intro h3
    subst h3
    decide

end Level0_Difference


namespace Level2_OctonionsAndTamariTime

open Level0_Difference Level1_FanoLogic

abbrev OctBasis := Fin stateSpaceCard

def octMulBasis (i j : OctBasis) : Int × OctBasis :=
  if i.val == 0 then (1, j)
  else if j.val == 0 then (1, i)
  else if i == j then (-1, 0)
  else
    let a := i.val - 1
    let b := j.val - 1
    let c := ((a + 1) ^^^ (b + 1)) - 1
    let sgn : Int :=
      if (b == (a + 1) % 7) || (b == (a + 3) % 7) || (a == (b + 2) % 7) then 1 else -1
    (sgn, ⟨c + 1, by omega⟩)

def octMulSigned (x y : Int × OctBasis) : Int × OctBasis :=
  let (s, k) := octMulBasis x.2 y.2
  (x.1 * y.1 * s, k)

def octAssociator (i j k : OctBasis) : Int × OctBasis :=
  let lhs := octMulSigned (octMulBasis i j) (1, k)
  let rhs := octMulSigned (1, i) (octMulBasis j k)
  (lhs.1 - rhs.1, lhs.2)

theorem four_counting_systems_and_sedenion_collapse :
    let hurwitzDims := (List.range hurwitzSystemCount).map (fun k => 2 ^ k)
    let e2 : OctBasis := 2
    let e3 : OctBasis := 3
    let e6 : OctBasis := 6
    let e7 : OctBasis := 7
    let p1a := octMulBasis e3 e6
    let p1b := octMulBasis e7 e2
    let p2a := octMulSigned (-1, e7) (1, e3)
    let p2b := octMulSigned (-1, e2) (1, e6)
    (hurwitzDims = 1 :: 2 :: 4 :: 8 :: []) ∧
    (hurwitzDims.length = 4) ∧
    (∀ i j : OctBasis, (octMulBasis i j).1 ≠ 0) ∧
    (p1a.2 = p1b.2 ∧ p1a.1 + p1b.1 = 0) ∧
    (p2a.2 = p2b.2 ∧ p2a.1 + p2b.1 = 0) := by
  decide

def allNonAssocTriples : List (OctBasis × OctBasis × OctBasis) :=
  let im : List OctBasis := (1 : OctBasis) :: 2 :: 3 :: 4 :: 5 :: 6 :: 7 :: []
  im.flatMap fun i => im.flatMap fun j => im.filterMap fun k =>
    if (octAssociator i j k).1 != 0 then some (i, j, k) else none

theorem tamari_associator_orientation :
    (allNonAssocTriples.length = 168) ∧
    (allNonAssocTriples.length = psl27Elements.length) ∧
    (∀ t ∈ allNonAssocTriples,
      let (i, j, k) := t
      let asc := octAssociator i j k
      (asc.1 = 2 ∨ asc.1 = -2) ∧
      (octAssociator k j i).1 = - asc.1 ∧
      (octAssociator k j i).2 = asc.2) := by
  decide

end Level2_OctonionsAndTamariTime


namespace Level3_ObserverArithmetic

open Level0_Difference

def absDiff (a b : Nat) : Nat :=
  if a ≥ b then a - b else b - a

def mulSym (eps a b : Nat) : Nat :=
  a * b + eps * absDiff a b

def obsMul (a b : Nat) : Nat :=
  mulSym derivedFrictionQuantum a b

theorem absDiff_comm (a b : Nat) : absDiff a b = absDiff b a := by
  dsimp [absDiff]; split <;> split <;> omega

theorem mulSym_comm (eps a b : Nat) : mulSym eps a b = mulSym eps b a := by
  dsimp [mulSym]; rw [Nat.mul_comm a b, absDiff_comm a b]

theorem mulSym_flexible (eps a b : Nat) :
    mulSym eps (mulSym eps a b) a = mulSym eps a (mulSym eps b a) := by
  rw [mulSym_comm eps b a, mulSym_comm eps (mulSym eps a b) a]

theorem mulSym_triple_mirror (eps a b c : Nat) :
    mulSym eps (mulSym eps c b) a = mulSym eps a (mulSym eps b c) := by
  rw [mulSym_comm eps c b, mulSym_comm eps (mulSym eps b c) a]

private theorem absDiff_of_ge {a b : Nat} (hab : a ≥ b) : absDiff a b = a - b := by
  dsimp [absDiff]; split <;> omega

theorem mulSym_shift_ge {eps a b : Nat} (hab : a ≥ b) (hae : a ≥ eps) :
    mulSym eps a b = (a - eps) * (b + eps) + eps * eps := by
  dsimp [mulSym]
  rw [absDiff_of_ge hab]
  have hL : eps * (a - b) = eps * a - eps * b := Nat.mul_sub_left_distrib eps a b
  rw [hL]
  simp only [Nat.mul_comm eps a]
  have hR : (a - eps) * (b + eps) + eps * eps = a * b + (a * eps - eps * b) := by
    have e1 : (a - eps) * (b + eps) = a * (b + eps) - eps * (b + eps) :=
      Nat.sub_mul a eps (b + eps)
    rw [e1, Nat.mul_add, Nat.mul_add]
    have hge1 : eps * eps ≤ a * eps := Nat.mul_le_mul_right eps hae
    have hge2 : eps * b ≤ a * eps := by
      calc eps * b ≤ eps * a := Nat.mul_le_mul_left eps hab
        _ = a * eps := Nat.mul_comm eps a
    omega
  rw [hR]

theorem unique_friction_quantum_threshold :
    (∀ eps : Nat, eps ≥ 1 → (mulSym eps eps eps = 4 ↔ eps = 2)) ∧
    (∀ u v : Nat, u ≥ v → obsMul (u + 2) (v + 2) = u * (v + 4) + 4) := by
  refine ⟨?_, ?_⟩
  · intro eps heps
    dsimp [mulSym, absDiff]
    split <;> constructor <;> intro h <;> nlinarith
  · intro u v huv
    change mulSym 2 (u + 2) (v + 2) = u * (v + 4) + 4
    have h := mulSym_shift_ge (eps := 2) (a := u + 2) (b := v + 2) (by omega) (by omega)
    have hsub : u + 2 - 2 = u := by omega
    have hadd : v + 2 + 2 = v + 4 := by omega
    rw [hsub, hadd] at h
    exact h

private theorem mulSym2_of_ge {x y : Nat} (hxy : x ≥ y) :
    mulSym 2 x y = x * y + 2 * (x - y) := by
  dsimp [mulSym, absDiff]; split <;> omega

private theorem mulSym2_of_lt {x y : Nat} (hxy : x < y) :
    mulSym 2 x y = x * y + 2 * (y - x) := by
  dsimp [mulSym, absDiff]; split <;> omega

private theorem mulSym2_ge_left_of_ge {a b : Nat} (hb : b ≥ 2) (hab : a ≥ b) :
    mulSym 2 a b ≥ a := by
  rw [mulSym2_of_ge hab]
  have hmul : a * b ≥ a * 2 := Nat.mul_le_mul_left a hb
  omega

private theorem expand_rhs_prod (u d2 c k : Nat) :
    (2 + u + d2) * (2 * c + u * c + 2 * k) =
      4 * c + 4 * (u * c) + u * (u * c) + 2 * (d2 * c) + d2 * (u * c) +
      4 * k + 2 * (u * k) + 2 * (d2 * k) := by
  simp only [Nat.add_mul, Nat.mul_add]
  have t1 : 2 * (2 * c) = 4 * c := (Nat.mul_assoc 2 2 c).symm
  have t2 : u * (2 * c) = 2 * (u * c) := by ac_rfl
  have t3 : d2 * (2 * c) = 2 * (d2 * c) := by ac_rfl
  have t4 : 2 * (2 * k) = 4 * k := (Nat.mul_assoc 2 2 k).symm
  have t5 : u * (2 * k) = 2 * (u * k) := by ac_rfl
  have t6 : d2 * (2 * k) = 2 * (d2 * k) := by ac_rfl
  rw [t1, t2, t3, t4, t5, t6]
  omega

private theorem lhs_canonical (u d2 c k : Nat) (_hbc : 2 + u = c + k) :
    mulSym 2 (mulSym 2 (2 + u + d2) (2 + u)) c + 2 * c =
      4 * c + 4 * (u * c) + u * (u * c) + 4 * (d2 * c) + d2 * (u * c) +
      2 * (4 + 4 * u + u * u + 4 * d2 + d2 * u) := by
  have hab : 2 + u + d2 ≥ 2 + u := by omega
  have hb : 2 + u ≥ 2 := by omega
  have hge_c : 2 + u ≥ c := by omega
  have h_ab_ge_c : mulSym 2 (2 + u + d2) (2 + u) ≥ c :=
    Nat.le_trans hge_c (Nat.le_trans hab (mulSym2_ge_left_of_ge hb hab))
  rw [mulSym2_of_ge h_ab_ge_c, mulSym2_of_ge hab]
  have hsub : 2 + u + d2 - (2 + u) = d2 := by omega
  rw [hsub]
  have h_ab : (2 + u + d2) * (2 + u) + 2 * d2 =
      4 + 4 * u + u * u + 4 * d2 + d2 * u := by
    simp only [Nat.add_mul, Nat.mul_add]
    have hu2 : u * 2 = 2 * u := Nat.mul_comm u 2
    rw [hu2]
    omega
  rw [h_ab]
  have h_abc : (4 + 4 * u + u * u + 4 * d2 + d2 * u) * c =
      4 * c + 4 * (u * c) + u * (u * c) + 4 * (d2 * c) + d2 * (u * c) := by
    simp only [Nat.add_mul, Nat.mul_assoc]
  rw [h_abc, Nat.mul_sub_left_distrib]
  omega

theorem associator_closed_form_ordered (a b c : Nat)
    (hb : b ≥ 2) (hab : a ≥ b) (hbc : b ≥ c) (hcone : obsMul b c ≥ a) :
    obsMul (obsMul a b) c + 2 * (b - c) =
      obsMul a (obsMul b c) + 2 * (a - b) * (2 * c + 3) := by
  change mulSym 2 (mulSym 2 a b) c + 2 * (b - c) =
    mulSym 2 a (mulSym 2 b c) + 2 * (a - b) * (2 * c + 3)
  change mulSym 2 b c ≥ a at hcone
  have h_rhs_le : mulSym 2 a (mulSym 2 b c) + 2 * a =
      a * mulSym 2 b c + 2 * mulSym 2 b c := by
    have h1 : mulSym 2 a (mulSym 2 b c) =
        a * mulSym 2 b c + 2 * (mulSym 2 b c - a) := by
      by_cases heq : a = mulSym 2 b c
      · subst heq; rw [mulSym2_of_ge (Nat.le_refl _)]
      · have hlt : a < mulSym 2 b c := by omega
        rw [mulSym2_of_lt hlt]
    rw [h1, Nat.mul_sub_left_distrib]
    omega
  have ⟨u, hu⟩ : ∃ u, b = 2 + u := ⟨b - 2, by omega⟩
  subst hu
  have ⟨d2, hd2⟩ : ∃ d2, a = 2 + u + d2 := ⟨a - (2 + u), by omega⟩
  subst hd2
  have ⟨k, hck⟩ : ∃ k, 2 + u = c + k := ⟨2 + u - c, by omega⟩
  have hsub_bc : 2 + u - c = k := by omega
  have hsub_ab : 2 + u + d2 - (2 + u) = d2 := by omega
  have h_bc_val : mulSym 2 (2 + u) c = 2 * c + u * c + 2 * k := by
    rw [mulSym2_of_ge (by omega : 2 + u ≥ c), hsub_bc]
    simp only [Nat.add_mul]
  rw [hsub_bc, hsub_ab]
  suffices h_eq :
      (mulSym 2 (mulSym 2 (2 + u + d2) (2 + u)) c + 2 * c) + 2 * k + 2 * (2 + u + d2) =
      (mulSym 2 (2 + u + d2) (mulSym 2 (2 + u) c) + 2 * (2 + u + d2)) +
      2 * d2 * (2 * c + 3) + 2 * c by
    omega
  rw [lhs_canonical u d2 c k hck, h_rhs_le, h_bc_val, expand_rhs_prod u d2 c k]
  have hu_ck : 2 * u + u * u = u * c + u * k := by
    calc 2 * u + u * u = u * 2 + u * u := by rw [Nat.mul_comm 2 u]
      _ = u * (2 + u) := (Nat.mul_add u 2 u).symm
      _ = u * (c + k) := by rw [hck]
      _ = u * c + u * k := Nat.mul_add u c k
  have hd2_ck : 2 * d2 + d2 * u = d2 * c + d2 * k := by
    calc 2 * d2 + d2 * u = d2 * 2 + d2 * u := by rw [Nat.mul_comm 2 d2]
      _ = d2 * (2 + u) := (Nat.mul_add d2 2 u).symm
      _ = d2 * (c + k) := by rw [hck]
      _ = d2 * c + d2 * k := Nat.mul_add d2 c k
  have h_target : 2 * d2 * (2 * c + 3) = 4 * (d2 * c) + 6 * d2 := by
    calc 2 * d2 * (2 * c + 3) = 2 * d2 * (2 * c) + 2 * d2 * 3 := Nat.mul_add _ _ _
      _ = 4 * (d2 * c) + 6 * d2 := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have h_sum1 : 2 * (4 + 4 * u + u * u + 4 * d2 + d2 * u) =
      8 + 4 * u + 2 * (2 * u + u * u) + 4 * d2 + 2 * (2 * d2 + d2 * u) := by
    simp only [Nat.mul_add]; omega
  rw [h_target, h_sum1, hu_ck, hd2_ck]
  simp only [Nat.mul_add]
  omega

theorem left_alternativity_defect (a c : Nat)
    (ha : a ≥ 2) (hac : a ≥ c) (hcone : obsMul a c ≥ a) :
    obsMul a (obsMul a c) - obsMul (obsMul a a) c = 2 * (a - c) := by
  have h := associator_closed_form_ordered a a c ha (Nat.le_refl a) hac hcone
  simp only [Nat.sub_self, Nat.zero_mul, Nat.mul_zero, Nat.add_zero] at h
  omega

theorem obsMul_paradoxes :
    (∀ n : Nat, n ≥ 1 → obsMul 1 n = 3 * n - 2) ∧
    (obsMul (obsMul 2 2) 3 = 14) ∧
    (obsMul 2 (obsMul 2 3) = 28) ∧
    (obsMul (obsMul 2 2) 3 ≠ obsMul 2 (obsMul 2 3)) := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro n hn
  change mulSym 2 1 n = 3 * n - 2
  dsimp [mulSym, absDiff]
  split <;> omega

def IsStdPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def IsDeformedAtom (m : Nat) : Prop :=
  m ≥ 2 ∧ ∀ a b : Nat, a ≥ 2 → b ≥ 2 → obsMul a b ≠ m

theorem shifted_prime_is_deformed_atom {p : Nat} (hp : IsStdPrime p) (hp7 : p ≥ 7) :
    IsDeformedAtom (p + 4) := by
  refine ⟨by omega, ?_⟩
  suffices hge : ∀ a b : Nat, a ≥ 2 → b ≥ 2 → a ≥ b → obsMul a b ≠ p + 4 by
    intro a b ha hb
    by_cases hab : a ≥ b
    · exact hge a b ha hb hab
    · change mulSym 2 a b ≠ p + 4
      rw [mulSym_comm]
      exact hge b a hb ha (Nat.le_of_not_ge hab)
  intro a b ha hb hab h_eq
  obtain ⟨u, rfl⟩ : ∃ u, a = u + 2 := ⟨a - 2, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, b = v + 2 := ⟨b - 2, by omega⟩
  have huv : u ≥ v := by omega
  rw [unique_friction_quantum_threshold.2 huv] at h_eq
  have hp_prod : u * (v + 4) = p := by omega
  have h_dvd : u ∣ p := ⟨v + 4, hp_prod.symm⟩
  rcases hp.2 u h_dvd with hu1 | hup
  · rw [hu1, Nat.one_mul] at hp_prod
    rw [hu1] at huv
    omega
  · rw [hup] at hp_prod
    have hp_pos : 0 < p := by omega
    have h4_lt : 1 < v + 4 := by omega
    have h_lt : p * 1 < p * (v + 4) := Nat.mul_lt_mul_of_pos_left h4_lt hp_pos
    rw [Nat.mul_one, hp_prod] at h_lt
    exact Nat.lt_irrefl p h_lt

def isAtomBool (m : Nat) : Bool :=
  if m < 2 then false
  else if m < 4 then true
  else if m == 4 then false
  else
    let target := m - 4
    let us := List.range (target / 4 + 1)
    !(us.any fun u =>
        u ≥ 1 && (List.range (u + 1)).any fun v => u * (v + 4) == target)

theorem deformed_atoms_up_to_100 :
    (obsMul 2 5 = 16 ∧ obsMul 4 4 = 16) ∧
    ((List.range 101).filter isAtomBool).length = 48 := by
  decide

end Level3_ObserverArithmetic


namespace Level4_UniversalCover

def modN (q : Nat) : Nat := q * q + q + 1
def inBlockA (q x : Nat) : Prop := x ≤ q
def inBlockB (q y : Nat) : Prop := ∃ a : Nat, a ≤ q ∧ y = a * (q + 1)

theorem universal_zero_hole_cover (q d : Nat) (hq : 1 ≤ q) (hd1 : 1 ≤ d) (hd2 : d ≤ q * q + q) :
    ∃ x y : Nat, inBlockA q x ∧ inBlockB q y ∧ (x + y) % modN q = d := by
  let a := d / (q + 1)
  let b := d % (q + 1)
  have hq1_pos : 0 < q + 1 := Nat.succ_pos q
  have hb_le : b ≤ q := Nat.le_of_lt_succ (Nat.mod_lt d hq1_pos)
  have ha_le : a ≤ q := by
    have hlt_mul : d < (q + 1) * (q + 1) := by
      have : (q + 1) * (q + 1) = q * q + q + q + 1 := by
        simp only [Nat.add_mul, Nat.mul_add]; omega
      omega
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt_mul)
  have hdiv_mod : b + a * (q + 1) = d := by
    have h := Nat.mod_add_div d (q + 1)
    rw [Nat.mul_comm (q + 1) a] at h
    exact h
  have hd_lt_N : d < modN q := by dsimp [modN]; omega
  refine ⟨b, a * (q + 1), hb_le, ⟨a, ha_le, rfl⟩, ?_⟩
  rw [hdiv_mod]
  exact Nat.mod_eq_of_lt hd_lt_N

theorem composite_order12_from_6_and_10 :
    modN 6 = 43 ∧
    modN 10 = 111 ∧
    modN 12 = 157 ∧
    modN 6 + modN 10 + 3 = modN 12 := by
  decide

end Level4_UniversalCover


namespace Level5_E8GolayAndMagicSquare

open Level0_Difference Level1_FanoLogic

def derDim : Nat → Nat
  | 1 => 0
  | 2 => 0
  | 4 => 3
  | 8 => 14
  | _ => 0

def titsMagicDim (d1 d2 : Nat) : Nat :=
  let derJ3 (d : Nat) : Nat :=
    match d with
    | 1 => 3
    | 2 => 8
    | 4 => 21
    | 8 => 52
    | _ => 0
  derDim d1 + derJ3 d2 + (d1 - 1) * (3 * d2 + 2)

theorem freudenthal_tits_magic_square_e8 :
    let dims := 1 :: 2 :: 4 :: 8 :: []
    (dims.map (titsMagicDim 1) = 3 :: 8 :: 21 :: 52 :: []) ∧
    (dims.map (titsMagicDim 2) = 8 :: 16 :: 35 :: 78 :: []) ∧
    (dims.map (titsMagicDim 4) = 21 :: 35 :: 66 :: 133 :: []) ∧
    (dims.map (titsMagicDim 8) = 52 :: 78 :: 133 :: 248 :: []) ∧
    (∀ d1 ∈ dims, ∀ d2 ∈ dims, titsMagicDim d1 d2 = titsMagicDim d2 d1) ∧
    (titsMagicDim 8 8 = 240 + stateSpaceCard) := by
  decide

def fanoLineMasks : List UInt8 :=
  allPolarLines.map fun L =>
    L.foldl (fun acc p => acc ||| (1 <<< p.val.toUInt8)) 0

def popcount8 (x : UInt8) : Nat :=
  (List.range 8).foldl (fun acc i => acc + ((x >>> i.toUInt8) &&& 1).toNat) 0

def hamming8Codewords : List UInt8 :=
  (List.range 256).filterMap fun n =>
    let b : UInt8 := n.toUInt8
    let ortho := fanoLineMasks.all fun m => popcount8 (b &&& m) % 2 == 0
    let evenPar := popcount8 b % 2 == 0
    if ortho && evenPar then some b else none

theorem fano_hamming8_error_autocorrection :
    (hamming8Codewords.length = 16) ∧
    (∀ c1 ∈ hamming8Codewords, ∀ c2 ∈ hamming8Codewords,
      c1 ≠ c2 → 4 ≤ popcount8 (c1 ^^^ c2)) ∧
    (∀ u ∈ hamming8Codewords, ∀ bit : Fin 8,
      let corrupted := u ^^^ ((1 : UInt8) <<< bit.val.toUInt8)
      (hamming8Codewords.filter fun w => popcount8 (corrupted ^^^ w) ≤ 1) = u :: []) := by
  decide

abbrev PackedRoot8 := UInt64

def packCoord (c : Int) : UInt64 := ((c + 8).toNat.toUInt64) &&& 0xF
def unpackCoord (r : PackedRoot8) (i : Nat) : Int :=
  (((r >>> (i * 4).toUInt64) &&& 0xF).toNat : Int) - 8

def packRoot8 (coords : List Int) : PackedRoot8 :=
  (List.range 8).foldl (fun acc i =>
    acc ||| (packCoord (coords.getD i 0) <<< (i * 4).toUInt64)) 0

def fastDot8 (r1 r2 : PackedRoot8) : Int :=
  (List.range 8).foldl (fun acc i => acc + unpackCoord r1 i * unpackCoord r2 i) 0

def d8Roots : List PackedRoot8 :=
  (List.range 8).flatMap fun i =>
    (List.range 8).flatMap fun j =>
      if i < j then
        ((-2 : Int) :: 2 :: []).flatMap fun si =>
          ((-2 : Int) :: 2 :: []).map fun sj =>
            packRoot8 ((List.range 8).map fun k => if k == i then si else if k == j then sj else 0)
      else []

def spinorRoots : List PackedRoot8 :=
  (List.range 256).filterMap fun mask =>
    let b : UInt8 := mask.toUInt8
    if popcount8 b % 2 == 0 then
      some (packRoot8 ((List.range 8).map fun i => if ((b >>> i.toUInt8) &&& 1) == 1 then -1 else 1))
    else none

def e8Roots : List PackedRoot8 := d8Roots ++ spinorRoots

def fastWeylReflect8 (alpha beta : PackedRoot8) : PackedRoot8 :=
  let k := fastDot8 alpha beta / 4
  packRoot8 ((List.range 8).map fun i => unpackCoord beta i - k * unpackCoord alpha i)

def e8SimpleRoots : List PackedRoot8 :=
  (( 1 :: -1 :: -1 :: -1 :: -1 :: -1 :: -1 :: 1 :: []) ::
   ( 2 ::  2 ::  0 ::  0 ::  0 ::  0 ::  0 :: 0 :: []) ::
   (-2 ::  2 ::  0 ::  0 ::  0 ::  0 ::  0 :: 0 :: []) ::
   ( 0 :: -2 ::  2 ::  0 ::  0 ::  0 ::  0 :: 0 :: []) ::
   ( 0 ::  0 :: -2 ::  2 ::  0 ::  0 ::  0 :: 0 :: []) ::
   ( 0 ::  0 ::  0 :: -2 ::  2 ::  0 ::  0 :: 0 :: []) ::
   ( 0 ::  0 ::  0 ::  0 :: -2 ::  2 ::  0 :: 0 :: []) ::
   ( 0 ::  0 ::  0 ::  0 ::  0 :: -2 ::  2 :: 0 :: []) :: []).map packRoot8

def computedCartanE8 : List (List Int) :=
  e8SimpleRoots.map fun ai => e8SimpleRoots.map fun aj => fastDot8 ai aj / 4

def expectedCartanE8 : List (List Int) :=
  ( 2 ::  0 :: -1 ::  0 ::  0 ::  0 ::  0 ::  0 :: []) ::
  ( 0 ::  2 ::  0 :: -1 ::  0 ::  0 ::  0 ::  0 :: []) ::
  (-1 ::  0 ::  2 :: -1 ::  0 ::  0 ::  0 ::  0 :: []) ::
  ( 0 :: -1 :: -1 ::  2 :: -1 ::  0 ::  0 ::  0 :: []) ::
  ( 0 ::  0 ::  0 :: -1 ::  2 :: -1 ::  0 ::  0 :: []) ::
  ( 0 ::  0 ::  0 ::  0 :: -1 ::  2 :: -1 ::  0 :: []) ::
  ( 0 ::  0 ::  0 ::  0 ::  0 :: -1 ::  2 :: -1 :: []) ::
  ( 0 ::  0 ::  0 ::  0 ::  0 ::  0 :: -1 ::  2 :: []) :: []

theorem e8_root_system_240_closed :
    (e8Roots.length = 240) ∧
    (∀ r ∈ e8Roots, fastDot8 r r = 8) ∧
    (e8SimpleRoots.all fun r => e8Roots.contains r) ∧
    (computedCartanE8 = expectedCartanE8) ∧
    (let rootSet := e8Roots
     rootSet.all fun a => rootSet.all fun b => rootSet.contains (fastWeylReflect8 a b)) := by
  decide

def reverse8 (x : UInt8) : UInt8 :=
  (List.range 8).foldl (fun acc i =>
    acc ||| (((x >>> i.toUInt8) &&& 1) <<< (7 - i).toUInt8)) 0

def golay24WeightSpectrum : Array Nat := Id.run do
  let h8 := hamming8Codewords.toArray
  let h8Star := h8.map reverse8
  let mut hist := Array.replicate 25 0
  for a in h8 do
    for b in h8 do
      for c in h8Star do
        let w := popcount8 (a ^^^ c) + popcount8 (b ^^^ c) + popcount8 (a ^^^ b ^^^ c)
        hist := hist.set! w (hist[w]! + 1)
  return hist

theorem golay24_exact_spectrum :
    let hist := golay24WeightSpectrum
    (hist.foldl (· + ·) 0 = 4096) ∧
    (hist[0]! = 1) ∧
    (hist[8]! = 759) ∧
    (hist[12]! = 2576) ∧
    (hist[16]! = 759) ∧
    (hist[24]! = 1) ∧
    (∀ w : Nat, w < 25 → w ≠ 0 → w ≠ 8 → w ≠ 12 → w ≠ 16 → w ≠ 24 → hist[w]! = 0) := by
  decide

end Level5_E8GolayAndMagicSquare


namespace Level6_TamariK4AndPregeometricTime

open Level0_Difference Level2_OctonionsAndTamariTime

inductive AssocTree where
  | leaf : AssocTree
  | node : AssocTree → AssocTree → AssocTree
deriving DecidableEq, Repr

def catalanTrees : Nat → List AssocTree
  | 0 => .leaf :: []
  | n + 1 =>
    (List.range (n + 1)).flatMap fun k =>
      (catalanTrees k).flatMap fun L =>
        (catalanTrees (n - k)).map fun R =>
          .node L R

def tamariStep : AssocTree → List AssocTree
  | .leaf => []
  | .node L R =>
    let rootMove := match L with
      | .node X Y => (.node X (.node Y R)) :: []
      | .leaf => []
    let leftMoves := (tamariStep L).map fun L' => .node L' R
    let rightMoves := (tamariStep R).map fun R' => .node L R'
    rootMove ++ leftMoves ++ rightMoves

def k4States : List AssocTree := catalanTrees 3

def k4Edges : List (AssocTree × AssocTree) :=
  k4States.flatMap fun u => (tamariStep u).map fun v => (u, v)

def reachableFuture (u : AssocTree) : List AssocTree :=
  let s1 := tamariStep u
  let s2 := s1.flatMap tamariStep
  let s3 := s2.flatMap tamariStep
  let s4 := s3.flatMap tamariStep
  (s1 ++ s2 ++ s3 ++ s4).eraseDups

def pastOriginK4 : AssocTree :=
  .node (.node (.node .leaf .leaf) .leaf) .leaf

def futureSinkK4 : AssocTree :=
  .node .leaf (.node .leaf (.node .leaf .leaf))

theorem tamari_k4_pregeometric_time_arrow :
    (k4States.length = 14) ∧
    (k4Edges.length = 21) ∧
    (∀ u ∈ k4States, u ∉ reachableFuture u) ∧
    (∀ u ∈ k4States, ∀ v ∈ reachableFuture u, u ∉ reachableFuture v) ∧
    (futureSinkK4 ∈ reachableFuture pastOriginK4) ∧
    (∃ mid2 ∈ tamariStep pastOriginK4,
      futureSinkK4 ∈ tamariStep mid2) ∧
    (∃ m1 ∈ tamariStep pastOriginK4, ∃ m2 ∈ tamariStep m1,
      futureSinkK4 ∈ tamariStep m2) := by
  decide

end Level6_TamariK4AndPregeometricTime


namespace Level7_OctonionPentagonCocycle

open Level0_Difference Level2_OctonionsAndTamariTime

abbrev OctVec := Fin 8 → Int

def octZero : OctVec := fun _ => 0

def octBasisVec (i : OctBasis) : OctVec :=
  fun k => if k == i then 1 else 0

def octAdd (u v : OctVec) : OctVec :=
  fun k => u k + v k

def octSub (u v : OctVec) : OctVec :=
  fun k => u k - v k

def octMulVec (u v : OctVec) : OctVec :=
  fun k =>
    (List.finRange 8).foldl (fun acc i =>
      (List.finRange 8).foldl (fun acc2 j =>
        let (s, idx) := octMulBasis i j
        if idx == k then acc2 + u i * v j * s else acc2) acc) 0

def octAssocVec (u v w : OctVec) : OctVec :=
  octSub (octMulVec (octMulVec u v) w) (octMulVec u (octMulVec v w))

def imagBasis7 : List OctBasis :=
  (1 : OctBasis) :: 2 :: 3 :: 4 :: 5 :: 6 :: 7 :: []

def octEq (u v : OctVec) : Bool :=
  (List.finRange 8).all fun k => u k == v k

theorem octonion_maclane_pentagon_cocycle :
    let quads := imagBasis7.flatMap fun i =>
      imagBasis7.flatMap fun j =>
        imagBasis7.flatMap fun k =>
          imagBasis7.map fun l => (i, j, k, l)
    (quads.length = 2401) ∧
    (quads.all fun (i, j, k, l) =>
      let a := octBasisVec i
      let b := octBasisVec j
      let c := octBasisVec k
      let d := octBasisVec l
      let path2 := octAdd (octAssocVec (octMulVec a b) c d)
                          (octAssocVec a b (octMulVec c d))
      let path3 := octAdd (octAdd (octMulVec (octAssocVec a b c) d)
                                  (octAssocVec a (octMulVec b c) d))
                          (octMulVec a (octAssocVec b c d))
      octEq path2 path3) ∧
    ((quads.filter fun (i, j, k, l) =>
      let a := octBasisVec i
      let b := octBasisVec j
      let c := octBasisVec k
      let d := octBasisVec l
      let totalDefect := octAdd (octAssocVec (octMulVec a b) c d)
                                (octAssocVec a b (octMulVec c d))
      !octEq totalDefect octZero).length = 1764) := by
  decide

end Level7_OctonionPentagonCocycle


namespace Level8_ObserverFactorizationBranching

open Level0_Difference Level3_ObserverArithmetic

def obsFactorPairs (m : Nat) : List (Nat × Nat) :=
  (List.range (m + 1)).flatMap fun a =>
    (List.range (a + 1)).filterMap fun b =>
      if a ≥ 2 && b ≥ 2 && obsMul a b == m then some (a, b) else none

theorem observer_factorization_paradoxes :
    (obsFactorPairs 16 = (5, 2) :: (4, 4) :: []) ∧
    (isAtomBool 2 = true ∧ isAtomBool 3 = true ∧ isAtomBool 10 = true) ∧
    (obsMul 2 10 = 28 ∧ obsMul 2 (obsMul 2 3) = 28) ∧
    (obsFactorPairs 14 = (4, 3) :: [] ∧ obsMul (obsMul 2 2) 3 = 14) ∧
    (((List.range 59).map (· + 2)).filter (fun m => (obsFactorPairs m).length == 0)).length = 28 ∧
    (((List.range 59).map (· + 2)).filter (fun m => (obsFactorPairs m).length == 1)).length = 28 ∧
    (((List.range 59).map (· + 2)).filter (fun m => (obsFactorPairs m).length ≥ 2) =
      16 :: 28 :: 52 :: []) := by
  decide

end Level8_ObserverFactorizationBranching


namespace Level9_PregeometricInformationEntropy

open Level6_TamariK4AndPregeometricTime

def leafDepths : AssocTree → List Nat
  | .leaf => 0 :: []
  | .node L R =>
    (leafDepths L).map (· + 1) ++ (leafDepths R).map (· + 1)

def memoryCost (t : AssocTree) : Nat :=
  (leafDepths t).foldl (· + ·) 0

def stackDepth : AssocTree → Nat
  | .leaf => 0
  | .node L R => 1 + Nat.max (stackDepth L) (stackDepth R)

def balancedCenterK4 : AssocTree :=
  .node (.node .leaf .leaf) (.node .leaf .leaf)

theorem k4_information_profile_dynamics :
    (memoryCost pastOriginK4 = 9 ∧ stackDepth pastOriginK4 = 3) ∧
    (memoryCost futureSinkK4 = 9 ∧ stackDepth futureSinkK4 = 3) ∧
    (memoryCost balancedCenterK4 = 8 ∧ stackDepth balancedCenterK4 = 2) ∧
    (∀ e ∈ k4Edges, leafDepths e.1 ≠ leafDepths e.2) ∧
    ((k4Edges.filter fun e => memoryCost e.2 < memoryCost e.1).length = 6) ∧
    ((k4Edges.filter fun e => memoryCost e.2 > memoryCost e.1).length = 6) ∧
    ((k4Edges.filter fun e => memoryCost e.2 == memoryCost e.1).length = 9) := by
  decide

end Level9_PregeometricInformationEntropy

end ChronogenesisCoreV27

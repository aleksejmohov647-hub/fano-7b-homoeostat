/-!
  Kritov_03d3b6_SoNBasisCommutator.lean (v26 — Part 1/3)
  Matrix Primitives & Elementary Rotation Generators J_{ab}
-/

namespace Kritov03d3b6

def sumNat : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumNat k f + f k

theorem sumNat_single (k target : Nat) (f : Nat → Int)
    (ht : target < k) (hzero : ∀ m, m < k → m ≠ target → f m = 0) :
    sumNat k f = f target := by
  induction k with
  | zero => exact absurd ht (Nat.not_lt_zero target)
  | succ n ih =>
    unfold sumNat
    by_cases hnt : n = target
    · subst hnt
      have hpre : ∀ m, m < n → f m = 0 := fun m hm =>
        hzero m (Nat.lt_succ_of_lt hm) (Nat.ne_of_lt hm)
      have hsum0 : ∀ (r : Nat), (∀ m, m < r → f m = 0) → sumNat r f = 0 := by
        intro r
        induction r with
        | zero => intro _; rfl
        | succ m' ihm =>
          intro hr
          unfold sumNat
          rw [ihm (fun x hx => hr x (Nat.lt_succ_of_lt hx)), hr m' (Nat.lt_succ_self m')]
          rfl
      rw [hsum0 n hpre, Int.zero_add]
    · have ht' : target < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ht) (Ne.symm hnt)
      rw [ih ht' (fun m hm hne => hzero m (Nat.lt_succ_of_lt hm) hne),
          hzero n (Nat.lt_succ_self n) hnt, Int.add_zero]

def matMul {N : Nat} (A B : Fin N → Fin N → Int) (i j : Fin N) : Int :=
  sumNat N (fun m => if hm : m < N then A i ⟨m, hm⟩ * B ⟨m, hm⟩ j else 0)

def lieBracket {N : Nat} (A B : Fin N → Fin N → Int) (i j : Fin N) : Int :=
  matMul A B i j - matMul B A i j

def matNeg {N : Nat} (A : Fin N → Fin N → Int) (i j : Fin N) : Int :=
  - A i j

def matZero {N : Nat} (_i _j : Fin N) : Int := 0

/-- Boolean-to-integer indicator (`true ↦ 1`, `false ↦ 0`), completely free of `Decidable` instances. -/
def b2i (b : Bool) : Int :=
  match b with
  | true => 1
  | false => 0

theorem bool_and_false (b : Bool) : (b && false) = false := by
  cases b <;> rfl

theorem nat_beq_self : ∀ (n : Nat), Nat.beq n n = true
  | 0 => rfl
  | k + 1 => nat_beq_self k

theorem nat_eq_of_beq_true : ∀ {m n : Nat}, Nat.beq m n = true → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | m + 1, n + 1, h => congrArg Nat.succ (nat_eq_of_beq_true h)

theorem fin_beq_true {N : Nat} {a b : Fin N} (h : a = b) : (a == b) = true := by
  subst h
  change Nat.beq a.val a.val = true
  exact nat_beq_self a.val

theorem fin_beq_false {N : Nat} {a b : Fin N} (h : a ≠ b) : (a == b) = false := by
  change Nat.beq a.val b.val = false
  cases hb : Nat.beq a.val b.val
  · rfl
  · exact absurd (Fin.ext (nat_eq_of_beq_true hb)) h

theorem fin_bne_true {N : Nat} {a b : Fin N} (h : a ≠ b) : (a != b) = true := by
  change (!(a == b)) = true
  rw [fin_beq_false h]
  rfl

theorem fin_bne_false {N : Nat} {a b : Fin N} (h : a = b) : (a != b) = false := by
  change (!(a == b)) = false
  rw [fin_beq_true h]
  rfl

/-- Elementary rotation generator `J u v = E_{u,v} - E_{v,u}` (identically `0` if `u = v`). -/
def J {N : Nat} (u v i j : Fin N) : Int :=
  b2i ((u != v) && (u == i) && (v == j)) - b2i ((u != v) && (v == i) && (u == j))

theorem J_skew {N : Nat} (u v i j : Fin N) :
    J u v i j = - J u v j i := by
  unfold J
  by_cases huv : u = v
  · rw [fin_bne_false huv]; rfl
  · rw [fin_bne_true huv]
    by_cases hui : u = i
    · subst hui
      rw [fin_beq_true (rfl : u = u)]
      by_cases hvj : v = j
      · subst hvj
        rw [fin_beq_true (rfl : v = v), fin_beq_false huv, fin_beq_false (Ne.symm huv)]
        rfl
      · rw [fin_beq_false hvj, fin_beq_false (Ne.symm huv),
            bool_and_false, bool_and_false, bool_and_false (true && (u == j))]
        rfl
    · rw [fin_beq_false hui]
      by_cases hvi : v = i
      · subst hvi
        rw [fin_beq_true (rfl : v = v)]
        by_cases huj : u = j
        · subst huj
          rw [fin_beq_true (rfl : u = u), fin_beq_false (Ne.symm huv)]
          rfl
        · rw [fin_beq_false huj,
              bool_and_false, bool_and_false, bool_and_false (true && (v == j))]
          rfl
      · rw [fin_beq_false hvi]
        by_cases hvj : v = j
        · subst hvj
          rw [fin_beq_true (rfl : v = v), bool_and_false, bool_and_false]
          rfl
        · rw [fin_beq_false hvj, bool_and_false]
          by_cases huj : u = j
          · subst huj
            rw [fin_beq_true (rfl : u = u), bool_and_false]
            rfl
          · rw [fin_beq_false huj]; rfl

theorem J_antisymm {N : Nat} (u v i j : Fin N) :
    J v u i j = - J u v i j := by
  unfold J
  by_cases huv : u = v
  · subst huv; rw [fin_bne_false (rfl : u = u)]; rfl
  · rw [fin_bne_true (Ne.symm huv), fin_bne_true huv]
    by_cases hui : u = i
    · subst hui
      rw [fin_beq_true (rfl : u = u), fin_beq_false (Ne.symm huv)]
      by_cases hvj : v = j
      · subst hvj
        rw [fin_beq_true (rfl : v = v)]
        rfl
      · rw [fin_beq_false hvj, bool_and_false, bool_and_false]; rfl
    · rw [fin_beq_false hui]
      by_cases hvi : v = i
      · subst hvi
        rw [fin_beq_true (rfl : v = v)]
        by_cases huj : u = j
        · subst huj
          rw [fin_beq_true (rfl : u = u)]
          rfl
        · rw [fin_beq_false huj, bool_and_false, bool_and_false]; rfl
      · rw [fin_beq_false hvi]; rfl

theorem J_antisymm_mat {N : Nat} (u v : Fin N) :
    J v u = matNeg (J u v) := by
  funext i j
  exact J_antisymm u v i j

theorem J_diag_zero {N : Nat} (u i j : Fin N) :
    J u u i j = 0 := by
  unfold J
  rw [fin_bne_false (rfl : u = u)]
  rfl

theorem J_diag_matZero {N : Nat} (u : Fin N) :
    J u u = matZero := by
  funext i j
  exact J_diag_zero u i j

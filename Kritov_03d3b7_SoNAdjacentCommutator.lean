/-!
  Kritov_03d3b7_SoNAdjacentCommutator.lean (v38 — Block 1/2)
  Standalone Zero-Sorry Certificate for Adjacent-Edge Commutators in `so(N)`:
  `[J_{ab}, J_{bc}] = J_{ac}` for pairwise distinct `a, b, c : Fin N`.
-/

namespace Kritov03d3b7

def sumNat : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumNat k f + f k

theorem sumNat_congr : ∀ (k : Nat) (f g : Nat → Int),
    (∀ m, m < k → f m = g m) → sumNat k f = sumNat k g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
    unfold sumNat
    rw [sumNat_congr k f g (fun m hm => h m (Nat.lt_succ_of_lt hm)), h k (Nat.lt_succ_self k)]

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

def J {N : Nat} (u v i j : Fin N) : Int :=
  b2i ((u != v) && (u == i) && (v == j)) - b2i ((u != v) && (v == i) && (u == j))

theorem J_antisymm {N : Nat} (u v i j : Fin N) :
    J v u i j = - J u v i j := by
  unfold J
  by_cases huv : u = v
  · subst huv; omega
  · rw [fin_bne_true (Ne.symm huv), fin_bne_true huv]
    by_cases hui : u = i
    · subst hui
      rw [fin_beq_true (rfl : u = u), fin_beq_false (Ne.symm huv)]
      by_cases hvj : v = j
      · subst hvj; rw [fin_beq_true (rfl : v = v)]; rfl
      · rw [fin_beq_false hvj, bool_and_false, bool_and_false]; rfl
    · rw [fin_beq_false hui]
      by_cases hvi : v = i
      · subst hvi
        rw [fin_beq_true (rfl : v = v)]
        by_cases huj : u = j
        · subst huj; rw [fin_beq_true (rfl : u = u)]; rfl
        · rw [fin_beq_false huj, bool_and_false, bool_and_false]; rfl
      · rw [fin_beq_false hvi]; rfl

theorem J_skew {N : Nat} (u v i j : Fin N) :
    J u v j i = - J u v i j := by
  rw [← J_antisymm u v i j]
  unfold J
  by_cases huv : u = v
  · subst huv; omega
  · rw [fin_bne_true huv, fin_bne_true (Ne.symm huv)]
    by_cases hui : u = i
    · subst hui
      rw [fin_beq_true (rfl : u = u), fin_beq_false (Ne.symm huv)]
      by_cases hvj : v = j
      · subst hvj; rw [fin_beq_true (rfl : v = v), bool_and_false]; rfl
      · rw [fin_beq_false hvj, bool_and_false]; rfl
    · rw [fin_beq_false hui]
      by_cases hvi : v = i
      · subst hvi
        rw [fin_beq_true (rfl : v = v)]
        by_cases huj : u = j
        · subst huj; rw [fin_beq_true (rfl : u = u), bool_and_false]; rfl
        · rw [fin_beq_false huj, bool_and_false, bool_and_false]; rfl
      · rw [fin_beq_false hvi, bool_and_false, bool_and_false]; rfl

theorem matMul_J_adj {N : Nat} (a b c i j : Fin N)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    matMul (J a b) (J b c) i j =
      b2i ((a == i) && (c == j)) := by
  unfold matMul
  have hsingle :
      sumNat N (fun m => if hm : m < N then J a b i ⟨m, hm⟩ * J b c ⟨m, hm⟩ j else 0) =
      (if hm : b.val < N then J a b i ⟨b.val, hm⟩ * J b c ⟨b.val, hm⟩ j else 0) := by
    apply sumNat_single N b.val _ b.isLt
    intro m hm hmb
    rw [dite_eq_left hm]
    have hmb_fin : b ≠ (⟨m, hm⟩ : Fin N) := fun h => hmb (congrArg Fin.val h).symm
    by_cases ham : a = ⟨m, hm⟩
    · have hcm_fin : c ≠ (⟨m, hm⟩ : Fin N) := fun h => hac (ham.trans h.symm)
      have h2 : J b c ⟨m, hm⟩ j = 0 := by
        unfold J
        rw [fin_bne_true hbc, fin_beq_false hmb_fin, fin_beq_false hcm_fin]
        rfl
      rw [h2, Int.mul_zero]
    · have h1 : J a b i ⟨m, hm⟩ = 0 := by
        unfold J
        rw [fin_bne_true hab, fin_beq_false ham, fin_beq_false hmb_fin,
            bool_and_false, bool_and_false]
        rfl
      rw [h1, Int.zero_mul]
  rw [hsingle, dite_eq_left b.isLt]
  have hJb : J a b i b = b2i (a == i) := by
    unfold J
    rw [fin_bne_true hab, fin_beq_true (rfl : b = b), fin_beq_false hab, bool_and_false]
    by_cases hai : a = i
    · subst hai; rw [fin_beq_true (rfl : a = a)]; rfl
    · rw [fin_beq_false hai]; rfl
  have hJc : J b c b j = b2i (c == j) := by
    unfold J
    rw [fin_bne_true hbc, fin_beq_true (rfl : b = b), fin_beq_false (Ne.symm hbc)]
    by_cases hcj : c = j
    · subst hcj; rw [fin_beq_true (rfl : c = c)]; rfl
    · rw [fin_beq_false hcj]; rfl
  rw [hJb, hJc]
  by_cases hai : a = i
  · subst hai
    rw [fin_beq_true (rfl : a = a)]
    by_cases hcj : c = j
    · subst hcj; rw [fin_beq_true (rfl : c = c)]; rfl
    · rw [fin_beq_false hcj]; rfl
  · rw [fin_beq_false hai]
    by_cases hcj : c = j
    · subst hcj; rw [fin_beq_true (rfl : c = c)]; rfl
    · rw [fin_beq_false hcj]; rfl

theorem matMul_J_adj_rev {N : Nat} (a b c i j : Fin N)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    matMul (J b c) (J a b) i j =
      b2i ((c == i) && (a == j)) := by
  have htranspose : matMul (J b c) (J a b) i j = matMul (J a b) (J b c) j i := by
    unfold matMul
    apply sumNat_congr
    intro m hm
    rw [dite_eq_left hm, dite_eq_left hm]
    rw [J_skew b c i ⟨m, hm⟩, J_skew a b ⟨m, hm⟩ j]
    rw [Int.neg_mul_neg, Int.mul_comm]
  rw [htranspose, matMul_J_adj a b c j i hab hbc hac]
  by_cases hci : c = i
  · subst hci
    rw [fin_beq_true (rfl : c = c)]
    by_cases haj : a = j
    · subst haj; rw [fin_beq_true (rfl : a = a)]; rfl
    · rw [fin_beq_false haj]; rfl
  · rw [fin_beq_false hci]
    by_cases haj : a = j
    · subst haj; rw [fin_beq_true (rfl : a = a)]; rfl
    · rw [fin_beq_false haj]; rfl

/-- Orientation 1: `[J_{ab}, J_{bc}] = J_{ac}`. -/
theorem lieBracket_J_adj {N : Nat} (a b c i j : Fin N)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    lieBracket (J a b) (J b c) i j = J a c i j := by
  unfold lieBracket
  rw [matMul_J_adj a b c i j hab hbc hac, matMul_J_adj_rev a b c i j hab hbc hac]
  unfold J
  rw [fin_bne_true hac]
  by_cases hai : a = i
  · subst hai
    rw [fin_beq_true (rfl : a = a), fin_beq_false (Ne.symm hac)]
    by_cases hcj : c = j
    · subst hcj; rw [fin_beq_true (rfl : c = c)]; rfl
    · rw [fin_beq_false hcj, bool_and_false]; rfl
  · rw [fin_beq_false hai]
    by_cases hci : c = i
    · subst hci
      rw [fin_beq_true (rfl : c = c)]
      by_cases haj : a = j
      · subst haj; rw [fin_beq_true (rfl : a = a)]; rfl
      · rw [fin_beq_false haj, bool_and_false]; rfl
    · rw [fin_beq_false hci]; rfl

theorem lieBracket_J_adj_mat {N : Nat} (a b c : Fin N)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    lieBracket (J a b) (J b c) = J a c := by
  funext i j
  exact lieBracket_J_adj a b c i j hab hbc hac

end Kritov03d3b7

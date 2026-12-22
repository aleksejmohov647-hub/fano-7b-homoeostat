/-!
# SlGeneration: Автономный модуль порождения полного базиса `sl(W_n)` на чистом `Init`
-/

namespace CliffordOdd.SlGeneration

abbrev Mat (m : Nat) := Fin m → Fin m → Int

def matAdd {m : Nat} (A B : Mat m) : Mat m := fun i j => A i j + B i j
def matSub {m : Nat} (A B : Mat m) : Mat m := fun i j => A i j - B i j
def matSmul {m : Nat} (c : Int) (A : Mat m) : Mat m := fun i j => c * A i j
def matTrans {m : Nat} (A : Mat m) : Mat m := fun i j => A j i

def matMul {m : Nat} (A B : Mat m) : Mat m :=
  fun i j => Fin.foldl m (fun acc k => acc + A i k * B k j) 0

def matComm {m : Nat} (A B : Mat m) : Mat m :=
  matSub (matMul A B) (matMul B A)

/-- Элементарная матричная единица `E_{u,v}`. -/
def elemE {m : Nat} (u v : Fin m) : Mat m :=
  fun i j => if i = u ∧ j = v then 1 else 0

/-- Элементарная симметрическая матрица `S_{u,v} = E_{u,v} + E_{v,u}`. -/
def elemSym {m : Nat} (u v : Fin m) : Mat m :=
  matAdd (elemE u v) (elemE v u)

/-- Элементарная кососимметрическая матрица `A_{u,v} = E_{u,v} - E_{v,u}` (`∈ so(m)`). -/
def elemSkew {m : Nat} (u v : Fin m) : Mat m :=
  matSub (elemE u v) (elemE v u)

/-- Картановская диагональ `H_{u,v} = E_{u,u} - E_{v,v}` (`∈ sl(m)`). -/
def elemCartan {m : Nat} (u v : Fin m) : Mat m :=
  matSub (elemE u u) (elemE v v)

/-! ### Базовые свёртки и билинейность `matMul` на чистом `Init` -/

theorem foldl_zero (m : Nat) (f : Fin m → Int) (hz : ∀ k : Fin m, f k = 0) :
    Fin.foldl m (fun acc k => acc + f k) 0 = 0 := by
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) => acc + f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 = 0 := by
    intro lim; induction lim with
    | zero => intro _; rfl
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl), hz ⟨d, hl⟩, Int.zero_add]
  exact gen m (Nat.le_refl m)

theorem foldl_single (m : Nat) (f : Fin m → Int) (k₀ : Fin m)
    (hz : ∀ k : Fin m, k ≠ k₀ → f k = 0) :
    Fin.foldl m (fun acc k => acc + f k) 0 = f k₀ := by
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) => acc + f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 =
      if h : k₀.val < lim then f k₀ else 0 := by
    intro lim; induction lim with
    | zero => intro _; rw [dite_eq_right (Nat.not_lt_zero k₀.val)]; rfl
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl)]
      by_cases hlast : d = k₀.val
      · have hk : (⟨d, hl⟩ : Fin m) = k₀ := Fin.ext hlast
        have hlt1 : ¬ (k₀.val < d) := by rw [← hlast]; exact Nat.lt_irrefl d
        have hlt2 : k₀.val < d + 1 := by rw [← hlast]; exact Nat.lt_succ_self d
        rw [dite_eq_right hlt1, dite_eq_left hlt2, Int.zero_add, hk]
      · have hne : (⟨d, hl⟩ : Fin m) ≠ k₀ := fun h => hlast (congrArg Fin.val h)
        rw [hz ⟨d, hl⟩ hne, Int.add_zero]
        by_cases hp : k₀.val < d
        · rw [dite_eq_left hp, dite_eq_left (Nat.lt_succ_of_lt hp)]
        · rw [dite_eq_right hp, dite_eq_right (by omega : ¬ (k₀.val < d + 1))]
  have hres := gen m (Nat.le_refl m)
  rw [dite_eq_left k₀.isLt] at hres
  exact hres

theorem foldl_add (m : Nat) (f g : Fin m → Int) :
    Fin.foldl m (fun acc k => acc + (f k + g k)) 0 =
      Fin.foldl m (fun acc k => acc + f k) 0 + Fin.foldl m (fun acc k => acc + g k) 0 := by
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + (f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ + g ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩)) 0 =
      Fin.foldl lim (fun acc (k : Fin lim) => acc + f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 +
      Fin.foldl lim (fun acc (k : Fin lim) => acc + g ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 := by
    intro lim; induction lim with
    | zero => intro _; rfl
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl)]; omega
  exact gen m (Nat.le_refl m)

theorem foldl_sub (m : Nat) (f g : Fin m → Int) :
    Fin.foldl m (fun acc k => acc + (f k - g k)) 0 =
      Fin.foldl m (fun acc k => acc + f k) 0 - Fin.foldl m (fun acc k => acc + g k) 0 := by
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + (f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ - g ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩)) 0 =
      Fin.foldl lim (fun acc (k : Fin lim) => acc + f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 -
      Fin.foldl lim (fun acc (k : Fin lim) => acc + g ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 := by
    intro lim; induction lim with
    | zero => intro _; rfl
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl)]; omega
  exact gen m (Nat.le_refl m)


theorem matMul_add_left {m : Nat} (A B C : Mat m) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j
  dsimp only [matMul, matAdd]
  have hfn : (fun acc k => acc + (A i k + B i k) * C k j) =
      (fun acc k => acc + (A i k * C k j + B i k * C k j)) := by
    funext acc k; rw [Int.add_mul]
  rw [hfn, foldl_add]

theorem matMul_sub_left {m : Nat} (A B C : Mat m) :
    matMul (matSub A B) C = matSub (matMul A C) (matMul B C) := by
  funext i j
  dsimp only [matMul, matSub]
  have hfn : (fun acc k => acc + (A i k - B i k) * C k j) =
      (fun acc k => acc + (A i k * C k j - B i k * C k j)) := by
    funext acc k; rw [Int.sub_mul]
  rw [hfn, foldl_sub]

theorem matMul_add_right {m : Nat} (A B C : Mat m) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  dsimp only [matMul, matAdd]
  have hfn : (fun acc k => acc + A i k * (B k j + C k j)) =
      (fun acc k => acc + (A i k * B k j + A i k * C k j)) := by
    funext acc k; rw [Int.mul_add]
  rw [hfn, foldl_add]

theorem matMul_sub_right {m : Nat} (A B C : Mat m) :
    matMul A (matSub B C) = matSub (matMul A B) (matMul A C) := by
  funext i j
  dsimp only [matMul, matSub]
  have hfn : (fun acc k => acc + A i k * (B k j - C k j)) =
      (fun acc k => acc + (A i k * B k j - A i k * C k j)) := by
    funext acc k; rw [Int.mul_sub]
  rw [hfn, foldl_sub]

/-! ### Умножение с матричной единицей `E_{u,v}` -/

theorem matMul_elemE_left {m : Nat} (u v : Fin m) (B : Mat m) (i j : Fin m) :
    matMul (elemE u v) B i j = if i = u then B v j else 0 := by
  dsimp only [matMul, elemE]
  by_cases hiu : i = u
  · rw [ite_eq_left hiu]
    rw [foldl_single m (fun k => (if i = u ∧ k = v then (1 : Int) else 0) * B k j) v]
    · rw [ite_eq_left ⟨hiu, rfl⟩, Int.one_mul]
    · intro k hkv
      rw [ite_eq_right (fun h => hkv h.2), Int.zero_mul]
  · rw [ite_eq_right hiu]
    apply foldl_zero; intro k
    rw [ite_eq_right (fun h => hiu h.1), Int.zero_mul]

theorem matMul_elemE_right {m : Nat} (A : Mat m) (u v : Fin m) (i j : Fin m) :
    matMul A (elemE u v) i j = if j = v then A i u else 0 := by
  dsimp only [matMul, elemE]
  by_cases hjv : j = v
  · rw [ite_eq_left hjv]
    rw [foldl_single m (fun k => A i k * (if k = u ∧ j = v then (1 : Int) else 0)) u]
    · rw [ite_eq_left ⟨rfl, hjv⟩, Int.mul_one]
    · intro k hku
      rw [ite_eq_right (fun h => hku h.1), Int.mul_zero]
  · rw [ite_eq_right hjv]
    apply foldl_zero; intro k
    rw [ite_eq_right (fun h => hjv h.2), Int.mul_zero]

/-! ### Часть 2 (Блок 2а): Скалярная линейность коммутатора и картановская диагональ -/

theorem matMul_smul_left {m : Nat} (c : Int) (A B : Mat m) :
    matMul (matSmul c A) B = matSmul c (matMul A B) := by
  funext i j
  dsimp only [matMul, matSmul]
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + (c * A i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) *
          B ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j) 0 =
      c * Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + A i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ *
          B ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j) 0 := by
    intro lim; induction lim with
    | zero => intro _; rw [Int.mul_zero]; rfl
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl), Int.mul_add, Int.mul_assoc]
  exact gen m (Nat.le_refl m)

theorem matComm_smul_left {m : Nat} (c : Int) (A B : Mat m) :
    matComm (matSmul c A) B = matSmul c (matComm A B) := by
  have hR : matMul B (matSmul c A) = matSmul c (matMul B A) := by
    funext i j
    dsimp only [matMul, matSmul]
    have gen : ∀ (lim : Nat) (hl : lim ≤ m),
        Fin.foldl lim (fun acc (k : Fin lim) =>
          acc + B i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ *
            (c * A ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j)) 0 =
        c * Fin.foldl lim (fun acc (k : Fin lim) =>
          acc + B i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ *
            A ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j) 0 := by
      intro lim; induction lim with
      | zero => intro _; rw [Int.mul_zero]; rfl
      | succ d ih =>
        intro hl; rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
        dsimp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (Nat.le_of_succ_le hl), Int.mul_add]
        have hswap : B i ⟨d, hl⟩ * (c * A ⟨d, hl⟩ j) = c * (B i ⟨d, hl⟩ * A ⟨d, hl⟩ j) := by
          ac_rfl
        rw [hswap]
    exact gen m (Nat.le_refl m)
  funext i j
  dsimp only [matComm]
  rw [matMul_smul_left, hR]
  dsimp only [matSub, matSmul]
  rw [Int.mul_sub]

private theorem ite_and_eq_zero {p q : Prop} [Decidable p] [Decidable q] (h : ¬ p ∨ ¬ q) :
    (if p ∧ q then (1 : Int) else 0) = 0 := by
  apply ite_eq_right
  intro hpq
  rcases h with hnp | hnq
  · exact hnp hpq.1
  · exact hnq hpq.2

private theorem ite_and_eq_one {p q : Prop} [Decidable p] [Decidable q] (hp : p) (hq : q) :
    (if p ∧ q then (1 : Int) else 0) = 1 :=
  ite_eq_left ⟨hp, hq⟩

/-- **Лемма 1 (Картановская диагональ):** `[S_{u,v}, A_{u,v}] = 2 H_{u,v}` при `u ≠ v`. -/
theorem comm_elemSym_elemSkew_eq_cartan {m : Nat} (u v : Fin m) (huv : u ≠ v) :
    matComm (elemSym u v) (elemSkew u v) = matSmul 2 (elemCartan u v) := by
  dsimp only [matComm, elemSym, elemSkew]
  rw [matMul_add_left, matMul_sub_right, matMul_sub_right,
      matMul_sub_left, matMul_add_right, matMul_add_right]
  funext i j
  dsimp only [matAdd, matSub, matSmul, elemCartan]
  rw [matMul_elemE_left, matMul_elemE_left, matMul_elemE_left, matMul_elemE_left,
      matMul_elemE_right, matMul_elemE_right, matMul_elemE_right, matMul_elemE_right]
  dsimp only [elemE]
  have hvu : v ≠ u := Ne.symm huv
  by_cases hiu : i = u
  · subst hiu
    rw [ite_eq_left rfl, ite_eq_right hvu, ite_and_eq_one rfl rfl, ite_and_eq_zero (Or.inl huv)]
    by_cases hju : j = u
    · subst hju
      rw [ite_eq_left rfl, ite_eq_right hvu, ite_and_eq_zero (Or.inr hvu),
          ite_and_eq_zero (Or.inl huv), ite_and_eq_zero (Or.inl huv), ite_and_eq_zero (Or.inr hvu)]
      decide
    · by_cases hjv : j = v
      · subst hjv
        rw [ite_eq_right hju, ite_eq_left rfl, ite_and_eq_zero (Or.inr huv),
            ite_and_eq_zero (Or.inl huv), ite_and_eq_zero (Or.inl huv), ite_and_eq_one rfl rfl]
        decide
      · rw [ite_eq_right hju, ite_eq_right hjv, ite_and_eq_zero (Or.inr hjv),
            ite_and_eq_zero (Or.inr hju), ite_and_eq_zero (Or.inl huv), ite_and_eq_zero (Or.inl huv)]
        decide
  · by_cases hiv : i = v
    · subst hiv
      rw [ite_eq_right hiu, ite_eq_left rfl, ite_and_eq_zero (Or.inl hvu), ite_and_eq_one rfl rfl]
      by_cases hju : j = u
      · subst hju
        rw [ite_eq_left rfl, ite_eq_right hvu, ite_and_eq_one rfl rfl,
            ite_and_eq_zero (Or.inl hvu), ite_and_eq_zero (Or.inl hvu), ite_and_eq_zero (Or.inr hvu)]
        decide
      · by_cases hjv : j = v
        · subst hjv
          rw [ite_eq_right hju, ite_eq_left rfl, ite_and_eq_zero (Or.inl hvu),
              ite_and_eq_zero (Or.inr hvu), ite_and_eq_zero (Or.inr hvu),
              ite_and_eq_one rfl rfl, ite_and_eq_one rfl rfl]
          decide
        · rw [ite_eq_right hju, ite_eq_right hjv, ite_and_eq_zero (Or.inr hjv),
              ite_and_eq_zero (Or.inr hju), ite_and_eq_zero (Or.inl hvu), ite_and_eq_zero (Or.inl hvu)]
          decide
    · rw [ite_eq_right hiu, ite_eq_right hiv, ite_and_eq_zero (Or.inl hiu), ite_and_eq_zero (Or.inl hiv)]
      by_cases hju : j = u
      · subst hju
        rw [ite_eq_left rfl, ite_eq_right hvu, ite_and_eq_zero (Or.inl hiv), ite_and_eq_zero (Or.inl hiu)]
        decide
      · by_cases hjv : j = v
        · subst hjv
          rw [ite_eq_right hju, ite_eq_left rfl, ite_and_eq_zero (Or.inl hiu), ite_and_eq_zero (Or.inl hiv)]
          decide
        · rw [ite_eq_right hju, ite_eq_right hjv]
          decide

end CliffordOdd.SlGeneration


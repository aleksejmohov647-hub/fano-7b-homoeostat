/-!
  Kritov_03d3b3_Jacobi.lean (v4) — Associativity of matMul & Jacobi Identity for gl(N)/so(N)
  Pure Lean 4 (Init only, zero Mathlib, zero sorry, zero custom axioms)
-/

namespace Kritov03d3b3

def matMul {N : Nat} (A B : Fin N → Fin N → Int) (u v : Fin N) : Int :=
  (List.finRange N).foldl (fun acc m => acc + A u m * B m v) 0

def lieBracket {N : Nat} (A B : Fin N → Fin N → Int) (u v : Fin N) : Int :=
  matMul A B u v - matMul B A u v

theorem foldl_congr {α β : Type} (f g : β → α → β) (l : List α) (init : β)
    (h : ∀ acc x, f acc x = g acc x) :
    l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, h]
    exact ih _

theorem foldl_zero_body {α : Type} (l : List α) (init : Int) :
    l.foldl (fun acc _ => acc + (0 : Int)) init = init := by
  induction l generalizing init with
  | nil => rfl
  | cons _ xs ih =>
    rw [List.foldl_cons, Int.add_zero]
    exact ih init

theorem foldl_add_split {α : Type} (f g : α → Int) (l : List α) :
    l.foldl (fun acc m => acc + (f m + g m)) 0 =
    l.foldl (fun acc m => acc + f m) 0 + l.foldl (fun acc m => acc + g m) 0 := by
  suffices ∀ (c1 c2 : Int),
      l.foldl (fun acc m => acc + (f m + g m)) (c1 + c2) =
      l.foldl (fun acc m => acc + f m) c1 + l.foldl (fun acc m => acc + g m) c2 by
    simpa using this 0 0
  induction l with
  | nil => intro c1 c2; simp
  | cons x xs ih =>
    intro c1 c2
    simp only [List.foldl_cons]
    have hassoc : c1 + c2 + (f x + g x) = (c1 + f x) + (c2 + g x) := by omega
    rw [hassoc, ih]

theorem foldl_sub_split {α : Type} (f g : α → Int) (l : List α) :
    l.foldl (fun acc m => acc + (f m - g m)) 0 =
    l.foldl (fun acc m => acc + f m) 0 - l.foldl (fun acc m => acc + g m) 0 := by
  suffices ∀ (c1 c2 : Int),
      l.foldl (fun acc m => acc + (f m - g m)) (c1 - c2) =
      l.foldl (fun acc m => acc + f m) c1 - l.foldl (fun acc m => acc + g m) c2 by
    simpa using this 0 0
  induction l with
  | nil => intro c1 c2; simp
  | cons x xs ih =>
    intro c1 c2
    simp only [List.foldl_cons]
    have hassoc : c1 - c2 + (f x - g x) = (c1 + f x) - (c2 + g x) := by omega
    rw [hassoc, ih]

theorem foldl_const_mul {α : Type} (c : Int) (f : α → Int) (l : List α) :
    l.foldl (fun acc m => acc + c * f m) 0 = c * l.foldl (fun acc m => acc + f m) 0 := by
  suffices ∀ (init : Int),
      l.foldl (fun acc m => acc + c * f m) (c * init) =
      c * l.foldl (fun acc m => acc + f m) init by
    simpa using this 0
  induction l with
  | nil => intro init; simp
  | cons x xs ih =>
    intro init
    simp only [List.foldl_cons]
    rw [← Int.mul_add, ih]

theorem foldl_mul_const {α : Type} (c : Int) (f : α → Int) (l : List α) :
    l.foldl (fun acc m => acc + f m * c) 0 = l.foldl (fun acc m => acc + f m) 0 * c := by
  have hcomm : ∀ m, f m * c = c * f m := fun m => Int.mul_comm (f m) c
  simp only [hcomm]
  rw [foldl_const_mul, Int.mul_comm]

theorem foldl_add_const_init {α : Type} (f : α → Int) (l : List α) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (init + f x), ih (f x)]
    omega

theorem foldl_swap {α β : Type} (f : α → β → Int) (l1 : List α) (l2 : List β) :
    l1.foldl (fun acc1 x => acc1 + l2.foldl (fun acc2 y => acc2 + f x y) 0) 0 =
    l2.foldl (fun acc2 y => acc2 + l1.foldl (fun acc1 x => acc1 + f x y) 0) 0 := by
  induction l1 with
  | nil =>
    simp only [List.foldl_nil]
    exact (foldl_zero_body l2 0).symm
  | cons x xs ih1 =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_const_init (fun z => l2.foldl (fun acc2 y => acc2 + f z y) 0) xs]
    rw [ih1, ← foldl_add_split]
    apply foldl_congr
    intro acc2 y
    have hinit : xs.foldl (fun acc1 z => acc1 + f z y) (f x y) =
        f x y + xs.foldl (fun acc1 z => acc1 + f z y) 0 :=
      foldl_add_const_init (fun z => f z y) xs (f x y)
    rw [hinit]
    omega

/-- Associativity of Matrix Multiplication `matMul (matMul A B) C = matMul A (matMul B C)`. -/
theorem matMul_assoc {N : Nat} (A B C : Fin N → Fin N → Int) (u v : Fin N) :
    matMul (matMul A B) C u v = matMul A (matMul B C) u v := by
  unfold matMul
  have h1 : ∀ k : Fin N,
      (List.finRange N).foldl (fun acc m => acc + A u m * B m k) 0 * C k v =
      (List.finRange N).foldl (fun acc m => acc + (A u m * B m k) * C k v) 0 := by
    intro k
    exact (foldl_mul_const (C k v) (fun m => A u m * B m k) (List.finRange N)).symm
  have h2 : ∀ m : Fin N,
      A u m * (List.finRange N).foldl (fun acc k => acc + B m k * C k v) 0 =
      (List.finRange N).foldl (fun acc k => acc + A u m * (B m k * C k v)) 0 := by
    intro m
    exact (foldl_const_mul (A u m) (fun k => B m k * C k v) (List.finRange N)).symm
  simp only [h1, h2, Int.mul_assoc]
  exact foldl_swap (fun k m => A u m * (B m k * C k v)) (List.finRange N) (List.finRange N)

theorem matMul_sub_left {N : Nat} (A B C : Fin N → Fin N → Int) (u v : Fin N) :
    matMul (fun x y => A x y - B x y) C u v = matMul A C u v - matMul B C u v := by
  unfold matMul
  simp only [Int.sub_mul]
  exact foldl_sub_split (fun m => A u m * C m v) (fun m => B u m * C m v) _

theorem matMul_sub_right {N : Nat} (A B C : Fin N → Fin N → Int) (u v : Fin N) :
    matMul A (fun x y => B x y - C x y) u v = matMul A B u v - matMul A C u v := by
  unfold matMul
  simp only [Int.mul_sub]
  exact foldl_sub_split (fun m => A u m * B m v) (fun m => A u m * C m v) _

/-- Jacobi Identity for Matrix Commutator `lieBracket`:
    `[A, [B, C]] + [B, [C, A]] + [C, [A, B]] = 0`. -/
theorem lieBracket_jacobi {N : Nat} (A B C : Fin N → Fin N → Int) (u v : Fin N) :
    lieBracket A (lieBracket B C) u v
    + lieBracket B (lieBracket C A) u v
    + lieBracket C (lieBracket A B) u v = 0 := by
  unfold lieBracket
  rw [matMul_sub_right, matMul_sub_left,
      matMul_sub_right, matMul_sub_left,
      matMul_sub_right, matMul_sub_left]
  rw [matMul_assoc A B C u v, matMul_assoc A C B u v,
      matMul_assoc B C A u v, matMul_assoc B A C u v,
      matMul_assoc C A B u v, matMul_assoc C B A u v]
  omega

end Kritov03d3b3

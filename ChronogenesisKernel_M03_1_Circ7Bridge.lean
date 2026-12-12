namespace ChronogenesisKernel.M03.Circ7Bridge

/-- Свободная магма различий из чистого нуля. -/
inductive ZeroForm
  | zero
  | dist (f g : ZeroForm)
  deriving DecidableEq, Repr

def genZero : Nat → ZeroForm
  | 0 => .zero
  | 1 => .dist .zero .zero
  | k + 2 => .dist (.dist .zero .zero) (genZero (k + 1))

def opN (n x y : Nat) : Nat :=
  let x' := x % n
  let y' := y % n
  let v := if x' == 0 then (if y' == 0 then 1 else y') else x' + y'
  v % n

def ZeroForm.normN (n : Nat) : ZeroForm → Nat
  | .zero => 0
  | .dist f g => opN n (f.normN n) (g.normN n)

def ZeroForm.evalN (n : Nat) [NeZero n] (f : ZeroForm) : Fin n :=
  ⟨f.normN n, by
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    cases f with
    | zero => exact hn
    | dist a b => exact Nat.mod_lt _ hn⟩

def evalSetoid (n : Nat) [NeZero n] : Setoid ZeroForm :=
  ⟨fun f g => f.evalN n = g.evalN n, ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩⟩

abbrev QuotientZeroN (n : Nat) [NeZero n] := Quotient (evalSetoid n)

def QuotientZeroN.toFin (n : Nat) [NeZero n] : QuotientZeroN n → Fin n :=
  Quotient.lift (ZeroForm.evalN n) (fun _ _ h => h)

def zElem (n : Nat) [NeZero n] (k : Nat) : QuotientZeroN n :=
  Quotient.mk (evalSetoid n) (genZero k)

/-- 7-компонентный циркулянт на горизонте Фано (`c₀ .. c₆`). -/
structure Circ7 where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat
  c6 : Nat
  deriving DecidableEq, Repr

/-- Канонический базисный вектор циркулянта по индексу `i : Fin 7`. -/
def Circ7.basis (i : Fin 7) : Circ7 :=
  { c0 := if i.val == 0 then 1 else 0
    c1 := if i.val == 1 then 1 else 0
    c2 := if i.val == 2 then 1 else 0
    c3 := if i.val == 3 then 1 else 0
    c4 := if i.val == 4 then 1 else 0
    c5 := if i.val == 5 then 1 else 0
    c6 := if i.val == 6 then 1 else 0 }

/-- Функториальный мост: отображение классов фактор-магмы `QuotientZeroN 7`
    в базисные состояния 7-компонентного циркулянта `Circ7`. -/
def quotient7ToCirc7 (x : QuotientZeroN 7) : Circ7 :=
  Circ7.basis (QuotientZeroN.toFin 7 x)

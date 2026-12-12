set_option maxRecDepth 2000000
set_option maxHeartbeats 4000000

namespace ChronogenesisKernel.M01

inductive FormN : Type
  | zero : FormN
  | step : FormN → FormN
  | add  : FormN → FormN → FormN
  deriving DecidableEq, Repr

def iterStep : Nat → FormN → FormN
  | 0, f => f
  | k + 1, f => .step (iterStep k f)

inductive FormEqN (n : Nat) : FormN → FormN → Prop
  | refl (f : FormN) : FormEqN n f f
  | symm {f g : FormN} : FormEqN n f g → FormEqN n g f
  | trans {f g h : FormN} : FormEqN n f g → FormEqN n g h → FormEqN n f h
  | cycle (f : FormN) : FormEqN n (iterStep n f) f
  | add_zero (f : FormN) : FormEqN n (.add f .zero) f
  | add_step (f g : FormN) : FormEqN n (.add f (.step g)) (.step (.add f g))
  | add_comm (f g : FormN) : FormEqN n (.add f g) (.add g f)
  | add_assoc (f g h : FormN) : FormEqN n (.add (.add f g) h) (.add f (.add g h))
  | step_cong {f g : FormN} : FormEqN n f g → FormEqN n (.step f) (.step g)
  | add_cong {f₁ f₂ g₁ g₂ : FormN} :
      FormEqN n f₁ f₂ → FormEqN n g₁ g₂ → FormEqN n (.add f₁ g₁) (.add f₂ g₂)

instance formNSetoid (n : Nat) : Setoid FormN where
  r := FormEqN n
  iseqv := ⟨FormEqN.refl, FormEqN.symm, FormEqN.trans⟩

abbrev QuotientN (n : Nat) := Quotient (formNSetoid n)

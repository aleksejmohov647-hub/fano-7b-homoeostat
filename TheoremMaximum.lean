import CohomologicalRankJump
import RankJump
import Z4Transition

namespace CliffordOdd.TheoremMaximum

open CliffordOdd.CohomologicalRankJump

def w4 (k : Nat) (hk : k < workDim 4 := by decide) : WorkIdx 4 := ⟨k, hk⟩

def L4_sl (a : Fin 4) : Mat (workDim 4) := compressedL (slTwistCochain 4) a
def R4_sl (b : Fin 4) : Mat (workDim 4) := compressedR (slTwistCochain 4) b

theorem L4_sl_span (a : Fin 4) :
    DyadicLieSpan (CompressedGen (slTwistCochain 4)) (L4_sl a) :=
  DyadicLieSpan.of_gen (CompressedGen.left a)

theorem R4_sl_span (b : Fin 4) :
    DyadicLieSpan (CompressedGen (slTwistCochain 4)) (R4_sl b) :=
  DyadicLieSpan.of_gen (CompressedGen.right b)

theorem gauge_protected_so_escape (n : Nat) (hn : 4 ≤ n)
    (s : RankJump.SignGauge n) (hs : RankJump.IsValidGauge s) :
    ¬ RankJump.IsSkewMat (RankJump.matComm
      (RankJump.compressedL (RankJump.applyGauge s (RankJump.cubicCochain n)) (RankJump.axis0 hn))
      (RankJump.compressedR (RankJump.applyGauge s (RankJump.cubicCochain n)) (RankJump.axis2 hn))) :=
  RankJump.cubic_twist_escapes_so_for_all_n_ge_4 n hn s hs

theorem unitary_trace_witness_exists (n : Nat) (hn : 4 ≤ n) :
    ∃ U : Z4Transition.CWorkMat n,
      Z4Transition.IsSkewHermitian U ∧ 0 < (Z4Transition.cworkTrace U).im := by
  let e0 : Fin n := ⟨0, by omega⟩
  let e1 : Fin n := ⟨1, by omega⟩
  let e2 : Fin n := ⟨2, by omega⟩
  let C2 := Z4Transition.matComm
    (Z4Transition.matComm
      (Z4Transition.compressedL (Z4Transition.cubicCochain e0 e1 e2) e0)
      (Z4Transition.compressedR (Z4Transition.cubicCochain e0 e1 e2) e2))
    (Z4Transition.compressedL (Z4Transition.cubicCochain e0 e1 e2) e1)
  let S2 : Z4Transition.WorkMat n := fun i j => Z4Transition.symDefect C2 i j
  have htr_pos : 0 < Z4Transition.workTrace (Z4Transition.matMul S2 S2) :=
    Z4Transition.workTrace_sym_sq_pos (S := S2)
      (fun a b => Int.add_comm (C2 b a) (C2 a b))
      (u := ⟨2, by have : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn; dsimp [Z4Transition.workDim]; omega⟩)
      (v := ⟨3, by have : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn; dsimp [Z4Transition.workDim]; omega⟩)
      (by rw [(Z4Transition.cubicCochain_symDefect_and_escapes_so n hn).1]; decide)
  obtain ⟨hU_skew, hU_tr⟩ := Z4Transition.smulI_sq_in_u_and_nonzero_im_trace
    (fun a b => Int.add_comm (C2 b a) (C2 a b)) htr_pos
  exact ⟨_, hU_skew, hU_tr⟩

theorem L4_sl_eq_core15 (a : Fin 4) (i j : WorkIdx 4) :
    L4_sl a i j = coreL15 14 (by decide) a ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩ := by
  have h14 : ∀ (x : Fin 4) (p q : Fin 14),
      L4_sl x ⟨p.val, p.isLt⟩ ⟨q.val, q.isLt⟩ = coreL15 14 (by decide) x p q := by decide
  exact h14 a ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩

end CliffordOdd.TheoremMaximum


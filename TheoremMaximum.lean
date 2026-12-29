import CohomologicalRankJump
import RankJump
import Z4Transition

namespace CliffordOdd.TheoremMaximum

open CliffordOdd.CohomologicalRankJump

def w4 (k : Nat) (hk : k < workDim 4 := by decide) : WorkIdx 4 := ⟨k, hk⟩

def L4_sl (a : Fin 4) : Mat (workDim 4) := compressedL (slTwistCochain 4) a
def R4_sl (b : Fin 4) : Mat (workDim 4) := compressedR (slTwistCochain 4) b

@[reducible] def coreL15 (d : Nat) (_hd : d ≤ 15) (a : Fin 4) : Mat d :=
  fun i j =>
    if ((1 <<< a.val) ^^^ (j.val + 1)) = i.val + 1 then
      slTwistCochain 4
        ⟨1 <<< a.val, by
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          exact Nat.pow_lt_pow_right (by decide : 1 < 2) a.isLt⟩
        ⟨j.val + 1, by have := j.isLt; omega⟩
    else 0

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
  let C2 : Z4Transition.WorkMat n := Z4Transition.matComm
    (Z4Transition.matComm
      (Z4Transition.compressedL (Z4Transition.cubicCochain e0 e1 e2) e0)
      (Z4Transition.compressedR (Z4Transition.cubicCochain e0 e1 e2) e2))
    (Z4Transition.compressedL (Z4Transition.cubicCochain e0 e1 e2) e1)
  let S2 : Z4Transition.WorkMat n := Z4Transition.symDefect C2
  have hu : 2 < Z4Transition.workDim n := by
    have : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
    unfold Z4Transition.workDim
    omega
  have hv : 3 < Z4Transition.workDim n := by
    have : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
    unfold Z4Transition.workDim
    omega
  have htr_pos : 0 < Z4Transition.workTrace (Z4Transition.matMul S2 S2) :=
    Z4Transition.workTrace_sym_sq_pos (S := S2)
      (fun a b => Int.add_comm (C2 b a) (C2 a b))
      (u := ⟨2, hu⟩)
      (v := ⟨3, hv⟩)
      (by
        dsimp only [S2]
        rw [(Z4Transition.cubicCochain_symDefect_and_escapes_so n hn).1]
        decide)
  obtain ⟨hU_skew, hU_tr⟩ := Z4Transition.smulI_sq_in_u_and_nonzero_im_trace
    (fun a b => Int.add_comm (C2 b a) (C2 a b)) htr_pos
  exact ⟨_, hU_skew, hU_tr⟩

theorem L4_sl_eq_core15 (a : Fin 4) (i j : WorkIdx 4) :
    L4_sl a i j = coreL15 14 (by decide) a ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩ := rfl

-- === [THEOREM-MAXIMUM BLOCK 2 START] ===

theorem base4_skew_5_6 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 5) (w4 6) := by
  dsimp only [DyadicSkewReach]
  have hsub := DyadicLieSpan.add (L4_sl_span 0) (DyadicLieSpan.smul (-1) (R4_sl_span 0))
  have hm : matAdd (L4_sl 0) (matSmul (-1) (R4_sl 0)) = matSmul 2 (elemSkew (w4 5) (w4 6)) := by
    funext i j; revert i j; decide
  rw [hm] at hsub
  exact DyadicLieSpan.div2 hsub

theorem base4_sym_6_13 :
    DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 6) (w4 13)) := by
  have hc := DyadicLieSpan.comm (L4_sl_span 3) base4_skew_5_6
  have h14 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨3, by decide⟩) (elemSkew ⟨5, by decide⟩ ⟨6, by decide⟩) i j =
      elemSym ⟨6, by decide⟩ ⟨13, by decide⟩ i j := by decide
  have hm : matComm (L4_sl 3) (elemSkew (w4 5) (w4 6)) = elemSym (w4 6) (w4 13) := by
    funext i j
    have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx] at hij ⊢
    exact hij
  rwa [hm] at hc

theorem sym_of_sym_skew {n : Nat} {G : Mat (workDim n) → Prop} {u v w : WorkIdx n}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hS : DyadicLieSpan G (elemSym u v)) (hA : DyadicLieSpan G (elemSkew v w)) :
    DyadicLieSpan G (elemSym u w) := by
  have hc := DyadicLieSpan.comm hS hA
  rwa [comm_elemSym_elemSkew u v w huv huw hvw] at hc

-- === [THEOREM-MAXIMUM BLOCK 2 END] ===

-- === [THEOREM-MAXIMUM BLOCK 3 START] ===

theorem projective_pg_subcube_invariant (n m : Nat) (hmn : m + 1 ≤ n)
    (a : Fin m) (i : WorkIdx n) (hi : i.val < 2 ^ m - 1) :
    2 ^ m - 1 < workDim n ∧
    ((1 <<< a.val) ^^^ (i.val + 1)) < 2 ^ m ∧
    (((1 <<< a.val) ^^^ (i.val + 1)) = 0 ↔ i.val + 1 = 2 ^ a.val) ∧
    (i.val + 1 ≠ 2 ^ a.val → ((1 <<< a.val) ^^^ (i.val + 1)) - 1 < 2 ^ m - 1) := by
  have hlt_m : a.val < m := a.isLt
  have hpow_m : 2 ^ m ≤ 2 ^ (n - 1) :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
  have hpow_n : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n := by
    have h1 : n = (n - 1) + 1 := by omega
    have h2 : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
      calc 2 ^ n = 2 ^ ((n - 1) + 1) := congrArg (2 ^ ·) h1
        _ = 2 ^ (n - 1) + 2 ^ (n - 1) := by rw [Nat.pow_succ, Nat.mul_two]
    exact h2.symm
  have htwo : 2 ≤ 2 ^ (n - 1) :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ n - 1)
  have hdim : 2 ^ m - 1 < workDim n := by
    dsimp only [workDim]; omega
  have hxor_lt : ((1 <<< a.val) ^^^ (i.val + 1)) < 2 ^ m := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.xor_lt_two_pow (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt_m) (by omega)
  have hzero_iff : ((1 <<< a.val) ^^^ (i.val + 1)) = 0 ↔ i.val + 1 = 2 ^ a.val := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    refine ⟨fun hz => ?_, fun heq => ?_⟩
    · have h1 := congrArg (2 ^ a.val ^^^ ·) hz
      rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] at h1
      exact h1
    · rw [heq, Nat.xor_self]
  refine ⟨hdim, hxor_lt, hzero_iff, fun hne => ?_⟩
  have hnz : ((1 <<< a.val) ^^^ (i.val + 1)) ≠ 0 := fun hz => hne (hzero_iff.mp hz)
  omega

theorem base4_sym_5_13 :
    DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 5) (w4 13)) := by
  have hc := DyadicLieSpan.comm (L4_sl_span 0) base4_sym_6_13
  have h14 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨0, by decide⟩) (elemSym ⟨6, by decide⟩ ⟨13, by decide⟩) i j =
      elemSym ⟨5, by decide⟩ ⟨13, by decide⟩ i j := by decide
  have hm : matComm (L4_sl 0) (elemSym (w4 6) (w4 13)) = elemSym (w4 5) (w4 13) := by
    funext i j
    have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢
    exact hij
  rwa [hm] at hc

-- === [THEOREM-MAXIMUM BLOCK 7B-1 START: Ребро 3~13 (18 строк)] ===
theorem base4_skew_3_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 3) (w4 13) := by
  have hb := DyadicLieSpan.comm (L4_sl_span 1) base4_skew_5_6
  have h14b : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨1, by decide⟩) (elemSkew ⟨5, by decide⟩ ⟨6, by decide⟩) i j =
      matSub (elemSym ⟨3, by decide⟩ ⟨6, by decide⟩) (elemSym ⟨4, by decide⟩ ⟨5, by decide⟩) i j := by decide
  have hmb : matComm (L4_sl 1) (elemSkew (w4 5) (w4 6)) =
      matSub (elemSym (w4 3) (w4 6)) (elemSym (w4 4) (w4 5)) := by
    funext i j; have hij := h14b ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
  rw [hmb] at hb
  dsimp only [DyadicSkewReach]
  have hc := DyadicLieSpan.comm hb base4_sym_6_13
  have h14 : ∀ (i j : Fin 14),
      matComm (matSub (elemSym ⟨3, by decide⟩ ⟨6, by decide⟩) (elemSym ⟨4, by decide⟩ ⟨5, by decide⟩))
        (elemSym ⟨6, by decide⟩ ⟨13, by decide⟩) i j =
      elemSkew ⟨3, by decide⟩ ⟨13, by decide⟩ i j := by decide
  have hm : matComm (matSub (elemSym (w4 3) (w4 6)) (elemSym (w4 4) (w4 5)))
      (elemSym (w4 6) (w4 13)) = elemSkew (w4 3) (w4 13) := by
    funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE, w4] at hij ⊢; exact hij
  rwa [hm] at hc

-- === [THEOREM-MAXIMUM BLOCK 7B-3 START: Ребро 4~13] ===
theorem base4_skew_4_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 4) (w4 13) := by
  have hb := DyadicLieSpan.comm (L4_sl_span 1) base4_skew_5_6
  have h14b : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨1, by decide⟩) (elemSkew ⟨5, by decide⟩ ⟨6, by decide⟩) i j =
      matSub (elemSym ⟨3, by decide⟩ ⟨6, by decide⟩) (elemSym ⟨4, by decide⟩ ⟨5, by decide⟩) i j := by decide
  have hmb : matComm (L4_sl 1) (elemSkew (w4 5) (w4 6)) =
      matSub (elemSym (w4 3) (w4 6)) (elemSym (w4 4) (w4 5)) := by
    funext i j; have hij := h14b ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢
    exact hij
  rw [hmb] at hb
  dsimp only [DyadicSkewReach]
  have hc := DyadicLieSpan.comm base4_sym_5_13 hb
  have h14 : ∀ (i j : Fin 14),
      matComm (elemSym ⟨5, by decide⟩ ⟨13, by decide⟩)
        (matSub (elemSym ⟨3, by decide⟩ ⟨6, by decide⟩) (elemSym ⟨4, by decide⟩ ⟨5, by decide⟩)) i j =
      elemSkew ⟨4, by decide⟩ ⟨13, by decide⟩ i j := by decide
  have hm : matComm (elemSym (w4 5) (w4 13))
      (matSub (elemSym (w4 3) (w4 6)) (elemSym (w4 4) (w4 5))) = elemSkew (w4 4) (w4 13) := by
    funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE, w4] at hij ⊢
    exact hij
  rwa [hm] at hc
-- === [THEOREM-MAXIMUM BLOCK 7B-3 END] ===

-- === [THEOREM-MAXIMUM BLOCK 4A-1 START] ===

theorem elemSym_comm {n : Nat} (u v : WorkIdx n) :
    elemSym u v = elemSym v u := by
  funext i j
  dsimp only [elemSym, matAdd]
  exact Int.add_comm _ _

theorem skew_symm {n : Nat} {G : Mat (workDim n) → Prop} {u v : WorkIdx n}
    (h : DyadicSkewReach G u v) : DyadicSkewReach G v u := by
  dsimp only [DyadicSkewReach] at h ⊢
  have hs := DyadicLieSpan.smul (-1) h
  have hm : matSmul (-1) (elemSkew u v) = elemSkew v u := by
    funext i j
    dsimp only [matSmul, elemSkew, matSub, elemE]
    split <;> split <;> omega
  rwa [hm] at hs

-- === [THEOREM-MAXIMUM BLOCK 4A-1 END] ===

-- Блок 4A: Диагональ (5, 13) и кососимметрическое ребро 5~13 (база n = 4)

-- Блок 4A: Ребра 1~13 и 2~13 для базы n = 4 (по схеме 27-3E-1B-1C)
-- === [THEOREM-MAXIMUM BLOCK 4A START] ===

theorem base4_skew_1_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 1) (w4 13) := by
  have hc1 := DyadicLieSpan.comm (L4_sl_span 2) base4_skew_5_6
  have h14_1 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨2, by decide⟩) (elemSkew ⟨5, by decide⟩ ⟨6, by decide⟩) i j =
      matSub (elemSym ⟨1, by decide⟩ ⟨6, by decide⟩) (elemSym ⟨2, by decide⟩ ⟨5, by decide⟩) i j := by decide
  have hm1 : matComm (L4_sl 2) (elemSkew (w4 5) (w4 6)) =
      matSub (elemSym (w4 1) (w4 6)) (elemSym (w4 2) (w4 5)) := by
    funext i j; have hij := h14_1 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
  rw [hm1] at hc1
  dsimp only [DyadicSkewReach]
  have hc2 := DyadicLieSpan.comm hc1 base4_sym_6_13
  have h14_2 : ∀ (i j : Fin 14),
      matComm (matSub (elemSym ⟨1, by decide⟩ ⟨6, by decide⟩) (elemSym ⟨2, by decide⟩ ⟨5, by decide⟩))
        (elemSym ⟨6, by decide⟩ ⟨13, by decide⟩) i j =
      elemSkew ⟨1, by decide⟩ ⟨13, by decide⟩ i j := by decide
  have hm2 : matComm (matSub (elemSym (w4 1) (w4 6)) (elemSym (w4 2) (w4 5)))
      (elemSym (w4 6) (w4 13)) = elemSkew (w4 1) (w4 13) := by
    funext i j; have hij := h14_2 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE, w4] at hij ⊢; exact hij
  rwa [hm2] at hc2

theorem base4_skew_2_13 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 2) (w4 13) := by
  dsimp only [DyadicSkewReach]
  have hc := DyadicLieSpan.comm (L4_sl_span 0) base4_skew_1_13
  have h14 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨0, by decide⟩) (elemSkew ⟨1, by decide⟩ ⟨13, by decide⟩) i j =
      elemSkew ⟨2, by decide⟩ ⟨13, by decide⟩ i j := by decide
  have hm : matComm (L4_sl 0) (elemSkew (w4 1) (w4 13)) = elemSkew (w4 2) (w4 13) := by
    funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSkew, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
  rwa [hm] at hc

-- === [THEOREM-MAXIMUM BLOCK 4A END] ===

-- Блок 4B: Полюсные цепочки для рёбер 11~12 и 9~10 (по верифицированной схеме 27-3E-1B-1D)

-- === [THEOREM-MAXIMUM BLOCK 4B START] ===

theorem base4_skew_11_12 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 11) (w4 12) := by
  have h1 := DyadicLieSpan.comm (L4_sl_span 1) base4_skew_1_13
  have h14_1 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨1, by decide⟩) (elemSkew ⟨1, by decide⟩ ⟨13, by decide⟩) i j =
      matSmul (-1) (elemSym ⟨1, by decide⟩ ⟨11, by decide⟩) i j := by decide
  have hm1 : matComm (L4_sl 1) (elemSkew (w4 1) (w4 13)) = matSmul (-1) (elemSym (w4 1) (w4 11)) := by
    funext i j; have hij := h14_1 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, matSmul, elemSym, elemSkew, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
  rw [hm1] at h1
  have h1_11 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 1) (w4 11)) := by
    have hneg := DyadicLieSpan.smul (-1) h1
    have hinv : matSmul (-1) (matSmul (-1) (elemSym (w4 1) (w4 11))) = elemSym (w4 1) (w4 11) := by
      funext i j; dsimp only [matSmul]; omega
    rwa [hinv] at hneg
  have h11_13 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 11) (w4 13)) := by
    have hc := DyadicLieSpan.comm h1_11 base4_skew_1_13
    rw [elemSym_comm (w4 1) (w4 11),
        comm_elemSym_elemSkew (w4 11) (w4 1) (w4 13) (by decide) (by decide) (by decide)] at hc
    exact hc
  have h2 := DyadicLieSpan.comm (L4_sl_span 0) h11_13
  have h14_2 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨0, by decide⟩) (elemSym ⟨11, by decide⟩ ⟨13, by decide⟩) i j =
      elemSym ⟨12, by decide⟩ ⟨13, by decide⟩ i j := by decide
  have hm2 : matComm (L4_sl 0) (elemSym (w4 11) (w4 13)) = elemSym (w4 12) (w4 13) := by
    funext i j; have hij := h14_2 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
  rw [hm2] at h2
  dsimp only [DyadicSkewReach]
  have hc := DyadicLieSpan.comm (L4_sl_span 1) h2
  have h14_3 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨1, by decide⟩) (elemSym ⟨12, by decide⟩ ⟨13, by decide⟩) i j =
      elemSkew ⟨11, by decide⟩ ⟨12, by decide⟩ i j := by decide
  have hm3 : matComm (L4_sl 1) (elemSym (w4 12) (w4 13)) = elemSkew (w4 11) (w4 12) := by
    funext i j; have hij := h14_3 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
  rwa [hm3] at hc

-- === [THEOREM-MAXIMUM BLOCK 4B END] ===

-- Блок 5A: Симметрический элемент (12, 13) и кососимметрические рёбра 5~12, 6~12 (база n = 4)
-- === [THEOREM-MAXIMUM BLOCK 5A START] ===

theorem base4_sym_12_13 :
    DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 12) (w4 13)) := by
  have h1 := DyadicLieSpan.comm (L4_sl_span 1) base4_skew_1_13
  have h14_1 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨1, by decide⟩) (elemSkew ⟨1, by decide⟩ ⟨13, by decide⟩) i j =
      matSmul (-1) (elemSym ⟨1, by decide⟩ ⟨11, by decide⟩) i j := by decide
  have hm1 : matComm (L4_sl 1) (elemSkew (w4 1) (w4 13)) = matSmul (-1) (elemSym (w4 1) (w4 11)) := by
    funext i j; have hij := h14_1 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, matSmul, elemSym, elemSkew, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
  rw [hm1] at h1
  have h1_11 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 1) (w4 11)) := by
    have hneg := DyadicLieSpan.smul (-1) h1
    have hinv : matSmul (-1) (matSmul (-1) (elemSym (w4 1) (w4 11))) = elemSym (w4 1) (w4 11) := by
      funext i j; dsimp only [matSmul]; omega
    rwa [hinv] at hneg
  have h11_13 : DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 11) (w4 13)) := by
    have hc := DyadicLieSpan.comm h1_11 base4_skew_1_13
    rw [elemSym_comm (w4 1) (w4 11),
        comm_elemSym_elemSkew (w4 11) (w4 1) (w4 13) (by decide) (by decide) (by decide)] at hc; exact hc
  have h2 := DyadicLieSpan.comm (L4_sl_span 0) h11_13
  have h14_2 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨0, by decide⟩) (elemSym ⟨11, by decide⟩ ⟨13, by decide⟩) i j =
      elemSym ⟨12, by decide⟩ ⟨13, by decide⟩ i j := by decide
  have hm2 : matComm (L4_sl 0) (elemSym (w4 11) (w4 13)) = elemSym (w4 12) (w4 13) := by
    funext i j; have hij := h14_2 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
  rwa [hm2] at h2

theorem base4_skew_5_12 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 5) (w4 12) := by
  have hp := DyadicLieSpan.comm
    (DyadicLieSpan.comm (L4_sl_span 1) (L4_sl_span 2))
    (DyadicLieSpan.comm (L4_sl_span 2) (L4_sl_span 3))
  have h14_p : ∀ (i j : Fin 14),
      matComm (matComm (coreL15 14 (by decide) ⟨1, by decide⟩) (coreL15 14 (by decide) ⟨2, by decide⟩))
              (matComm (coreL15 14 (by decide) ⟨2, by decide⟩) (coreL15 14 (by decide) ⟨3, by decide⟩)) i j =
      matAdd (elemSkew ⟨1, by decide⟩ ⟨7, by decide⟩) (elemSkew ⟨12, by decide⟩ ⟨6, by decide⟩) i j := by decide
  have hmp : matComm (matComm (L4_sl 1) (L4_sl 2)) (matComm (L4_sl 2) (L4_sl 3)) =
      matAdd (elemSkew (w4 1) (w4 7)) (elemSkew (w4 12) (w4 6)) := by
    funext i j; have hij := h14_p ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSkew, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
  rw [hmp] at hp
  dsimp only [DyadicSkewReach]
  have hc := DyadicLieSpan.smul (-1) (DyadicLieSpan.comm base4_skew_5_6 hp)
  have h14 : ∀ (i j : Fin 14),
      matSmul (-1) (matComm (elemSkew ⟨5, by decide⟩ ⟨6, by decide⟩)
        (matAdd (elemSkew ⟨1, by decide⟩ ⟨7, by decide⟩) (elemSkew ⟨12, by decide⟩ ⟨6, by decide⟩))) i j =
      elemSkew ⟨5, by decide⟩ ⟨12, by decide⟩ i j := by decide
  have hm : matSmul (-1) (matComm (elemSkew (w4 5) (w4 6))
      (matAdd (elemSkew (w4 1) (w4 7)) (elemSkew (w4 12) (w4 6)))) = elemSkew (w4 5) (w4 12) := by
    funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, matSmul, elemSkew, matAdd, elemE, w4] at hij ⊢; exact hij
  rwa [hm] at hc

theorem base4_skew_6_12 :
    DyadicSkewReach (CompressedGen (slTwistCochain 4)) (w4 6) (w4 12) :=
  dyadic_reach_trans (compressedGen_nonempty (by decide) (slTwistCochain 4))
    (skew_symm base4_skew_5_6) base4_skew_5_12

-- === [THEOREM-MAXIMUM BLOCK 5A END] ===

-- Блок 5A-0A: Матричное тождество [S_{u,v}, S_{v,w}] = A_{u,w} на WorkIdx n
-- === [THEOREM-MAXIMUM BLOCK 5A-0A START] ===

theorem comm_elemSym_chain_work {n : Nat} (u v w : WorkIdx n)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    matComm (elemSym u v) (elemSym v w) = elemSkew u w := by
  dsimp only [matComm, elemSym, elemSkew]
  rw [matMul_add_left (elemE u v) (elemE v u), matMul_add_right (elemE u v),
      matMul_add_right (elemE v u), matMul_add_left (elemE v w) (elemE w v),
      matMul_add_right (elemE v w), matMul_add_right (elemE w v),
      matMul_elemE_eq u v w, matMul_elemE_ne u v w v hvw,
      matMul_elemE_ne v u v w huv, matMul_elemE_ne v u w v huw,
      matMul_elemE_ne v w u v huw.symm, matMul_elemE_ne v w v u hvw.symm,
      matMul_elemE_ne w v u v huv.symm, matMul_elemE_eq w v u]
  funext i j; dsimp only [matAdd, matSub]; omega

-- === [THEOREM-MAXIMUM BLOCK 5A-0A END] ===

-- Блок 5A-0B: Вывод кососимметрического ребра [S_{u,v}, S_{v,w}] = A_{u,w} в оболочке Ли
-- === [THEOREM-MAXIMUM BLOCK 5A-0B START] ===

theorem skew_of_sym_sym {n : Nat} {G : Mat (workDim n) → Prop} {u v w : WorkIdx n}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (h1 : DyadicLieSpan G (elemSym u v)) (h2 : DyadicLieSpan G (elemSym v w)) :
    DyadicSkewReach G u w := by
  dsimp only [DyadicSkewReach]
  have hc := DyadicLieSpan.comm h1 h2
  rwa [comm_elemSym_chain_work u v w huv huw hvw] at hc

-- === [THEOREM-MAXIMUM BLOCK 5B-1A.1 START] ===

private theorem workDim4_eq : workDim 4 = 14 := by decide

private theorem mat_eq_of_fin14 {α : Type _} {A B : Fin (workDim 4) → Fin (workDim 4) → α}
    (h : ∀ i j : Fin 14,
      A ⟨i.val, Nat.lt_of_lt_of_eq i.isLt workDim4_eq.symm⟩
        ⟨j.val, Nat.lt_of_lt_of_eq j.isLt workDim4_eq.symm⟩ =
      B ⟨i.val, Nat.lt_of_lt_of_eq i.isLt workDim4_eq.symm⟩
        ⟨j.val, Nat.lt_of_lt_of_eq j.isLt workDim4_eq.symm⟩) :
    A = B := by
  funext i j
  exact h ⟨i.val, Nat.lt_of_lt_of_eq i.isLt workDim4_eq⟩
    ⟨j.val, Nat.lt_of_lt_of_eq j.isLt workDim4_eq⟩

-- === [THEOREM-MAXIMUM BLOCK 5B-1A.1 END] ===
-- Блок 5B-1A.2: Симметрическая пара (4, 5) через [L4_sl 3, A_{5,12}] + S_{12,13} (база n = 4)
-- === [THEOREM-MAXIMUM BLOCK 5B-1A.2 START] ===

theorem base4_sym_4_5 :
    DyadicLieSpan (CompressedGen (slTwistCochain 4)) (elemSym (w4 4) (w4 5)) := by
  have hc := DyadicLieSpan.comm (L4_sl_span 3) base4_skew_5_12
  have h14 : ∀ (i j : Fin 14),
      matComm (coreL15 14 (by decide) ⟨3, by decide⟩) (elemSkew ⟨5, by decide⟩ ⟨12, by decide⟩) i j =
      matSub (elemSym ⟨12, by decide⟩ ⟨13, by decide⟩) (elemSym ⟨4, by decide⟩ ⟨5, by decide⟩) i j := by decide
  have hm : matComm (L4_sl 3) (elemSkew (w4 5) (w4 12)) =
      matSub (elemSym (w4 12) (w4 13)) (elemSym (w4 4) (w4 5)) := by
    funext i j; have hij := h14 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    dsimp only [matComm, matSub, matMul, elemSym, elemSkew, matAdd, elemE,
      w4, L4_sl, coreL15, compressedL, basisCubeIdx, workToCubeIdx, slTwistCochain] at hij ⊢; exact hij
  rw [hm] at hc
  have hsub := DyadicLieSpan.smul (-1) (DyadicLieSpan.add hc (DyadicLieSpan.smul (-1) base4_sym_12_13))
  have heq : matSmul (-1) (matAdd (matSub (elemSym (w4 12) (w4 13)) (elemSym (w4 4) (w4 5)))
      (matSmul (-1) (elemSym (w4 12) (w4 13)))) = elemSym (w4 4) (w4 5) := by
    funext i j; dsimp only [matSmul, matAdd, matSub]; omega
  rwa [heq] at hsub

-- === [THEOREM-MAXIMUM BLOCK 5B-1A.2 END] ===

end CliffordOdd.TheoremMaximum

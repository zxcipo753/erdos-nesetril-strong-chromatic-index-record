module

public import ErdosNesetril.ExactSharedBridge
public import ErdosNesetril.ExactSecH_DSym
public import ErdosNesetril.ExactSecH_PSD_0
public import ErdosNesetril.ExactSecH_PSD_1
public import ErdosNesetril.ExactSecH_PSD_2
public import ErdosNesetril.ExactSecH_PSD_3
public import ErdosNesetril.ExactSecH_PSD_4
public import ErdosNesetril.ExactSecH_PSD_5
public import ErdosNesetril.ExactSecH_PSD_6
public import ErdosNesetril.ExactSecH_PSD_7
public import ErdosNesetril.ExactSecH_Key_0
public import ErdosNesetril.ExactSecH_Key_1
public import ErdosNesetril.ExactSecH_Key_2
public import ErdosNesetril.ExactSecH_Key_3
public import ErdosNesetril.ExactSecH_Key_4
public import ErdosNesetril.ExactSecH_Key_5
public import ErdosNesetril.ExactSecH_Key_6
public import ErdosNesetril.ExactSecH_Key_7
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

@[expose] public section

namespace ErdosNesetril

private lemma poly_ident_H : ∀ t m s : ℝ,
    (secPW_H.w1 : ℝ) + (secPW_H.wt : ℝ) * t + (secPW_H.wm : ℝ) * (2 * m) + (secPW_H.ws : ℝ) * (2 * s) +
    (secPW_H.wtt : ℝ) * (t * t) + (secPW_H.wmt : ℝ) * (2 * (m * t)) + (secPW_H.wst : ℝ) * (2 * (s * t)) +
    (secPW_H.wmm : ℝ) * (4 * (m * m)) + (secPW_H.wms : ℝ) * (4 * (m * s)) + (secPW_H.wss : ℝ) * (4 * (s * s)) =
    (secUnit_H : ℝ) * (1 / 2 + (t + m) - s) := by
  intro t m s
  dsimp only [secPW_H, secUnit_H]
  simp only [Int.cast_negSucc]
  ring

/-- **First-Moment Exact Certificate Theorem (Section H)**:
`1/2 + E[g] - σ ≥ δ_Q / 100` for every nonempty strong clique `Q` in a `Δ`-regular graph. -/
theorem exact_sec_H {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hreg : ∀ z : V, G.degree z = Δ) {Q : Finset (Sym2 V)}
    (hQ : IsStrongClique G Q) (hpos : 0 < Q.card) :
    (1 / 2 : ℝ) + (∑ e ∈ Q, g_edge G Δ e) / (Q.card : ℝ) - (Q.card : ℝ) / (Δ : ℝ) ^ 2 ≥
      deltaQ Δ Q / 100 := by
  have hPSD_all : ∀ rb ∈ allRootsList, 0 ≤ evalRootMatY G Δ Q rb.1.k rb.1.m secCBlk_H rb.1.flags rb.2 := by
    intro rb hrb
    dsimp only [allRootsList] at hrb
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_0 rootFlags_0_ok secWs_H_r0 secCols_H_r0 rootBidMat_0 secCBlk_H secCols_H_r0_len secPSD_H_r0_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_1 rootFlags_1_ok secWs_H_r1 secCols_H_r1 rootBidMat_1 secCBlk_H secCols_H_r1_len secPSD_H_r1_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_2 rootFlags_2_ok secWs_H_r2 secCols_H_r2 rootBidMat_2 secCBlk_H secCols_H_r2_len secPSD_H_r2_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_3 rootFlags_3_ok secWs_H_r3 secCols_H_r3 rootBidMat_3 secCBlk_H secCols_H_r3_len secPSD_H_r3_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_4 rootFlags_4_ok secWs_H_r4 secCols_H_r4 rootBidMat_4 secCBlk_H secCols_H_r4_len secPSD_H_r4_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_5 rootFlags_5_ok secWs_H_r5 secCols_H_r5 rootBidMat_5 secCBlk_H secCols_H_r5_len secPSD_H_r5_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_6 rootFlags_6_ok secWs_H_r6 secCols_H_r6 rootBidMat_6 secCBlk_H secCols_H_r6_len secPSD_H_r6_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_7 rootFlags_7_ok secWs_H_r7 secCols_H_r7 rootBidMat_7 secCBlk_H secCols_H_r7_len secPSD_H_r7_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_8 rootFlags_8_ok secWs_H_r8 secCols_H_r8 rootBidMat_8 secCBlk_H secCols_H_r8_len secPSD_H_r8_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_9 rootFlags_9_ok secWs_H_r9 secCols_H_r9 rootBidMat_9 secCBlk_H secCols_H_r9_len secPSD_H_r9_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_10 rootFlags_10_ok secWs_H_r10 secCols_H_r10 rootBidMat_10 secCBlk_H secCols_H_r10_len secPSD_H_r10_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_11 rootFlags_11_ok secWs_H_r11 secCols_H_r11 rootBidMat_11 secCBlk_H secCols_H_r11_len secPSD_H_r11_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_12 rootFlags_12_ok secWs_H_r12 secCols_H_r12 rootBidMat_12 secCBlk_H secCols_H_r12_len secPSD_H_r12_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_13 rootFlags_13_ok secWs_H_r13 secCols_H_r13 rootBidMat_13 secCBlk_H secCols_H_r13_len secPSD_H_r13_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_14 rootFlags_14_ok secWs_H_r14 secCols_H_r14 rootBidMat_14 secCBlk_H secCols_H_r14_len secPSD_H_r14_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_15 rootFlags_15_ok secWs_H_r15 secCols_H_r15 rootBidMat_15 secCBlk_H secCols_H_r15_len secPSD_H_r15_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_16 rootFlags_16_ok secWs_H_r16 secCols_H_r16 rootBidMat_16 secCBlk_H secCols_H_r16_len secPSD_H_r16_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_17 rootFlags_17_ok secWs_H_r17 secCols_H_r17 rootBidMat_17 secCBlk_H secCols_H_r17_len secPSD_H_r17_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_18 rootFlags_18_ok secWs_H_r18 secCols_H_r18 rootBidMat_18 secCBlk_H secCols_H_r18_len secPSD_H_r18_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_19 rootFlags_19_ok secWs_H_r19 secCols_H_r19 rootBidMat_19 secCBlk_H secCols_H_r19_len secPSD_H_r19_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_20 rootFlags_20_ok secWs_H_r20 secCols_H_r20 rootBidMat_20 secCBlk_H secCols_H_r20_len secPSD_H_r20_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_21 rootFlags_21_ok secWs_H_r21 secCols_H_r21 rootBidMat_21 secCBlk_H secCols_H_r21_len secPSD_H_r21_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_22 rootFlags_22_ok secWs_H_r22 secCols_H_r22 rootBidMat_22 secCBlk_H secCols_H_r22_len secPSD_H_r22_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_23 rootFlags_23_ok secWs_H_r23 secCols_H_r23 rootBidMat_23 secCBlk_H secCols_H_r23_len secPSD_H_r23_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_24 rootFlags_24_ok secWs_H_r24 secCols_H_r24 rootBidMat_24 secCBlk_H secCols_H_r24_len secPSD_H_r24_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_25 rootFlags_25_ok secWs_H_r25 secCols_H_r25 rootBidMat_25 secCBlk_H secCols_H_r25_len secPSD_H_r25_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_26 rootFlags_26_ok secWs_H_r26 secCols_H_r26 rootBidMat_26 secCBlk_H secCols_H_r26_len secPSD_H_r26_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_27 rootFlags_27_ok secWs_H_r27 secCols_H_r27 rootBidMat_27 secCBlk_H secCols_H_r27_len secPSD_H_r27_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_28 rootFlags_28_ok secWs_H_r28 secCols_H_r28 rootBidMat_28 secCBlk_H secCols_H_r28_len secPSD_H_r28_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_29 rootFlags_29_ok secWs_H_r29 secCols_H_r29 rootBidMat_29 secCBlk_H secCols_H_r29_len secPSD_H_r29_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_30 rootFlags_30_ok secWs_H_r30 secCols_H_r30 rootBidMat_30 secCBlk_H secCols_H_r30_len secPSD_H_r30_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_31 rootFlags_31_ok secWs_H_r31 secCols_H_r31 rootBidMat_31 secCBlk_H secCols_H_r31_len secPSD_H_r31_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_32 rootFlags_32_ok secWs_H_r32 secCols_H_r32 rootBidMat_32 secCBlk_H secCols_H_r32_len secPSD_H_r32_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_33 rootFlags_33_ok secWs_H_r33 secCols_H_r33 rootBidMat_33 secCBlk_H secCols_H_r33_len secPSD_H_r33_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_34 rootFlags_34_ok secWs_H_r34 secCols_H_r34 rootBidMat_34 secCBlk_H secCols_H_r34_len secPSD_H_r34_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_35 rootFlags_35_ok secWs_H_r35 secCols_H_r35 rootBidMat_35 secCBlk_H secCols_H_r35_len secPSD_H_r35_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_36 rootFlags_36_ok secWs_H_r36 secCols_H_r36 rootBidMat_36 secCBlk_H secCols_H_r36_len secPSD_H_r36_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_37 rootFlags_37_ok secWs_H_r37 secCols_H_r37 rootBidMat_37 secCBlk_H secCols_H_r37_len secPSD_H_r37_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_38 rootFlags_38_ok secWs_H_r38 secCols_H_r38 rootBidMat_38 secCBlk_H secCols_H_r38_len secPSD_H_r38_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_39 rootFlags_39_ok secWs_H_r39 secCols_H_r39 rootBidMat_39 secCBlk_H secCols_H_r39_len secPSD_H_r39_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_40 rootFlags_40_ok secWs_H_r40 secCols_H_r40 rootBidMat_40 secCBlk_H secCols_H_r40_len secPSD_H_r40_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_41 rootFlags_41_ok secWs_H_r41 secCols_H_r41 rootBidMat_41 secCBlk_H secCols_H_r41_len secPSD_H_r41_ok
    exact nomatch hrb
  have hbound := shared_section_from_shards hΔ hreg hQ hpos
    secUnit_H secMarginDenom_H secMinFloor_H (by decide) (by decide)
    0 0 secZeroKey_H secPW_H
    secWDSum_H secWDSym_H secWLUSelf_H secWLUAtt_H secCBlk_H
    secWDRaw_H secPL_H secPU_H
    secWD_H_all (Or.inl fun _ => ⟨rfl, rfl⟩) hPSD_all
    secKey_H_g0_ok secKey_H_g1_ok secKey_H_g2_ok secKey_H_g3_ok secKey_H_g4_ok secKey_H_g5_ok secKey_H_g6_ok secKey_H_g7_ok secKey_H_g8_ok secKey_H_g9_ok secKey_H_g10_ok secKey_H_g11_ok secKey_H_g12_ok secKey_H_g13_ok secKey_H_g14_ok secKey_H_g15_ok
  exact exact_sec_H_of_poly hpos secUnit_H (by decide) secPW_H
    (by simpa [secMarginDenom_H] using hbound) poly_ident_H

end ErdosNesetril

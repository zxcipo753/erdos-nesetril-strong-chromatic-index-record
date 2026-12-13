module

public import ErdosNesetril.ExactSharedBridge
public import ErdosNesetril.ExactSecP4_DSym
public import ErdosNesetril.ExactSecP4_PSD_0
public import ErdosNesetril.ExactSecP4_PSD_1
public import ErdosNesetril.ExactSecP4_PSD_2
public import ErdosNesetril.ExactSecP4_PSD_3
public import ErdosNesetril.ExactSecP4_PSD_4
public import ErdosNesetril.ExactSecP4_PSD_5
public import ErdosNesetril.ExactSecP4_PSD_6
public import ErdosNesetril.ExactSecP4_PSD_7
public import ErdosNesetril.ExactSecP4_Key_0
public import ErdosNesetril.ExactSecP4_Key_1
public import ErdosNesetril.ExactSecP4_Key_2
public import ErdosNesetril.ExactSecP4_Key_3
public import ErdosNesetril.ExactSecP4_Key_4
public import ErdosNesetril.ExactSecP4_Key_5
public import ErdosNesetril.ExactSecP4_Key_6
public import ErdosNesetril.ExactSecP4_Key_7
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

@[expose] public section

namespace ErdosNesetril

private lemma poly_ident_P4 : ∀ t m s : ℝ,
    let a := (1250 / 1000 : ℝ) + (550 / 1000 : ℝ) * (s - (1250 / 1000 : ℝ))
    let x := 1 / 2 + m + t / 2
    (secPW_P4.w1 : ℝ) + (secPW_P4.wt : ℝ) * t + (secPW_P4.wm : ℝ) * (2 * m) + (secPW_P4.ws : ℝ) * (2 * s) +
    (secPW_P4.wtt : ℝ) * (t * t) + (secPW_P4.wmt : ℝ) * (2 * (m * t)) + (secPW_P4.wst : ℝ) * (2 * (s * t)) +
    (secPW_P4.wmm : ℝ) * (4 * (m * m)) + (secPW_P4.wms : ℝ) * (4 * (m * s)) + (secPW_P4.wss : ℝ) * (4 * (s * s)) =
    (secUnit_P4 : ℝ) * (x - s - 2 * (x - a) ^ 2 + (a - s) ^ 2 / (1250 / 1000 : ℝ)) -
    4000000 * ((5091952413794151052373991769081555395918188040365672215899387868137575839001277318389948216148 : ℝ) * (s - (1120 / 1000 : ℝ)) * ((1250 / 1000 : ℝ) - s) +
      (214751820880655495011647218646512834154429861425525737536785405642549269821269603599466047440 : ℝ) * ((1250 / 1000 : ℝ) - s) * (t + m) +
      (25455093551125523620674053471089374526674539552666936606941791831869562906532011165784535297100 : ℝ) * ((1250 / 1000 : ℝ) - s) * (1 / 2 + (t + m) - s) +
      (2655919802152280676350567449739155464140329307934382436623417766740136513072179945385570312796 : ℝ) * (s - (1120 / 1000 : ℝ)) * (1 / 2 + (t + m) - s)) := by
  intro t m s
  dsimp only [secPW_P4, secUnit_P4]
  simp only [Int.cast_negSucc]
  ring

/-- **Second-Moment Interval Exact Certificate Theorem (Section P4)**:
`P_i ≥ δ_Q / 12000` on `[1120/1000, 1250/1000]` for every nonempty strong clique `Q` in a `Δ`-regular graph. -/
theorem exact_sec_P4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hreg : ∀ z : V, G.degree z = Δ) {Q : Finset (Sym2 V)}
    (hQ : IsStrongClique G Q) (hpos : 0 < Q.card)
    (hFirst :
      (1 / 2 : ℝ) + (∑ e ∈ Q, g_edge G Δ e) / (Q.card : ℝ) - (Q.card : ℝ) / (Δ : ℝ) ^ 2 ≥
      deltaQ Δ Q / 100)
    (hL : (1120 / 1000 : ℝ) ≤ (Q.card : ℝ) / (Δ : ℝ) ^ 2)
    (hU : (Q.card : ℝ) / (Δ : ℝ) ^ 2 ≤ (1250 / 1000 : ℝ)) :
    let σ : ℝ := (Q.card : ℝ) / (Δ : ℝ) ^ 2
    let a : ℝ := (1250 / 1000 : ℝ) + (550 / 1000 : ℝ) * (σ - (1250 / 1000 : ℝ))
    (∑ e ∈ Q, (x_edge G Δ e - σ - 2 * (x_edge G Δ e - a) ^ 2)) / (Q.card : ℝ) +
      (a - σ) ^ 2 / (1250 / 1000 : ℝ) ≥ deltaQ Δ Q / 12000 := by
  have hPSD_all : ∀ rb ∈ allRootsList, 0 ≤ evalRootMatY G Δ Q rb.1.k rb.1.m secCBlk_P4 rb.1.flags rb.2 := by
    intro rb hrb
    dsimp only [allRootsList] at hrb
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_0 rootFlags_0_ok secWs_P4_r0 secCols_P4_r0 rootBidMat_0 secCBlk_P4 secCols_P4_r0_len secPSD_P4_r0_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_1 rootFlags_1_ok secWs_P4_r1 secCols_P4_r1 rootBidMat_1 secCBlk_P4 secCols_P4_r1_len secPSD_P4_r1_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_2 rootFlags_2_ok secWs_P4_r2 secCols_P4_r2 rootBidMat_2 secCBlk_P4 secCols_P4_r2_len secPSD_P4_r2_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_3 rootFlags_3_ok secWs_P4_r3 secCols_P4_r3 rootBidMat_3 secCBlk_P4 secCols_P4_r3_len secPSD_P4_r3_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_4 rootFlags_4_ok secWs_P4_r4 secCols_P4_r4 rootBidMat_4 secCBlk_P4 secCols_P4_r4_len secPSD_P4_r4_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_5 rootFlags_5_ok secWs_P4_r5 secCols_P4_r5 rootBidMat_5 secCBlk_P4 secCols_P4_r5_len secPSD_P4_r5_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_6 rootFlags_6_ok secWs_P4_r6 secCols_P4_r6 rootBidMat_6 secCBlk_P4 secCols_P4_r6_len secPSD_P4_r6_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_7 rootFlags_7_ok secWs_P4_r7 secCols_P4_r7 rootBidMat_7 secCBlk_P4 secCols_P4_r7_len secPSD_P4_r7_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_8 rootFlags_8_ok secWs_P4_r8 secCols_P4_r8 rootBidMat_8 secCBlk_P4 secCols_P4_r8_len secPSD_P4_r8_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_9 rootFlags_9_ok secWs_P4_r9 secCols_P4_r9 rootBidMat_9 secCBlk_P4 secCols_P4_r9_len secPSD_P4_r9_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_10 rootFlags_10_ok secWs_P4_r10 secCols_P4_r10 rootBidMat_10 secCBlk_P4 secCols_P4_r10_len secPSD_P4_r10_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_11 rootFlags_11_ok secWs_P4_r11 secCols_P4_r11 rootBidMat_11 secCBlk_P4 secCols_P4_r11_len secPSD_P4_r11_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_12 rootFlags_12_ok secWs_P4_r12 secCols_P4_r12 rootBidMat_12 secCBlk_P4 secCols_P4_r12_len secPSD_P4_r12_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_13 rootFlags_13_ok secWs_P4_r13 secCols_P4_r13 rootBidMat_13 secCBlk_P4 secCols_P4_r13_len secPSD_P4_r13_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_14 rootFlags_14_ok secWs_P4_r14 secCols_P4_r14 rootBidMat_14 secCBlk_P4 secCols_P4_r14_len secPSD_P4_r14_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_15 rootFlags_15_ok secWs_P4_r15 secCols_P4_r15 rootBidMat_15 secCBlk_P4 secCols_P4_r15_len secPSD_P4_r15_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_16 rootFlags_16_ok secWs_P4_r16 secCols_P4_r16 rootBidMat_16 secCBlk_P4 secCols_P4_r16_len secPSD_P4_r16_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_17 rootFlags_17_ok secWs_P4_r17 secCols_P4_r17 rootBidMat_17 secCBlk_P4 secCols_P4_r17_len secPSD_P4_r17_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_18 rootFlags_18_ok secWs_P4_r18 secCols_P4_r18 rootBidMat_18 secCBlk_P4 secCols_P4_r18_len secPSD_P4_r18_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_19 rootFlags_19_ok secWs_P4_r19 secCols_P4_r19 rootBidMat_19 secCBlk_P4 secCols_P4_r19_len secPSD_P4_r19_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_20 rootFlags_20_ok secWs_P4_r20 secCols_P4_r20 rootBidMat_20 secCBlk_P4 secCols_P4_r20_len secPSD_P4_r20_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_21 rootFlags_21_ok secWs_P4_r21 secCols_P4_r21 rootBidMat_21 secCBlk_P4 secCols_P4_r21_len secPSD_P4_r21_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_22 rootFlags_22_ok secWs_P4_r22 secCols_P4_r22 rootBidMat_22 secCBlk_P4 secCols_P4_r22_len secPSD_P4_r22_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_23 rootFlags_23_ok secWs_P4_r23 secCols_P4_r23 rootBidMat_23 secCBlk_P4 secCols_P4_r23_len secPSD_P4_r23_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_24 rootFlags_24_ok secWs_P4_r24 secCols_P4_r24 rootBidMat_24 secCBlk_P4 secCols_P4_r24_len secPSD_P4_r24_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_25 rootFlags_25_ok secWs_P4_r25 secCols_P4_r25 rootBidMat_25 secCBlk_P4 secCols_P4_r25_len secPSD_P4_r25_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_26 rootFlags_26_ok secWs_P4_r26 secCols_P4_r26 rootBidMat_26 secCBlk_P4 secCols_P4_r26_len secPSD_P4_r26_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_27 rootFlags_27_ok secWs_P4_r27 secCols_P4_r27 rootBidMat_27 secCBlk_P4 secCols_P4_r27_len secPSD_P4_r27_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_28 rootFlags_28_ok secWs_P4_r28 secCols_P4_r28 rootBidMat_28 secCBlk_P4 secCols_P4_r28_len secPSD_P4_r28_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_29 rootFlags_29_ok secWs_P4_r29 secCols_P4_r29 rootBidMat_29 secCBlk_P4 secCols_P4_r29_len secPSD_P4_r29_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_30 rootFlags_30_ok secWs_P4_r30 secCols_P4_r30 rootBidMat_30 secCBlk_P4 secCols_P4_r30_len secPSD_P4_r30_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_31 rootFlags_31_ok secWs_P4_r31 secCols_P4_r31 rootBidMat_31 secCBlk_P4 secCols_P4_r31_len secPSD_P4_r31_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_32 rootFlags_32_ok secWs_P4_r32 secCols_P4_r32 rootBidMat_32 secCBlk_P4 secCols_P4_r32_len secPSD_P4_r32_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_33 rootFlags_33_ok secWs_P4_r33 secCols_P4_r33 rootBidMat_33 secCBlk_P4 secCols_P4_r33_len secPSD_P4_r33_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_34 rootFlags_34_ok secWs_P4_r34 secCols_P4_r34 rootBidMat_34 secCBlk_P4 secCols_P4_r34_len secPSD_P4_r34_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_35 rootFlags_35_ok secWs_P4_r35 secCols_P4_r35 rootBidMat_35 secCBlk_P4 secCols_P4_r35_len secPSD_P4_r35_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_36 rootFlags_36_ok secWs_P4_r36 secCols_P4_r36 rootBidMat_36 secCBlk_P4 secCols_P4_r36_len secPSD_P4_r36_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_37 rootFlags_37_ok secWs_P4_r37 secCols_P4_r37 rootBidMat_37 secCBlk_P4 secCols_P4_r37_len secPSD_P4_r37_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_38 rootFlags_38_ok secWs_P4_r38 secCols_P4_r38 rootBidMat_38 secCBlk_P4 secCols_P4_r38_len secPSD_P4_r38_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_39 rootFlags_39_ok secWs_P4_r39 secCols_P4_r39 rootBidMat_39 secCBlk_P4 secCols_P4_r39_len secPSD_P4_r39_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_40 rootFlags_40_ok secWs_P4_r40 secCols_P4_r40 rootBidMat_40 secCBlk_P4 secCols_P4_r40_len secPSD_P4_r40_ok
    rcases List.mem_cons.mp hrb with rfl | hrb
    · exact sound_root_psd hΔ hQ.1 hpos rootSpec_41 rootFlags_41_ok secWs_P4_r41 secCols_P4_r41 rootBidMat_41 secCBlk_P4 secCols_P4_r41_len secPSD_P4_r41_ok
    exact nomatch hrb
  have hbound := shared_section_from_shards hΔ hreg hQ hpos
    secUnit_P4 secMarginDenom_P4 secMinFloor_P4 (by decide) (by decide)
    1120 1250 secZeroKey_P4 secPW_P4
    secWDSum_P4 secWDSym_P4 secWLUSelf_P4 secWLUAtt_P4 secCBlk_P4
    secWDRaw_P4 secPL_P4 secPU_P4
    secWD_P4_all (Or.inr ⟨⟨by simpa using hL, by simpa using hU⟩, secLU_P4_all⟩) hPSD_all
    secKey_P4_g0_ok secKey_P4_g1_ok secKey_P4_g2_ok secKey_P4_g3_ok secKey_P4_g4_ok secKey_P4_g5_ok secKey_P4_g6_ok secKey_P4_g7_ok secKey_P4_g8_ok secKey_P4_g9_ok secKey_P4_g10_ok secKey_P4_g11_ok secKey_P4_g12_ok secKey_P4_g13_ok secKey_P4_g14_ok secKey_P4_g15_ok
  exact exact_sec_P_of_poly hΔ hreg hQ.1 hpos hFirst
    (1120 / 1000 : ℝ) (1250 / 1000 : ℝ) (550 / 1000 : ℝ) (1250 / 1000 : ℝ)
    (5091952413794151052373991769081555395918188040365672215899387868137575839001277318389948216148 : ℝ) (214751820880655495011647218646512834154429861425525737536785405642549269821269603599466047440 : ℝ) (25455093551125523620674053471089374526674539552666936606941791831869562906532011165784535297100 : ℝ) (2655919802152280676350567449739155464140329307934382436623417766740136513072179945385570312796 : ℝ)
    (by positivity) (by positivity) (by positivity) (by positivity)
    hL hU secUnit_P4 (by decide) secPW_P4
    (by simpa [secMarginDenom_P4] using hbound) poly_ident_P4

end ErdosNesetril

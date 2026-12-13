module

public import ErdosNesetril.SpecGate
public import ErdosNesetril.Rigidity
public import ErdosNesetril.ExactSecH
public import ErdosNesetril.ExactSecP1
public import ErdosNesetril.ExactSecP2
public import ErdosNesetril.ExactSecP3
public import ErdosNesetril.ExactSecP4
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

@[expose] public section

/-!
# Main Exact `5/4` Reciprocal Inequality, Stability, and Rigidity Theorem (`MainTheorem`)

Assembles all five kernel-verified exact certificates (`ExactSecH`, `ExactSecP1..P4`) with
`MomentsDeduction.regular_stability_of_moments`, `RegularCompletion.exists_regular_completion`,
`RegularCompletion.induced_embedding_monotone`, `RegularCompletion.cauchy_schwarz_weighted`,
`Rigidity.rigidity_forward`, `Rigidity.rigidity_converse`, and `SpecGate.lift_exactReciprocal`
to prove the full universe-polymorphic Theorem 1 (`erdos_nesetril_exact_reciprocal`) against
raw Mathlib `SimpleGraph`!
-/

namespace ErdosNesetril

universe u

/-- **Regular-Graph Quantitative Stability**:
Combines all 5 kernel-verified exact identities (`H`, `P1`, `P2`, `P3`, `P4`) with
`MomentsDeduction.regular_stability_of_moments`. -/
theorem regular_exact_stability {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hreg : ∀ z : V, G.degree z = Δ) {Q : Finset (Sym2 V)}
    (hQ : IsStrongClique G Q) (hpos : 0 < Q.card) :
    ((Q.card : ℝ) / (Δ : ℝ) ^ 2 ≤ (5 / 4 : ℝ) - deltaQ Δ Q / 200) ∧
    (Phi G Δ Q (5 / 4) ≤ 1 - deltaQ Δ Q / 37500) := by
  have hFirst := exact_sec_H hΔ hreg hQ hpos
  refine regular_stability_of_moments hΔ hreg hQ hpos hFirst ?_
  intro i
  fin_cases i
  · exact exact_sec_P1 hΔ hreg hQ hpos hFirst
  · exact exact_sec_P2 hΔ hreg hQ hpos hFirst
  · exact exact_sec_P3 hΔ hreg hQ hpos hFirst
  · exact exact_sec_P4 hΔ hreg hQ hpos hFirst

/-- **General Finite Graph (`Type 0`) Quantitative Stability** via regular completion. -/
theorem general_exact_stability_type0 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ) (hmax : G.maxDegree ≤ Δ)
    {Q : Finset (Sym2 V)} (hQ : IsStrongClique G Q) (hpos : 0 < Q.card) :
    ((Q.card : ℝ) / (Δ : ℝ) ^ 2 ≤ (5 / 4 : ℝ) - deltaQ Δ Q / 200) ∧
    (Phi G Δ Q (5 / 4) ≤ 1 - deltaQ Δ Q / 37500) := by
  obtain ⟨V', _, _, G', _, ι, hreg', hind, _⟩ := exists_regular_completion G hmax
  have hmax' : G'.maxDegree ≤ Δ :=
    SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun z => (hreg' z).le
  have hmono := induced_embedding_monotone ι hind hΔ hmax' hQ
  set Q' : Finset (Sym2 V') := Q.image (Sym2.map ι)
  have hQ' : IsStrongClique G' Q' := hmono.1
  have hcard' : Q'.card = Q.card := hmono.2.1
  have hdelta' : deltaQ Δ Q' = deltaQ Δ Q := hmono.2.2.2.2.1
  have hPhi_le : Phi G Δ Q (5 / 4) ≤ Phi G' Δ Q' (5 / 4) := hmono.2.2.2.2.2.2 (5 / 4) (by norm_num)
  have hstab' := regular_exact_stability hΔ hreg' hQ' (by omega)
  rw [hcard', hdelta'] at hstab'
  exact ⟨hstab'.1, le_trans hPhi_le hstab'.2⟩

/-- **Theorem 1 (`Type 0`)**: Exact `5/4` reciprocal inequality, cardinality bound, defect bounds,
quantitative stability, weighted Cauchy–Schwarz form, and balanced `C₅`-blow-up rigidity. -/
theorem exactReciprocal_type0 : SpecGate.ExactReciprocalStmt.{0} := by
  intro V _ _ G _ Δ hΔ hmax Q hQsub hQclq
  have hQ : IsStrongClique G Q := ⟨hQsub, hQclq⟩
  have hden_rw : ∀ e, denomP G Δ (5 / 4) e =
      (5 / 2 : ℝ) * (Δ : ℝ) ^ 2 -
        ((G.edgeFinset.filter (fun f => ∃ a ∈ e, ∃ b ∈ f, G.Adj a b)).card : ℝ) := by
    intro e; unfold denomP closedConflictDeg linked; ring
  have hPhi_rw : Phi G Δ Q (5 / 4) =
      ∑ e ∈ Q, (1 : ℝ) / ((5 / 2 : ℝ) * (Δ : ℝ) ^ 2 -
        ((G.edgeFinset.filter (fun f => ∃ a ∈ e, ∃ b ∈ f, G.Adj a b)).card : ℝ)) := by
    unfold Phi; simp_rw [hden_rw]
  have hPhi_le_one : Phi G Δ Q (5 / 4) ≤ 1 := by
    by_cases h0 : Q.card = 0
    · rw [Finset.card_eq_zero.mp h0]; simp [Phi]
    · have hpos : 0 < Q.card := Nat.pos_of_ne_zero h0
      have hδ := lem_defect hΔ hmax hQsub hpos
      have hstab := general_exact_stability_type0 hΔ hmax hQ hpos
      linarith [hδ.1, hstab.2]
  have hcard_le : Q.card ≤ (5 * Δ ^ 2) / 4 := by
    by_cases h0 : Q.card = 0
    · omega
    · have hpos : 0 < Q.card := Nat.pos_of_ne_zero h0
      have hδ := lem_defect hΔ hmax hQsub hpos
      have hstab := general_exact_stability_type0 hΔ hmax hQ hpos
      have hσ_le : (Q.card : ℝ) / (Δ : ℝ) ^ 2 ≤ 5 / 4 := by linarith [hδ.1, hstab.1]
      have hΔ2pos : (0 : ℝ) < (Δ : ℝ) ^ 2 := by positivity
      have h4R : (4 * Q.card : ℝ) ≤ (5 * Δ ^ 2 : ℝ) := by
        have h1 : (Q.card : ℝ) ≤ (5 / 4 : ℝ) * (Δ : ℝ) ^ 2 := (div_le_iff₀ hΔ2pos).mp hσ_le
        linarith
      have h4N : 4 * Q.card ≤ 5 * Δ ^ 2 := by exact_mod_cast h4R
      omega
  refine ⟨by rwa [← hPhi_rw], hcard_le, ?_, ?_, ?_⟩
  · -- Part 3: Quantitative stability and weighted Cauchy–Schwarz for `0 < Q.card`
    intro hpos
    have hδ := lem_defect hΔ hmax hQsub hpos
    have hstab := general_exact_stability_type0 hΔ hmax hQ hpos
    refine ⟨⟨hδ.2.1, hδ.2.2⟩, hstab.1, by rw [← hPhi_rw]; exact hstab.2, fun w => ?_⟩
    have hcs := cauchy_schwarz_weighted hΔ hmax (by norm_num : (1 : ℝ) < 5 / 4) Q w
    have hsum_nn : 0 ≤ ∑ e ∈ Q, denomP G Δ (5 / 4) e * (w e) ^ 2 := by
      refine Finset.sum_nonneg fun e _ => ?_
      have hdp := denomP_pos hΔ hmax (by norm_num : (1 : ℝ) < 5 / 4) e
      positivity
    have hmul : Phi G Δ Q (5 / 4) * ∑ e ∈ Q, denomP G Δ (5 / 4) e * (w e) ^ 2 ≤
        (1 - deltaQ Δ Q / 37500) * ∑ e ∈ Q, denomP G Δ (5 / 4) e * (w e) ^ 2 :=
      mul_le_mul_of_nonneg_right hstab.2 hsum_nn
    have hle := le_trans hcs hmul
    simp only [hden_rw] at hle
    exact hle
  · -- Part 4: Rigidity for `Phi(Q; 5/4) = 1`
    rw [← hPhi_rw]
    constructor
    · intro hPhi1
      have hpos : 0 < Q.card := by
        by_contra h0
        have hce : Q.card = 0 := by omega
        rw [Finset.card_eq_zero.mp hce] at hPhi1
        simp [Phi] at hPhi1
      have hδ := lem_defect hΔ hmax hQsub hpos
      have hstab := general_exact_stability_type0 hΔ hmax hQ hpos
      have hδ0 : deltaQ Δ Q = 0 := by linarith [hδ.1, hstab.2]
      exact rigidity_forward hΔ hmax hQ hpos hδ0 (Or.inl hPhi1)
    · rintro ⟨hEv, C, hQC, ⟨iso⟩⟩
      exact (rigidity_converse hΔ hEv C hQC iso).1
  · -- Part 5: Rigidity for `4 * Q.card = 5 * Δ ^ 2`
    constructor
    · intro hcardEq
      have hpos : 0 < Q.card := by nlinarith
      have hδ := lem_defect hΔ hmax hQsub hpos
      have hstab := general_exact_stability_type0 hΔ hmax hQ hpos
      have hΔ2ne : ((Δ : ℝ) ^ 2) ≠ 0 := by positivity
      have hσEq : (Q.card : ℝ) / (Δ : ℝ) ^ 2 = 5 / 4 := by
        have h4R : (4 : ℝ) * (Q.card : ℝ) = 5 * (Δ : ℝ) ^ 2 := by exact_mod_cast hcardEq
        field_simp
        linarith
      have hδ0 : deltaQ Δ Q = 0 := by linarith [hδ.1, hstab.1, hσEq]
      exact rigidity_forward hΔ hmax hQ hpos hδ0 (Or.inr hcardEq)
    · rintro ⟨hEv, C, hQC, ⟨iso⟩⟩
      exact (rigidity_converse hΔ hEv C hQC iso).2

/-- **Main Theorem 1 (Universe-Polymorphic `V : Type u`)**:
Exact `5/4` reciprocal inequality, cardinality bound `⌊5Δ²/4⌋`, defect bounds, quantitative
stability (`q/Δ² ≤ 5/4 - δ_Q/200` and `Φ(Q; 5/4) ≤ 1 - δ_Q/37500`), weighted Cauchy–Schwarz
form, and exact balanced `C₅`-blow-up rigidity characterization for both equalities. -/
theorem erdos_nesetril_exact_reciprocal : SpecGate.ExactReciprocalStmt.{u} :=
  SpecGate.lift_exactReciprocal exactReciprocal_type0

end ErdosNesetril

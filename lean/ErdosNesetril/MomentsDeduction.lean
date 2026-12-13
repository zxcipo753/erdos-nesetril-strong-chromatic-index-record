module

public import ErdosNesetril.RegularCompletion
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

@[expose] public section

/-!
# Section 2.1–2.2: From the Two Moments (Lemma 3) to Reciprocal & Stability Bounds

Formalizes:
* `eq:quadratic`: the moving-center identity
  `a² (1/σ - E[1/x]) - P = E[(2 - 1/x)(x - a)²] + (1/σ - 1/U)(a - σ)² ≥ 0`.
* `regular_stability_of_moments`: Given the first-moment bound `A_Q ≥ δ_Q / 100`
  and the four interval second-moment bounds `P_i ≥ δ_Q / 12000` (from `Lemma 3`),
  deduce `σ ≤ 5/4 - δ_Q / 200` and `Φ(Q; 5/4) ≤ 1 - δ_Q / 37500` for every nonempty
  strong clique `Q` in a `Δ`-regular finite simple graph.
-/

namespace ErdosNesetril

section MomentsDeduction

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper for `t_e, m_e, g_e` directly on an edge `e : Sym2 V` (symmetric in endpoints). -/
noncomputable def t_edge (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v => t_uv G Δ u v, fun u v => by
    dsimp only [t_uv]; rw [Finset.inter_comm]⟩ e

noncomputable def m_edge (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v => m_uv G Δ u v, fun u v => by
    dsimp only [m_uv]
    have hset : G.edgeFinset.filter (fun f => ∀ x ∈ f, x ∈ S_uv G u v) =
        G.edgeFinset.filter (fun f => ∀ x ∈ f, x ∈ S_uv G v u) := by
      ext f
      simp only [Finset.mem_filter, S_uv, Finset.mem_union, or_comm]
    rw [hset]⟩ e

noncomputable def g_edge (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (e : Sym2 V) : ℝ :=
  t_edge G Δ e + m_edge G Δ e

noncomputable def x_edge (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (e : Sym2 V) : ℝ :=
  (1 / 2 : ℝ) + m_edge G Δ e + t_edge G Δ e / 2

lemma t_edge_mk (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (u v : V) :
    t_edge G Δ s(u, v) = t_uv G Δ u v := rfl

lemma m_edge_mk (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (u v : V) :
    m_edge G Δ s(u, v) = m_uv G Δ u v := rfl

lemma g_edge_mk (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (u v : V) :
    g_edge G Δ s(u, v) = g_uv G Δ u v := rfl

/-- The moving-center quadratic remainder identity (`eq:quadratic`) at any `x ∈ [1/2, 3/2]`,
`0 < σ ≤ U`, `a > 0`. -/
lemma moving_center_pointwise {x a σ U : ℝ} (hx : 1 / 2 ≤ x) (hσ : 0 < σ) (hσU : σ ≤ U) :
    a ^ 2 * (1 / σ - 1 / x) - (x - σ - 2 * (x - a) ^ 2 + (a - σ) ^ 2 / U) =
    (2 - 1 / x) * (x - a) ^ 2 + (1 / σ - 1 / U) * (a - σ) ^ 2 := by
  have hxpos : 0 < x := by linarith
  have hUpos : 0 < U := lt_of_lt_of_le hσ hσU
  have hxne : x ≠ 0 := hxpos.ne'
  have hσne : σ ≠ 0 := hσ.ne'
  have hUne : U ≠ 0 := hUpos.ne'
  field_simp
  ring

lemma moving_center_nonneg {x a σ U : ℝ} (hx : 1 / 2 ≤ x) (hσ : 0 < σ) (hσU : σ ≤ U) :
    x - σ - 2 * (x - a) ^ 2 + (a - σ) ^ 2 / U ≤ a ^ 2 * (1 / σ - 1 / x) := by
  have heq := moving_center_pointwise (a := a) hx hσ hσU
  have hxpos : 0 < x := by linarith
  have hUpos : 0 < U := lt_of_lt_of_le hσ hσU
  have h1 : 0 ≤ 2 - 1 / x := by
    have : 1 / x ≤ 2 := by
      rw [div_le_iff₀ hxpos]; linarith
    linarith
  have h2 : 0 ≤ 1 / σ - 1 / U := by
    have : 1 / U ≤ 1 / σ := one_div_le_one_div_of_le hσ hσU
    linarith
  have hrhs : 0 ≤ (2 - 1 / x) * (x - a) ^ 2 + (1 / σ - 1 / U) * (a - σ) ^ 2 := by positivity
  linarith

/-- The four interval rows of Lemma 3 (`lem:moments`). -/
noncomputable def momentRow (i : Fin 4) : ℝ × ℝ × ℝ × ℝ :=
  match i with
  | ⟨0, _⟩ => (500 / 1000, 800 / 1000, 410 / 1000, 950 / 1000)
  | ⟨1, _⟩ => (800 / 1000, 975 / 1000, 540 / 1000, 1080 / 1000)
  | ⟨2, _⟩ => (975 / 1000, 1120 / 1000, 600 / 1000, 1170 / 1000)
  | ⟨3, _⟩ => (1120 / 1000, 1250 / 1000, 550 / 1000, 1250 / 1000)

/-- **Section 2.2 Deduction in the Regular Case**:
From the two moment estimates (`eq:first` and `eq:second`), deduce both quantitative
stability bounds (`eq:stability`) for any nonempty strong clique `Q` in a `Δ`-regular graph. -/
theorem regular_stability_of_moments
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (hreg : ∀ z : V, G.degree z = Δ)
    {Q : Finset (Sym2 V)} (hQ : IsStrongClique G Q) (hpos : 0 < Q.card)
    (hFirst :
      (1 / 2 : ℝ) + (∑ e ∈ Q, g_edge G Δ e) / (Q.card : ℝ) - (Q.card : ℝ) / (Δ : ℝ) ^ 2 ≥
      deltaQ Δ Q / 100)
    (hSecond : ∀ i : Fin 4,
      let (L, U, lam, aU) := momentRow i
      let σ : ℝ := (Q.card : ℝ) / (Δ : ℝ) ^ 2
      L ≤ σ → σ ≤ U →
      let a : ℝ := aU + lam * (σ - U)
      (∑ e ∈ Q, (x_edge G Δ e - σ - 2 * (x_edge G Δ e - a) ^ 2)) / (Q.card : ℝ) +
        (a - σ) ^ 2 / U ≥ deltaQ Δ Q / 12000) :
    ((Q.card : ℝ) / (Δ : ℝ) ^ 2 ≤ (5 / 4 : ℝ) - deltaQ Δ Q / 200) ∧
    (Phi G Δ Q (5 / 4) ≤ 1 - deltaQ Δ Q / 37500) := by
  have hmax : G.maxDegree ≤ Δ :=
    SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun z => (hreg z).le
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by positivity
  have hΔ2pos : (0 : ℝ) < (Δ : ℝ) ^ 2 := by positivity
  have hqpos : (0 : ℝ) < (Q.card : ℝ) := by positivity
  set σ : ℝ := (Q.card : ℝ) / (Δ : ℝ) ^ 2 with hσ_def
  have hσpos : 0 < σ := by positivity
  have hδ := lem_defect hΔ hmax hQ.1 hpos
  -- Per-edge facts from regularity and Lemma 2
  have hedge_facts : ∀ e ∈ Q,
      0 ≤ t_edge G Δ e ∧ 0 ≤ m_edge G Δ e ∧ 0 ≤ g_edge G Δ e ∧ g_edge G Δ e ≤ 3 / 2 ∧
      σ ≤ 2 - g_edge G Δ e ∧
      1 / 2 ≤ x_edge G Δ e ∧ x_edge G Δ e ≤ 1 / 2 + g_edge G Δ e ∧
      denomP G Δ (5 / 4) e = (1 / 2 + g_edge G Δ e) * (Δ : ℝ) ^ 2 := by
    intro e he
    have hcc_ge : (Q.card : ℝ) ≤ (closedConflictDeg G e : ℝ) := by
      exact_mod_cast card_le_closedConflictDeg hQ he
    induction e with
    | h u v =>
      rw [t_edge_mk, m_edge_mk, g_edge_mk]
      have hb := g_uv_bounds hΔ hreg u v
      have hcl := lem_closed_regular hΔ hreg (u := u) (v := v)
      have hg0 : 0 ≤ g_uv G Δ u v := by unfold g_uv; linarith
      have hσ_le : σ ≤ 2 - g_uv G Δ u v := by
        rw [hσ_def, div_le_iff₀ hΔ2pos]; linarith
      have hx_eq : x_edge G Δ s(u, v) = 1 / 2 + m_uv G Δ u v + t_uv G Δ u v / 2 := rfl
      have hden : denomP G Δ (5 / 4) s(u, v) = (1 / 2 + g_uv G Δ u v) * (Δ : ℝ) ^ 2 := by
        unfold denomP; rw [hcl]; ring
      refine ⟨hb.1, hb.2.2.1, hg0, hb.2.2.2.2, hσ_le, ?_, ?_, hden⟩
      · rw [hx_eq]; linarith
      · rw [hx_eq]; unfold g_uv; linarith
  -- Average g ≤ 2 - σ
  have hEg_le : (∑ e ∈ Q, g_edge G Δ e) / (Q.card : ℝ) ≤ 2 - σ := by
    rw [div_le_iff₀ hqpos]
    calc ∑ e ∈ Q, g_edge G Δ e
        ≤ ∑ _e ∈ Q, (2 - σ) := Finset.sum_le_sum fun e he => by linarith [(hedge_facts e he).2.2.2.2.1]
      _ = (2 - σ) * (Q.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Part 1: size stability bound σ ≤ 5/4 - δ_Q / 200
  have hσ_stab : σ ≤ (5 / 4 : ℝ) - deltaQ Δ Q / 200 := by linarith
  have hσ_le_54 : σ ≤ 5 / 4 := by linarith [hδ.1]
  -- Rewrite Φ(Q; 5/4) = σ * (1/q * ∑ 1 / (1/2 + g_e))
  have hPhi_eq : Phi G Δ Q (5 / 4) =
      σ * ((∑ e ∈ Q, (1 : ℝ) / (1 / 2 + g_edge G Δ e)) / (Q.card : ℝ)) := by
    unfold Phi
    have hsum : ∑ e ∈ Q, (1 : ℝ) / denomP G Δ (5 / 4) e =
        ∑ e ∈ Q, ((1 : ℝ) / (1 / 2 + g_edge G Δ e)) / (Δ : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl fun e he => ?_
      rw [(hedge_facts e he).2.2.2.2.2.2.2, div_div, mul_comm]
    rw [hsum, ← Finset.sum_div, hσ_def]
    field_simp
  -- Part 2: reciprocal stability bound Φ(Q; 5/4) ≤ 1 - δ_Q / 37500
  have hPhi_stab : Phi G Δ Q (5 / 4) ≤ 1 - deltaQ Δ Q / 37500 := by
    by_cases hlow : σ ≤ 1 / 2
    · -- Case 0 < σ ≤ 1/2: use (1/2 + g)(2 - g) = 1 + g(3/2 - g) ≥ 1, so 1/(1/2 + g) ≤ 2 - g
      have hinv_le : ∀ e ∈ Q, (1 : ℝ) / (1 / 2 + g_edge G Δ e) ≤ 2 - g_edge G Δ e := by
        intro e he
        have hf := hedge_facts e he
        have hpos_den : 0 < 1 / 2 + g_edge G Δ e := by linarith
        rw [div_le_iff₀ hpos_den]
        have hquad : (2 - g_edge G Δ e) * (1 / 2 + g_edge G Δ e) =
            1 + g_edge G Δ e * (3 / 2 - g_edge G Δ e) := by ring
        nlinarith
      have hsum_le : (∑ e ∈ Q, (1 : ℝ) / (1 / 2 + g_edge G Δ e)) / (Q.card : ℝ) ≤
          2 - (∑ e ∈ Q, g_edge G Δ e) / (Q.card : ℝ) := by
        have h1 : ∑ e ∈ Q, (1 : ℝ) / (1 / 2 + g_edge G Δ e) ≤
            ∑ e ∈ Q, (2 - g_edge G Δ e) := Finset.sum_le_sum hinv_le
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
        rw [div_le_iff₀ hqpos]
        have hmul : (2 - (∑ e ∈ Q, g_edge G Δ e) / (Q.card : ℝ)) * (Q.card : ℝ) =
            (Q.card : ℝ) * 2 - ∑ e ∈ Q, g_edge G Δ e := by field_simp
        linarith
      have hPhi_le : Phi G Δ Q (5 / 4) ≤ σ * (2 - (∑ e ∈ Q, g_edge G Δ e) / (Q.card : ℝ)) := by
        rw [hPhi_eq]; exact mul_le_mul_of_nonneg_left hsum_le hσpos.le
      set A := (1 / 2 : ℝ) + (∑ e ∈ Q, g_edge G Δ e) / (Q.card : ℝ) - σ
      have hident : 1 - σ * (2 - (∑ e ∈ Q, g_edge G Δ e) / (Q.card : ℝ)) =
          (2 - σ) * (1 / 2 - σ) + σ * A := by ring
      -- Note: (2 - σ)(1/2 - σ) + σ A ≥ (1 - 2σ)(1/2) + σ(δ/100) ≥ ... wait: check exact paper line 448!
      -- Paper: (2 - σ)(1/2 - σ) + σ A_Q ≥ (δ/100)*(1/2 - σ) + σ*(δ/100)? No: 2 - σ ≥ 3/2 ≥ 1/200!
      -- Wait: (2 - σ) ≥ 3/2 ≥ 1/100 ≥ δ/100, and 1/2 - σ ≥ 0, and σ > 0, A ≥ δ/100!
      -- So (2 - σ)(1/2 - σ) + σ A ≥ (δ/100)(1/2 - σ) + (δ/100) σ = (δ/100)*(1/2) = δ/200!!
      have h2m : deltaQ Δ Q / 100 ≤ 2 - σ := by linarith [hδ.2.2]
      have hstep1 : (deltaQ Δ Q / 100) * (1 / 2 - σ) ≤ (2 - σ) * (1 / 2 - σ) :=
        mul_le_mul_of_nonneg_right h2m (by linarith)
      have hstep2 : σ * (deltaQ Δ Q / 100) ≤ σ * A :=
        mul_le_mul_of_nonneg_left hFirst hσpos.le
      have hδ200 : deltaQ Δ Q / 200 ≤ 1 - Phi G Δ Q (5 / 4) := by linarith
      linarith [hδ.1]
    · -- Case 1/2 < σ ≤ 5/4: pick the covering row i : Fin 4!
      push Not at hlow
      have hrow_apply : ∀ (L U lam aU : ℝ),
          L ≤ σ → σ ≤ U →
          let a := aU + lam * (σ - U)
          0 < a → a ≤ 5 / 4 →
          (∑ e ∈ Q, (x_edge G Δ e - σ - 2 * (x_edge G Δ e - a) ^ 2)) / (Q.card : ℝ) +
            (a - σ) ^ 2 / U ≥ deltaQ Δ Q / 12000 →
          Phi G Δ Q (5 / 4) ≤ 1 - deltaQ Δ Q / 37500 := by
        intro L U lam aU hL hU a ha_pos ha_le hP
        -- Bound 1 / (1/2 + g_e) ≤ 1 / x_e
        have hPhi_le_x : Phi G Δ Q (5 / 4) ≤
            σ * ((∑ e ∈ Q, (1 : ℝ) / x_edge G Δ e) / (Q.card : ℝ)) := by
          rw [hPhi_eq]
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (Finset.sum_le_sum fun e he => ?_) hqpos.le) hσpos.le
          have hf := hedge_facts e he
          have hxpos : 0 < x_edge G Δ e := by linarith only [hf.2.2.2.2.2.1]
          exact one_div_le_one_div_of_le hxpos hf.2.2.2.2.2.2.1
        -- Average moving_center_nonneg over e ∈ Q
        have havg_mc :
            (∑ e ∈ Q, (x_edge G Δ e - σ - 2 * (x_edge G Δ e - a) ^ 2)) / (Q.card : ℝ) +
              (a - σ) ^ 2 / U ≤
            a ^ 2 * (1 / σ - (∑ e ∈ Q, (1 : ℝ) / x_edge G Δ e) / (Q.card : ℝ)) := by
          have hsum_le :
              ∑ e ∈ Q, (x_edge G Δ e - σ - 2 * (x_edge G Δ e - a) ^ 2 + (a - σ) ^ 2 / U) ≤
              ∑ e ∈ Q, a ^ 2 * (1 / σ - 1 / x_edge G Δ e) :=
            Finset.sum_le_sum fun e he =>
              moving_center_nonneg (a := a) (hedge_facts e he).2.2.2.2.2.1 hσpos hU
          have hl : ∑ e ∈ Q, (x_edge G Δ e - σ - 2 * (x_edge G Δ e - a) ^ 2 + (a - σ) ^ 2 / U) =
              (∑ e ∈ Q, (x_edge G Δ e - σ - 2 * (x_edge G Δ e - a) ^ 2)) +
              (Q.card : ℝ) * ((a - σ) ^ 2 / U) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          have hr : ∑ e ∈ Q, a ^ 2 * (1 / σ - 1 / x_edge G Δ e) =
              a ^ 2 * ((Q.card : ℝ) * (1 / σ) - ∑ e ∈ Q, 1 / x_edge G Δ e) := by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          rw [hl, hr] at hsum_le
          have hdiv := div_le_div_of_nonneg_right hsum_le hqpos.le
          have hlhs : ((∑ e ∈ Q, (x_edge G Δ e - σ - 2 * (x_edge G Δ e - a) ^ 2)) +
              (Q.card : ℝ) * ((a - σ) ^ 2 / U)) / (Q.card : ℝ) =
              (∑ e ∈ Q, (x_edge G Δ e - σ - 2 * (x_edge G Δ e - a) ^ 2)) / (Q.card : ℝ) +
              (a - σ) ^ 2 / U := by field_simp
          have hrhs : (a ^ 2 * ((Q.card : ℝ) * (1 / σ) - ∑ e ∈ Q, 1 / x_edge G Δ e)) / (Q.card : ℝ) =
              a ^ 2 * (1 / σ - (∑ e ∈ Q, 1 / x_edge G Δ e) / (Q.card : ℝ)) := by field_simp
          linarith only [hdiv, hlhs, hrhs]
        have hP_le : deltaQ Δ Q / 12000 ≤
            a ^ 2 * (1 / σ - (∑ e ∈ Q, (1 : ℝ) / x_edge G Δ e) / (Q.card : ℝ)) :=
          le_trans hP havg_mc
        have hmul_σ : σ * (deltaQ Δ Q / 12000) ≤
            a ^ 2 * (1 - σ * ((∑ e ∈ Q, (1 : ℝ) / x_edge G Δ e) / (Q.card : ℝ))) := by
          have h1 := mul_le_mul_of_nonneg_left hP_le hσpos.le
          have hr : σ * (a ^ 2 * (1 / σ - (∑ e ∈ Q, (1 : ℝ) / x_edge G Δ e) / (Q.card : ℝ))) =
              a ^ 2 * (1 - σ * ((∑ e ∈ Q, (1 : ℝ) / x_edge G Δ e) / (Q.card : ℝ))) := by
            field_simp
          linarith only [h1, hr]
        have ha2_pos : 0 < a ^ 2 := by positivity
        have ha2_le : a ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by nlinarith only [ha_pos, ha_le]
        have hstep : σ * (deltaQ Δ Q / 12000) / a ^ 2 ≤
            1 - σ * ((∑ e ∈ Q, (1 : ℝ) / x_edge G Δ e) / (Q.card : ℝ)) := by
          rw [div_le_iff₀ ha2_pos]; linarith only [hmul_σ]
        have hcoef : deltaQ Δ Q / 37500 ≤ σ * (deltaQ Δ Q / 12000) / a ^ 2 := by
          rw [le_div_iff₀ ha2_pos]
          have h1 : (1 / 2 : ℝ) * (deltaQ Δ Q / 12000) ≤ σ * (deltaQ Δ Q / 12000) :=
            mul_le_mul_of_nonneg_right hlow.le (by linarith only [hδ.1])
          have h2 : (deltaQ Δ Q / 37500) * a ^ 2 ≤ (deltaQ Δ Q / 37500) * (5 / 4 : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left ha2_le (by linarith only [hδ.1])
          linarith only [h1, h2]
        linarith only [hPhi_le_x, hstep, hcoef]
      by_cases h1 : σ ≤ 800 / 1000
      · exact hrow_apply (500 / 1000) (800 / 1000) (410 / 1000) (950 / 1000)
          (by linarith only [hlow]) h1 (by linarith only [hlow, h1]) (by linarith only [hlow, h1])
          (hSecond ⟨0, by decide⟩ (by linarith only [hlow]) h1)
      · by_cases h2 : σ ≤ 975 / 1000
        · exact hrow_apply (800 / 1000) (975 / 1000) (540 / 1000) (1080 / 1000)
            (by linarith only [h1]) h2 (by linarith only [h1, h2]) (by linarith only [h1, h2])
            (hSecond ⟨1, by decide⟩ (by linarith only [h1]) h2)
        · by_cases h3 : σ ≤ 1120 / 1000
          · exact hrow_apply (975 / 1000) (1120 / 1000) (600 / 1000) (1170 / 1000)
              (by linarith only [h2]) h3 (by linarith only [h2, h3]) (by linarith only [h2, h3])
              (hSecond ⟨2, by decide⟩ (by linarith only [h2]) h3)
          · exact hrow_apply (1120 / 1000) (1250 / 1000) (550 / 1000) (1250 / 1000)
              (by linarith only [h3]) (by linarith only [hσ_le_54])
              (by linarith only [h3, hσ_le_54]) (by linarith only [h3, hσ_le_54])
              (hSecond ⟨3, by decide⟩ (by linarith only [h3]) (by linarith only [hσ_le_54]))
  exact ⟨hσ_stab, hPhi_stab⟩

end MomentsDeduction

end ErdosNesetril

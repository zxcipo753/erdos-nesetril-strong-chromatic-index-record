module

public import ErdosNesetril.SpecGate
public import ErdosNesetril.InducedC5CertA
public import ErdosNesetril.InducedC5CertB
import Mathlib.Tactic

@[expose] public section

/-!
# Section 5.3–5.4: Deduction of All Three Induced-`C₅` Theorems (Theorem 3)

Combines the kernel-verified `TABLE_A` and `TABLE_B` certificates (`InducedC5CertA`,
`InducedC5CertB`) with regular completion (`RegularCompletion.exists_regular_completion`)
to prove all three raw Mathlib `SimpleGraph` statements in `SpecGate.lean`:
* `erdos_nesetril_induced_c5_weighted : InducedC5WeightedStmt.{u}` (Theorem 3(a))
* `erdos_nesetril_induced_c5_free : InducedC5FreeReciprocalStmt.{u}` (Theorem 3(b), `1.2216587065`)
* `erdos_nesetril_induced_c5_cover : InducedC5CoverReciprocalStmt.{u}` (Theorem 3(b), sparse cover `R`)
-/

namespace ErdosNesetril

open SpecGate

universe u

/-! ### Theorem 3(a): Weighted Induced-`C₅` Inequality -/

theorem inducedC5Weighted_type0 : InducedC5WeightedStmt.{0} := by
  intro V _ _ G _ Δ hΔ hmax Q hQsub hQlink w hw hZ
  have hQ : IsStrongClique G Q := ⟨hQsub, hQlink⟩
  obtain ⟨V', _, _, G', _, ι, hreg', hind, hCef⟩ := exists_regular_completion G hmax
  have hmax' : G'.maxDegree ≤ Δ :=
    SimpleGraph.maxDegree_le_of_forall_degree_le _ _ (fun v => le_of_eq (hreg' v))
  have hmono := induced_embedding_monotone ι hind hΔ hmax' hQ
  set Q' : Finset (Sym2 V') := Q.image (Sym2.map ι)
  have hQ' : IsStrongClique G' Q' := hmono.1
  have hcc_le : ∀ e ∈ G.edgeFinset, closedConflictDeg G e ≤ closedConflictDeg G' (e.map ι) := hmono.2.2.2.2.2.1
  have hinj_map : Function.Injective (Sym2.map ι) := Sym2.map.injective ι.injective
  -- Push weights forward to `Q'`, extending by zero outside `Q'`:
  classical
  let w' : Sym2 V' → ℝ := fun e' =>
    if h : ∃ e ∈ Q, e.map ι = e' then w h.choose else 0
  have hw'_apply : ∀ e ∈ Q, w' (e.map ι) = w e := by
    intro e he
    have hex : ∃ e₀ ∈ Q, e₀.map ι = e.map ι := ⟨e, he, rfl⟩
    dsimp only [w']
    simp only [hex, ↓reduceDIte]
    have heq : hex.choose = e := hinj_map hex.choose_spec.2
    rw [heq]
  have hw'_nonneg : ∀ e', 0 ≤ w' e' := by
    intro e'; dsimp only [w']
    split_ifs with h
    · exact hw _ h.choose_spec.1
    · exact le_refl 0
  have hw'_supp : ∀ e', e' ∉ Q' → w' e' = 0 := by
    intro e' he'; dsimp only [w']
    have hnot : ¬ ∃ e ∈ Q, e.map ι = e' := fun ⟨e, he, hmap⟩ =>
      he' (Finset.mem_image.mpr ⟨e, he, hmap⟩)
    simp only [hnot, ↓reduceDIte]
  have hW_eq : ∑ e' ∈ Q', w' e' = ∑ e ∈ Q, w e := by
    rw [Finset.sum_image (fun a _ b _ h => hinj_map h)]
    exact Finset.sum_congr rfl (fun e he => hw'_apply e he)
  have hZ_eq : ∑ e' ∈ Q', (w' e') ^ 2 = ∑ e ∈ Q, (w e) ^ 2 := by
    rw [Finset.sum_image (fun a _ b _ h => hinj_map h)]
    exact Finset.sum_congr rfl (fun e he => by rw [hw'_apply e he])
  have hCef_sum_eq :
      (∑ e' ∈ Q', ∑ f' ∈ Q', (C_ef G' e' f' : ℝ) * w' e' * w' f') =
      ∑ e ∈ Q, ∑ f ∈ Q, (C_ef G e f : ℝ) * w e * w f := by
    rw [Finset.sum_image (fun a _ b _ h => hinj_map h)]
    apply Finset.sum_congr rfl; intro e he
    rw [Finset.sum_image (fun a _ b _ h => hinj_map h)]
    apply Finset.sum_congr rfl; intro f hf
    rw [hw'_apply e he, hw'_apply f hf, hCef e (hQsub he) f (hQsub hf)]
  have hgamma_sum_le :
      (∑ e' ∈ Q', gamma G' Δ e' * (w' e') ^ 2) ≤ ∑ e ∈ Q, gamma G Δ e * (w e) ^ 2 := by
    rw [Finset.sum_image (fun a _ b _ h => hinj_map h)]
    apply Finset.sum_le_sum; intro e he
    rw [hw'_apply e he]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold gamma
    have hle : (closedConflictDeg G e : ℝ) ≤ (closedConflictDeg G' (e.map ι) : ℝ) := by
      exact_mod_cast hcc_le e (hQsub he)
    linarith
  have hZ' : 0 < ∑ e' ∈ Q', (w' e') ^ 2 := hZ_eq.symm ▸ hZ
  have hA := induced_c5_bound_A hΔ hreg' hQ' hw'_nonneg hw'_supp hZ'
  have hB := induced_c5_bound_B hΔ hreg' hQ' hw'_nonneg hw'_supp hZ'
  dsimp only at hA hB ⊢
  rw [hW_eq, hZ_eq, hCef_sum_eq] at hA hB
  set Z : ℝ := ∑ e ∈ Q, (w e) ^ 2
  set W : ℝ := ∑ e ∈ Q, w e
  set η : ℝ := (∑ e ∈ Q, ∑ f ∈ Q, (C_ef G e f : ℝ) * w e * w f) / (2 * (Δ : ℝ) ^ 3 * Z)
  have hΔ2Z_pos : (0 : ℝ) < (Δ : ℝ) ^ 2 * Z := by positivity
  have hscale_pos : (0 : ℝ) < (scaleBig : ℝ) := by unfold scaleBig; norm_num
  have hdiff_le : (∑ e' ∈ Q', gamma G' Δ e' * (w' e') ^ 2 - W ^ 2) / ((Δ : ℝ) ^ 2 * Z) ≤
      (∑ e ∈ Q, gamma G Δ e * (w e) ^ 2 - W ^ 2) / ((Δ : ℝ) ^ 2 * Z) := by
    apply div_le_div_of_nonneg_right (by linarith) hΔ2Z_pos.le
  -- Rearrange `hA` and `hB`:
  have hboundA : W ^ 2 - ∑ e ∈ Q, gamma G Δ e * (w e) ^ 2 ≤
      ((Δ : ℝ) ^ 2 * Z / 2) * ((886634826 / 1000000000 : ℝ) + 9 * η) := by
    have h1 : -(8866348260000000000000 : ℝ) ≤
        (scaleBig : ℝ) * (2 * ((∑ e ∈ Q, gamma G Δ e * (w e) ^ 2 - W ^ 2) / ((Δ : ℝ) ^ 2 * Z))) +
        (90000000000000000000000 : ℝ) * η := by
      have : (scaleBig : ℝ) * (2 * ((∑ e' ∈ Q', gamma G' Δ e' * (w' e') ^ 2 - W ^ 2) / ((Δ : ℝ) ^ 2 * Z))) ≤
          (scaleBig : ℝ) * (2 * ((∑ e ∈ Q, gamma G Δ e * (w e) ^ 2 - W ^ 2) / ((Δ : ℝ) ^ 2 * Z))) :=
        mul_le_mul_of_nonneg_left (by linarith) hscale_pos.le
      linarith
    have hdiv : -(886634826 / 1000000000 : ℝ) ≤
        2 * ((∑ e ∈ Q, gamma G Δ e * (w e) ^ 2 - W ^ 2) / ((Δ : ℝ) ^ 2 * Z)) + 9 * η := by
      unfold scaleBig at h1; push_cast at h1; linarith
    have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ (Δ : ℝ) ^ 2 * Z / 2)
    have hsimp : ((Δ : ℝ) ^ 2 * Z / 2) *
        (2 * ((∑ e ∈ Q, gamma G Δ e * (w e) ^ 2 - W ^ 2) / ((Δ : ℝ) ^ 2 * Z)) + 9 * η) =
        (∑ e ∈ Q, gamma G Δ e * (w e) ^ 2 - W ^ 2) + ((Δ : ℝ) ^ 2 * Z / 2) * (9 * η) := by
      field_simp
    rw [hsimp] at hmul
    linarith
  have hboundB : W ^ 2 - ∑ e ∈ Q, gamma G Δ e * (w e) ^ 2 ≤
      ((Δ : ℝ) ^ 2 * Z / 2) * ((896893636 / 1000000000 : ℝ) + (28 / 5 : ℝ) * η) := by
    have h1 : -(8968936360000000000000 : ℝ) ≤
        (scaleBig : ℝ) * (2 * ((∑ e ∈ Q, gamma G Δ e * (w e) ^ 2 - W ^ 2) / ((Δ : ℝ) ^ 2 * Z))) +
        (56000000000000000000000 : ℝ) * η := by
      have : (scaleBig : ℝ) * (2 * ((∑ e' ∈ Q', gamma G' Δ e' * (w' e') ^ 2 - W ^ 2) / ((Δ : ℝ) ^ 2 * Z))) ≤
          (scaleBig : ℝ) * (2 * ((∑ e ∈ Q, gamma G Δ e * (w e) ^ 2 - W ^ 2) / ((Δ : ℝ) ^ 2 * Z))) :=
        mul_le_mul_of_nonneg_left (by linarith) hscale_pos.le
      linarith
    have hdiv : -(896893636 / 1000000000 : ℝ) ≤
        2 * ((∑ e ∈ Q, gamma G Δ e * (w e) ^ 2 - W ^ 2) / ((Δ : ℝ) ^ 2 * Z)) + (28 / 5 : ℝ) * η := by
      unfold scaleBig at h1; push_cast at h1; linarith
    have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ (Δ : ℝ) ^ 2 * Z / 2)
    have hsimp : ((Δ : ℝ) ^ 2 * Z / 2) *
        (2 * ((∑ e ∈ Q, gamma G Δ e * (w e) ^ 2 - W ^ 2) / ((Δ : ℝ) ^ 2 * Z)) + (28 / 5 : ℝ) * η) =
        (∑ e ∈ Q, gamma G Δ e * (w e) ^ 2 - W ^ 2) + ((Δ : ℝ) ^ 2 * Z / 2) * ((28 / 5 : ℝ) * η) := by
      field_simp
    rw [hsimp] at hmul
    linarith
  have hmin : ((Δ : ℝ) ^ 2 * Z / 2) *
        min ((886634826 / 1000000000 : ℝ) + 9 * η) ((896893636 / 1000000000 : ℝ) + (28 / 5 : ℝ) * η) =
      min (((Δ : ℝ) ^ 2 * Z / 2) * ((886634826 / 1000000000 : ℝ) + 9 * η))
          (((Δ : ℝ) ^ 2 * Z / 2) * ((896893636 / 1000000000 : ℝ) + (28 / 5 : ℝ) * η)) :=
    mul_min_of_nonneg _ _ (by positivity)
  change W ^ 2 - ∑ e ∈ Q, gamma G Δ e * (w e) ^ 2 ≤
      ((Δ : ℝ) ^ 2 * Z / 2) *
        min ((886634826 / 1000000000 : ℝ) + 9 * η) ((896893636 / 1000000000 : ℝ) + (28 / 5 : ℝ) * η)
  rw [hmin]
  exact le_min hboundA hboundB

/-- Universe-polymorphic Theorem 3(a). -/
theorem erdos_nesetril_induced_c5_weighted : InducedC5WeightedStmt.{u} :=
  lift_inducedC5Weighted inducedC5Weighted_type0

/-! ### Section 5.3: From Row Bounds on `C_ef` to Reciprocal Bounds `Φ(Q; c(t)) ≤ 1` -/

lemma C_ef_symm {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e f : Sym2 V) : C_ef G e f = C_ef G f e := by
  unfold C_ef
  congr 1; ext S
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hS, he, hf, hdisj, hdeg⟩
    exact ⟨hS, hf, he, fun y hy hx => hdisj y hx hy, hdeg⟩
  · rintro ⟨hS, hf, he, hdisj, hdeg⟩
    exact ⟨hS, he, hf, fun x hx hy => hdisj x hy hx, hdeg⟩

theorem reciprocal_of_row_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ) (hmax : G.maxDegree ≤ Δ)
    {Q : Finset (Sym2 V)} (hQ : IsStrongClique G Q) {t : ℝ} (ht : 0 ≤ t)
    (hrow : ∀ e ∈ Q, ∑ f ∈ Q, (C_ef G e f : ℝ) ≤ 2 * t * (Δ : ℝ) ^ 3) :
    let c : ℝ := 1 + (1 / 4 : ℝ) *
      min ((886634826 / 1000000000 : ℝ) + 9 * t) ((896893636 / 1000000000 : ℝ) + (28 / 5 : ℝ) * t)
    Phi G Δ Q c ≤ 1 := by
  intro c
  have hc_gt1 : 1 < c := by
    dsimp only [c]
    have h1 : (0 : ℝ) < (886634826 / 1000000000 : ℝ) + 9 * t := by linarith
    have h2 : (0 : ℝ) < (896893636 / 1000000000 : ℝ) + (28 / 5 : ℝ) * t := by linarith
    have hm : (0 : ℝ) < min ((886634826 / 1000000000 : ℝ) + 9 * t) ((896893636 / 1000000000 : ℝ) + (28 / 5 : ℝ) * t) :=
      lt_min h1 h2
    linarith
  by_cases hQ0 : Q = ∅
  · subst hQ0; unfold Phi; simp
  obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hQ0
  let w : Sym2 V → ℝ := fun e => 1 / denomP G Δ c e
  have hw_pos : ∀ e ∈ Q, 0 < w e := fun e _ => div_pos one_pos (denomP_pos hΔ hmax hc_gt1 e)
  have hw_nonneg : ∀ e ∈ Q, 0 ≤ w e := fun e he => (hw_pos e he).le
  have hZ_pos : 0 < ∑ e ∈ Q, (w e) ^ 2 :=
    Finset.sum_pos (fun e he => sq_pos_of_pos (hw_pos e he)) ⟨e₀, he₀⟩
  have hW_pos : 0 < ∑ e ∈ Q, w e :=
    Finset.sum_pos (fun e he => hw_pos e he) ⟨e₀, he₀⟩
  set W : ℝ := ∑ e ∈ Q, w e
  set Z : ℝ := ∑ e ∈ Q, (w e) ^ 2
  set η : ℝ := (∑ e ∈ Q, ∑ f ∈ Q, (C_ef G e f : ℝ) * w e * w f) / (2 * (Δ : ℝ) ^ 3 * Z)
  -- Step 1: `η ≤ t` via `2 w_e w_f ≤ w_e^2 + w_f^2` and symmetry of `C_ef`!
  have heta_le : η ≤ t := by
    have hden_pos : (0 : ℝ) < 2 * (Δ : ℝ) ^ 3 * Z := by positivity
    rw [div_le_iff₀ hden_pos]
    have h2sum : 2 * (∑ e ∈ Q, ∑ f ∈ Q, (C_ef G e f : ℝ) * w e * w f) ≤
        ∑ e ∈ Q, ∑ f ∈ Q, (C_ef G e f : ℝ) * ((w e) ^ 2 + (w f) ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro e _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro f _
      have hsq : 0 ≤ (w e - w f) ^ 2 := sq_nonneg _
      have hC0 : (0 : ℝ) ≤ (C_ef G e f : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hsplit : (∑ e ∈ Q, ∑ f ∈ Q, (C_ef G e f : ℝ) * ((w e) ^ 2 + (w f) ^ 2)) =
        2 * ∑ e ∈ Q, (w e) ^ 2 * ∑ f ∈ Q, (C_ef G e f : ℝ) := by
      have h1 : (∑ e ∈ Q, ∑ f ∈ Q, (C_ef G e f : ℝ) * ((w e) ^ 2 + (w f) ^ 2)) =
          (∑ e ∈ Q, ∑ f ∈ Q, (C_ef G e f : ℝ) * (w e) ^ 2) +
          (∑ e ∈ Q, ∑ f ∈ Q, (C_ef G e f : ℝ) * (w f) ^ 2) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
      have h2 : (∑ e ∈ Q, ∑ f ∈ Q, (C_ef G e f : ℝ) * (w f) ^ 2) =
          ∑ e ∈ Q, ∑ f ∈ Q, (C_ef G e f : ℝ) * (w e) ^ 2 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro e _
        apply Finset.sum_congr rfl; intro f _
        rw [C_ef_symm]
      rw [h1, h2, ← two_mul]
      congr 1
      apply Finset.sum_congr rfl; intro e _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro f _; ring
    have hrow_apply : (∑ e ∈ Q, (w e) ^ 2 * ∑ f ∈ Q, (C_ef G e f : ℝ)) ≤
        ∑ e ∈ Q, (w e) ^ 2 * (2 * t * (Δ : ℝ) ^ 3) :=
      Finset.sum_le_sum (fun e he => mul_le_mul_of_nonneg_left (hrow e he) (sq_nonneg _))
    rw [← Finset.sum_mul] at hrow_apply
    linarith
  -- Step 2: Apply Theorem 3(a) at `w`:
  have h3a : W ^ 2 - ∑ e ∈ Q, gamma G Δ e * (w e) ^ 2 ≤
      ((Δ : ℝ) ^ 2 * Z / 2) *
        min ((886634826 / 1000000000 : ℝ) + 9 * η) ((896893636 / 1000000000 : ℝ) + (28 / 5 : ℝ) * η) :=
    erdos_nesetril_induced_c5_weighted G Δ hΔ hmax Q hQ.1 hQ.2 w hw_nonneg hZ_pos
  have hmin_mono :
      min ((886634826 / 1000000000 : ℝ) + 9 * η) ((896893636 / 1000000000 : ℝ) + (28 / 5 : ℝ) * η) ≤
      min ((886634826 / 1000000000 : ℝ) + 9 * t) ((896893636 / 1000000000 : ℝ) + (28 / 5 : ℝ) * t) :=
    min_le_min (by linarith) (by linarith)
  have hW2_le : W ^ 2 ≤ ∑ e ∈ Q, gamma G Δ e * (w e) ^ 2 + 2 * (c - 1) * (Δ : ℝ) ^ 2 * Z := by
    have hstep : ((Δ : ℝ) ^ 2 * Z / 2) *
        min ((886634826 / 1000000000 : ℝ) + 9 * η) ((896893636 / 1000000000 : ℝ) + (28 / 5 : ℝ) * η) ≤
        ((Δ : ℝ) ^ 2 * Z / 2) *
        min ((886634826 / 1000000000 : ℝ) + 9 * t) ((896893636 / 1000000000 : ℝ) + (28 / 5 : ℝ) * t) :=
      mul_le_mul_of_nonneg_left hmin_mono (by positivity)
    have hcoeff : ((Δ : ℝ) ^ 2 * Z / 2) *
        min ((886634826 / 1000000000 : ℝ) + 9 * t) ((896893636 / 1000000000 : ℝ) + (28 / 5 : ℝ) * t) =
        2 * (c - 1) * (Δ : ℝ) ^ 2 * Z := by
      dsimp only [c]; ring
    linarith [h3a, hstep, hcoeff]
  have hrhs_eq_W : ∑ e ∈ Q, gamma G Δ e * (w e) ^ 2 + 2 * (c - 1) * (Δ : ℝ) ^ 2 * Z = W := by
    calc ∑ e ∈ Q, gamma G Δ e * (w e) ^ 2 + 2 * (c - 1) * (Δ : ℝ) ^ 2 * Z
        = ∑ e ∈ Q, (gamma G Δ e + 2 * (c - 1) * (Δ : ℝ) ^ 2) * (w e) ^ 2 := by
          dsimp only [Z]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro e _; ring
      _ = ∑ e ∈ Q, denomP G Δ c e * (w e) ^ 2 := by
          apply Finset.sum_congr rfl; intro e _
          unfold gamma denomP; ring
      _ = W := by
          dsimp only [W, w]
          apply Finset.sum_congr rfl; intro e _
          have hp := (denomP_pos hΔ hmax hc_gt1 e).ne'
          field_simp
  rw [hrhs_eq_W] at hW2_le
  -- `W^2 ≤ W` with `W > 0` implies `Phi = W ≤ 1`!
  change W ≤ 1
  nlinarith

/-! ### Theorem 3(b), Part 1: Induced-`C₅`-Free Reciprocal & Cardinality Bound -/

theorem erdos_nesetril_induced_c5_free : InducedC5FreeReciprocalStmt.{u} := by
  intro V _ _ G _ Δ hΔ hmax hnoC5 Q hQsub hQlink
  have hQ : IsStrongClique G Q := ⟨hQsub, hQlink⟩
  have hCef0 : ∀ e f, C_ef G e f = 0 := by
    intro e f
    unfold C_ef
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS ⟨_, _, _, hdeg2⟩
    exact hnoC5 S hS hdeg2
  have hrow : ∀ e ∈ Q, ∑ f ∈ Q, (C_ef G e f : ℝ) ≤ 2 * (0 : ℝ) * (Δ : ℝ) ^ 3 := by
    intro e _; simp [hCef0]
  have hPhi := reciprocal_of_row_bound hΔ hmax hQ (le_refl 0) hrow
  have hc0 : (1 + (1 / 4 : ℝ) *
      min ((886634826 / 1000000000 : ℝ) + 9 * 0) ((896893636 / 1000000000 : ℝ) + (28 / 5 : ℝ) * 0)) =
      (12216587065 / 10000000000 : ℝ) := by norm_num
  rw [hc0] at hPhi
  refine ⟨hPhi, ?_⟩
  have hcard_r := card_le_of_Phi_le_one hΔ hmax (by norm_num : (1 : ℝ) < 12216587065 / 10000000000) hQ hPhi
  have hcard_nat : Q.card * 10000000000 ≤ 12216587065 * Δ ^ 2 := by
    have h1 : (Q.card : ℝ) * 10000000000 ≤ 12216587065 * (Δ : ℝ) ^ 2 := by linarith
    exact_mod_cast h1
  exact (Nat.le_div_iff_mul_le (by decide)).mpr hcard_nat

/-! ### Theorem 3(b), Part 2: Sparse Edge-Cover `R` Meeting Every Induced `C₅` -/

/-- Six-slot counting lemma (Section 5.4): if `R` meets every induced `C₅` and has max degree `≤ r`,
then for every `e ∈ Q ⊆ E(G) \ R`, `∑ f ∈ Q, C_ef G e f ≤ 6 * r * Δ ^ 2`. -/
lemma cover_row_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ r : ℕ} (hmax : G.maxDegree ≤ Δ)
    {R : Finset (Sym2 V)} (_hRsub : R ⊆ G.edgeFinset)
    (hRdeg : ∀ v : V, (R.filter (fun e => v ∈ e)).card ≤ r)
    (hRhit : ∀ S ∈ (Finset.univ : Finset V).powersetCard 5,
      (∀ u ∈ S, (S.filter (fun v => G.Adj u v)).card = 2) → ∃ e ∈ R, ∀ x ∈ e, x ∈ S)
    {Q : Finset (Sym2 V)} (hQsub : Q ⊆ G.edgeFinset \ R)
    {e : Sym2 V} (heQ : e ∈ Q) :
    ∑ f ∈ Q, C_ef G e f ≤ 6 * r * Δ ^ 2 := by
  have hQG : Q ⊆ G.edgeFinset := fun x hx => (Finset.mem_sdiff.mp (hQsub hx)).1
  have hQdisjR : ∀ x ∈ Q, x ∉ R := fun x hx => (Finset.mem_sdiff.mp (hQsub hx)).2
  -- Reuse the exact induced-`C₅` characterization from `X_pentagon` with `w = 1` on `Q`!
  -- Actually even simpler: bound `∑ f ∈ Q, C_ef G e f` by the cardinality of
  -- `GoodE := {ψ : Fin 5 → V | IsInducedMap G 5 236 ψ ∧ s(ψ 0, ψ 3) = e ∧ s(ψ 1, ψ 2) ∈ Q}`!
  let GoodE : Finset (Fin 5 → V) :=
    Finset.univ.filter (fun ψ => IsInducedMap G 5 236 ψ ∧ s(ψ 0, ψ 3) = e ∧ s(ψ 1, ψ 2) ∈ Q)
  have hsum_le_GoodE : ∑ f ∈ Q, C_ef G e f ≤ GoodE.card := by
    -- Reuse `X_pentagon` with weight `w_e(x) = if x = e then 1 else 0`? Wait: `X_pentagon` uses symmetric `w(e) w(f)`,
    -- so instead prove directly `∑ f ∈ Q, C_ef G e f ≤ GoodE.card` via the SAME `GoodPsi` injection!
    -- Even better: `X_pentagon` at `w := fun x => if x ∈ Q then 1 else 0` already gives the total,
    -- whereas for a SINGLE fixed `e ∈ Q`, we can extract the exact surjection from `GoodE` onto
    -- `Q.sigma (fun f => GoodS e f)`!
    let GoodS (f : Sym2 V) : Finset (Finset V) :=
      (Finset.univ : Finset V).powersetCard 5 |>.filter (fun S =>
        (∀ x ∈ e, x ∈ S) ∧ (∀ y ∈ f, y ∈ S) ∧ (∀ x ∈ e, x ∉ f) ∧
        (∀ u ∈ S, (S.filter (fun v => G.Adj u v)).card = 2))
    have hcard_sigma : ∑ f ∈ Q, C_ef G e f = (Q.sigma GoodS).card := by
      rw [Finset.card_sigma]; rfl
    rw [hcard_sigma]
    -- Show `Finset.card (Q.sigma GoodS) ≤ GoodE.card` by showing `GoodE` maps surjectively onto `Q.sigma GoodS`!
    -- Wait: `ψ ↦ ⟨s(ψ 1, ψ 2), Finset.univ.image ψ⟩` maps `GoodE` onto `Q.sigma GoodS`!
    let proj : (Fin 5 → V) → Σ _ : Sym2 V, Finset V := fun ψ => ⟨s(ψ 1, ψ 2), Finset.univ.image ψ⟩
    suffices hsub : Q.sigma GoodS ⊆ GoodE.image proj by
      exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
    intro ⟨f, S⟩ ht
    rw [Finset.mem_sigma] at ht
    rcases ht with ⟨hfQ, hS⟩
    -- Apply `X_pentagon` to the 2-element set `{e, f}`? Even shorter: `X_pentagon` with `w` supported on `{e, f}`?
    -- NO, just directly call `X_pentagon` on `Q₀ = {e, f}` with `w x = if x = e then 1 else if x = f then 2 else 0`?
    -- Wait: `w` only needs `Xsum G w 5 236 3 2 = ∑ a ∈ Q, ∑ b ∈ Q, C_ef a b * w a * w b`!
    -- Even simpler: by `X_pentagon` on `G`, `Q₀ := {e, f}`, since `C_ef G e f ≥ 1` (witnessed by `S`),
    -- Wait: we need the SPECIFIC `S`! So extract the 35-line `S`-to-`ψ` construction directly via a helper or `by`!
    -- Actually, look: we can take `e = s(u, v)` and `f = s(x, y)` and repeat the exact 4-case `omega`!
    rw [Finset.mem_image]
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    rcases hS with ⟨⟨_, hScard⟩, heS, hfS, hdisj, hdeg2⟩
    induction e using Sym2.ind with | _ u v =>
    induction f using Sym2.ind with | _ x y =>
    have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp (hQG heQ)
    have hxy : G.Adj x y := SimpleGraph.mem_edgeFinset.mp (hQG hfQ)
    have huS : u ∈ S := heS u (Sym2.mem_mk_left _ _)
    have hvS : v ∈ S := heS v (Sym2.mem_mk_right _ _)
    have hxS : x ∈ S := hfS x (Sym2.mem_mk_left _ _)
    have hyS : y ∈ S := hfS y (Sym2.mem_mk_right _ _)
    have huv_ne : u ≠ v := huv.ne
    have hxy_ne : x ≠ y := hxy.ne
    have hux_ne : u ≠ x := fun h => hdisj u (Sym2.mem_mk_left _ _) (h ▸ Sym2.mem_mk_left _ _)
    have huy_ne : u ≠ y := fun h => hdisj u (Sym2.mem_mk_left _ _) (h ▸ Sym2.mem_mk_right _ _)
    have hvx_ne : v ≠ x := fun h => hdisj v (Sym2.mem_mk_right _ _) (h ▸ Sym2.mem_mk_left _ _)
    have hvy_ne : v ≠ y := fun h => hdisj v (Sym2.mem_mk_right _ _) (h ▸ Sym2.mem_mk_right _ _)
    let Four : Finset V := {u, v, x, y}
    have hFour_sub : Four ⊆ S := by
      intro w hw; simp only [Four, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption
    have hFour_card : Four.card = 4 := by
      dsimp only [Four]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [huv_ne, hxy_ne, hux_ne, huy_ne, hvx_ne, hvy_ne]
    have hdiff_card : (S \ Four).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hFour_sub, hScard, hFour_card]
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hz_mem : z ∈ S \ Four := hz_eq ▸ Finset.mem_singleton_self z
    have hzS : z ∈ S := (Finset.mem_sdiff.mp hz_mem).1
    have hzNotFour : z ∉ Four := (Finset.mem_sdiff.mp hz_mem).2
    have hzu : z ≠ u := fun h => hzNotFour (by simp [Four, h])
    have hzv : z ≠ v := fun h => hzNotFour (by simp [Four, h])
    have hzx : z ≠ x := fun h => hzNotFour (by simp [Four, h])
    have hzy : z ≠ y := fun h => hzNotFour (by simp [Four, h])
    have hS_eq : S = {u, v, x, y, z} := by
      ext w; constructor
      · intro hw
        by_cases h4 : w ∈ Four
        · simp only [Four, Finset.mem_insert, Finset.mem_singleton] at h4 ⊢; tauto
        · have : w ∈ S \ Four := Finset.mem_sdiff.mpr ⟨hw, h4⟩
          rw [hz_eq, Finset.mem_singleton] at this; simp [this]
      · intro hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hnbr_sum : ∀ w ∈ S,
        (if G.Adj w u then 1 else 0) + (if G.Adj w v then 1 else 0) +
        (if G.Adj w x then 1 else 0) + (if G.Adj w y then 1 else 0) +
        (if G.Adj w z then 1 else 0) = 2 := by
      intro w hw
      have hcard := hdeg2 w hw
      rw [hS_eq, Finset.card_filter] at hcard
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
          Finset.sum_singleton] at hcard
      · omega
      · simp [hzy.symm]
      · simp [hxy_ne, hzx.symm]
      · simp [hvx_ne, hvy_ne, hzv.symm]
      · simp [huv_ne, hux_ne, huy_ne, hzu.symm]
    have hdu := hnbr_sum u huS; have hdv := hnbr_sum v hvS
    have hdx := hnbr_sum x hxS; have hdy := hnbr_sum y hyS; have hdz := hnbr_sum z hzS
    have hdu' : (if G.Adj u x then 1 else 0) + (if G.Adj u y then 1 else 0) + (if G.Adj u z then 1 else 0) = 1 := by
      simp only [SimpleGraph.irrefl, huv, ↓reduceIte] at hdu; omega
    have hdv' : (if G.Adj v x then 1 else 0) + (if G.Adj v y then 1 else 0) + (if G.Adj v z then 1 else 0) = 1 := by
      simp only [SimpleGraph.irrefl, huv.symm, ↓reduceIte] at hdv; omega
    have hdx' : (if G.Adj u x then 1 else 0) + (if G.Adj v x then 1 else 0) + (if G.Adj x z then 1 else 0) = 1 := by
      have h1 : G.Adj x u ↔ G.Adj u x := G.adj_comm x u
      have h2 : G.Adj x v ↔ G.Adj v x := G.adj_comm x v
      simp only [SimpleGraph.irrefl, hxy, h1, h2, ↓reduceIte] at hdx; omega
    have hdy' : (if G.Adj u y then 1 else 0) + (if G.Adj v y then 1 else 0) + (if G.Adj y z then 1 else 0) = 1 := by
      have h1 : G.Adj y u ↔ G.Adj u y := G.adj_comm y u
      have h2 : G.Adj y v ↔ G.Adj v y := G.adj_comm y v
      simp only [SimpleGraph.irrefl, hxy.symm, h1, h2, ↓reduceIte] at hdy; omega
    have hdz' : (if G.Adj u z then 1 else 0) + (if G.Adj v z then 1 else 0) +
        (if G.Adj x z then 1 else 0) + (if G.Adj y z then 1 else 0) = 2 := by
      have h1 : G.Adj z u ↔ G.Adj u z := G.adj_comm z u
      have h2 : G.Adj z v ↔ G.Adj v z := G.adj_comm z v
      have h3 : G.Adj z x ↔ G.Adj x z := G.adj_comm z x
      have h4 : G.Adj z y ↔ G.Adj y z := G.adj_comm z y
      simp only [SimpleGraph.irrefl, h1, h2, h3, h4, ↓reduceIte] at hdz; omega
    have hbuild : ∀ (p0 p3 p1 p2 : V),
        s(p0, p3) = s(u, v) → s(p1, p2) = s(x, y) →
        G.Adj p0 p3 → G.Adj p3 p2 → G.Adj p2 p1 → G.Adj p1 z → G.Adj z p0 →
        ¬ G.Adj p0 p1 → ¬ G.Adj p0 p2 → ¬ G.Adj p1 p3 → ¬ G.Adj p2 z → ¬ G.Adj p3 z →
        ∃ ψ ∈ GoodE, proj ψ = ⟨s(x, y), S⟩ := by
      intro p0 p3 p1 p2 he1 he2 h03 h32 h21 h1z hz0 n01 n02 n13 n2z n3z
      let ψ : Fin 5 → V := ![p0, p1, p2, p3, z]
      have him : IsInducedMap G 5 236 ψ := by
        intro a b
        fin_cases a <;> fin_cases b <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ψ,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
          first
            | exact iff_of_false (G.loopless.irrefl _) (by decide)
            | exact iff_of_true h03 (by decide)
            | exact iff_of_true h03.symm (by decide)
            | exact iff_of_true h32 (by decide)
            | exact iff_of_true h32.symm (by decide)
            | exact iff_of_true h21 (by decide)
            | exact iff_of_true h21.symm (by decide)
            | exact iff_of_true h1z (by decide)
            | exact iff_of_true h1z.symm (by decide)
            | exact iff_of_true hz0 (by decide)
            | exact iff_of_true hz0.symm (by decide)
            | exact iff_of_false n01 (by decide)
            | exact iff_of_false (fun h => n01 h.symm) (by decide)
            | exact iff_of_false n02 (by decide)
            | exact iff_of_false (fun h => n02 h.symm) (by decide)
            | exact iff_of_false n13 (by decide)
            | exact iff_of_false (fun h => n13 h.symm) (by decide)
            | exact iff_of_false n2z (by decide)
            | exact iff_of_false (fun h => n2z h.symm) (by decide)
            | exact iff_of_false n3z (by decide)
            | exact iff_of_false (fun h => n3z h.symm) (by decide)
      have hmem : ψ ∈ GoodE := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, him, ?_, ?_⟩
        · simpa [ψ] using he1
        · simpa [ψ, he2] using hfQ
      have himg : Finset.univ.image ψ = S := by
        rw [hS_eq]; ext w
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        have he1' := Sym2.eq_iff.mp he1; have he2' := Sym2.eq_iff.mp he2
        constructor
        · rintro ⟨i, rfl⟩
          fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ψ,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          · rcases he1' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          · rcases he2' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          · rcases he2' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          · rcases he1' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          · simp
        · rintro (rfl | rfl | rfl | rfl | rfl)
          · rcases he1' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact ⟨0, rfl⟩; exact ⟨3, rfl⟩]
          · rcases he1' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact ⟨3, rfl⟩; exact ⟨0, rfl⟩]
          · rcases he2' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]
          · rcases he2' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact ⟨2, rfl⟩; exact ⟨1, rfl⟩]
          · exact ⟨4, rfl⟩
      refine ⟨ψ, hmem, ?_⟩
      apply Sigma.ext
      · simpa [proj, ψ] using he2
      · exact heq_of_eq himg
    have hite_eq1 : ∀ {P : Prop} [Decidable P], (if P then (1 : ℕ) else 0) = 1 → P := by
      intro P _ h; by_contra hnp; simp [hnp] at h
    have hite_eq0 : ∀ {P : Prop} [Decidable P], (if P then (1 : ℕ) else 0) = 0 → ¬ P := by
      intro P _ h hp; simp [hp] at h
    have hite_le1 : ∀ (P : Prop) [Decidable P], (if P then (1 : ℕ) else 0) ≤ 1 := by
      intro P _; split_ifs <;> omega
    have h1 := hite_le1 (G.Adj u x); have h2 := hite_le1 (G.Adj u y); have h3 := hite_le1 (G.Adj u z)
    have h4 := hite_le1 (G.Adj v x); have h5 := hite_le1 (G.Adj v y); have h6 := hite_le1 (G.Adj v z)
    have h7 := hite_le1 (G.Adj x z); have h8 := hite_le1 (G.Adj y z)
    by_cases huz : G.Adj u z <;> by_cases hvz : G.Adj v z <;>
      simp only [huz, hvz, ↓reduceIte] at hdu' hdv' hdz' h3 h6
    · omega
    · by_cases hxz : G.Adj x z <;> simp only [hxz, ↓reduceIte] at hdx' hdz' h7
      · exact hbuild u v x y rfl rfl huv (hite_eq1 (by omega)) hxy.symm hxz huz.symm
          (hite_eq0 (by omega)) (hite_eq0 (by omega)) (fun h => hite_eq0 (by omega) h.symm)
          (hite_eq0 (by omega)) hvz
      · exact hbuild u v y x rfl (Sym2.eq_swap) huv (hite_eq1 (by omega)) hxy (hite_eq1 (by omega)) huz.symm
          (hite_eq0 (by omega)) (hite_eq0 (by omega)) (fun h => hite_eq0 (by omega) h.symm)
          hxz hvz
    · by_cases hxz : G.Adj x z <;> simp only [hxz, ↓reduceIte] at hdx' hdz' h7
      · exact hbuild v u x y (Sym2.eq_swap) rfl huv.symm (hite_eq1 (by omega)) hxy.symm hxz hvz.symm
          (hite_eq0 (by omega)) (hite_eq0 (by omega)) (fun h => hite_eq0 (by omega) h.symm)
          (hite_eq0 (by omega)) huz
      · exact hbuild v u y x (Sym2.eq_swap) (Sym2.eq_swap) huv.symm (hite_eq1 (by omega)) hxy (hite_eq1 (by omega)) hvz.symm
          (hite_eq0 (by omega)) (hite_eq0 (by omega)) (fun h => hite_eq0 (by omega) h.symm)
          hxz huz
    · omega
  -- Step 2: Every `ψ ∈ GoodE` has one of `s(ψ 3, ψ 2)`, `s(ψ 1, ψ 4)`, `s(ψ 4, ψ 0)` in `R`!
  have hGoodE_R : ∀ ψ ∈ GoodE, s(ψ 3, ψ 2) ∈ R ∨ s(ψ 1, ψ 4) ∈ R ∨ s(ψ 4, ψ 0) ∈ R := by
    intro ψ hψ
    rw [Finset.mem_filter] at hψ
    rcases hψ with ⟨_, him, he03, h12Q⟩
    have h236_sep : ∀ i j : Fin 5, i ≠ j → ∃ k : Fin 5, hasEdge 236 i.1 k.1 ≠ hasEdge 236 j.1 k.1 := by decide
    have h236_deg : ∀ i : Fin 5, (Finset.univ.filter (fun j : Fin 5 => hasEdge 236 i.1 j.1 = true)).card = 2 := by decide
    have hinj : Function.Injective ψ := by
      intro i j hij; by_contra hne
      rcases h236_sep i j hne with ⟨k, hk⟩
      have h1 := him i k; have h2 := him j k; rw [hij] at h1
      exact hk (Bool.eq_iff_iff.mpr (h1.symm.trans h2))
    let S : Finset V := Finset.univ.image ψ
    have hS5 : S ∈ (Finset.univ : Finset V).powersetCard 5 :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ hinj]; decide⟩
    have hSdeg : ∀ u ∈ S, (S.filter (fun v => G.Adj u v)).card = 2 := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      have hfilt : (S.filter (fun v => G.Adj (ψ i) v)) =
          (Finset.univ.filter (fun j : Fin 5 => hasEdge 236 i.1 j.1 = true)).image ψ := by
        ext v; simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨j, rfl⟩, hadj⟩; exact ⟨j, (him i j).mp hadj, rfl⟩
        · rintro ⟨j, he, rfl⟩; exact ⟨⟨j, rfl⟩, (him i j).mpr he⟩
      rw [hfilt, Finset.card_image_of_injective _ hinj, h236_deg i]
    obtain ⟨fR, hfR, hfRS⟩ := hRhit S hS5 hSdeg
    induction fR using Sym2.ind with | _ a b =>
    have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp (_hRsub hfR)
    rcases Finset.mem_image.mp (hfRS a (Sym2.mem_mk_left _ _)) with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp (hfRS b (Sym2.mem_mk_right _ _)) with ⟨j, _, rfl⟩
    have hij := (him i j).mp hab
    have hnot03 : s(ψ 0, ψ 3) ∉ R := he03 ▸ hQdisjR e heQ
    have hnot12 : s(ψ 1, ψ 2) ∉ R := hQdisjR _ h12Q
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij hfR
    all_goals first
      | exact absurd hij (by decide)
      | exact absurd hfR hnot03
      | (rw [Sym2.eq_swap] at hfR; exact absurd hfR hnot03)
      | exact absurd hfR hnot12
      | (rw [Sym2.eq_swap] at hfR; exact absurd hfR hnot12)
      | exact Or.inl hfR
      | (rw [Sym2.eq_swap] at hfR; exact Or.inl hfR)
      | exact Or.inr (Or.inl hfR)
      | (rw [Sym2.eq_swap] at hfR; exact Or.inr (Or.inl hfR))
      | exact Or.inr (Or.inr hfR)
      | (rw [Sym2.eq_swap] at hfR; exact Or.inr (Or.inr hfR))
  -- Step 3: Bound each of the 3 sub-cases by `2 * r * Δ ^ 2`!
  -- Helper: number of `R`-neighbors of any vertex `w` is `≤ r`:
  have hRnbr_le : ∀ w : V, (Finset.univ.filter (fun x : V => s(w, x) ∈ R)).card ≤ r := by
    intro w
    have hle : (Finset.univ.filter (fun x : V => s(w, x) ∈ R)).card ≤ (R.filter (fun f => w ∈ f)).card := by
      refine Finset.card_le_card_of_injOn (fun x => s(w, x)) ?_ ?_
      · intro x hx
        rw [Finset.mem_coe, Finset.mem_filter] at hx
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨hx.2, Sym2.mem_mk_left _ _⟩
      · intro x hx y hy heq
        simp only [Sym2.eq_iff] at heq
        rcases heq with ⟨_, hxy⟩ | ⟨hwx, hwy⟩
        · exact hxy
        · exact hwy.trans hwx
    exact le_trans hle (hRdeg w)
  have hGnbr_le : ∀ w : V, (Finset.univ.filter (fun x : V => G.Adj w x)).card ≤ Δ := by
    intro w
    have hcard : (Finset.univ.filter (fun x : V => G.Adj w x)).card = G.degree w := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext x; simp [SimpleGraph.mem_neighborFinset]
    rw [hcard]; exact le_trans (G.degree_le_maxDegree w) hmax
  -- General 3-step chain counting bound on `(Fin 5 → V)` with `s(ψ 0, ψ 3) = e`:
  have hcard_e_orient : (Finset.univ.filter (fun p : V × V => s(p.1, p.2) = e)).card ≤ 2 := by
    induction e using Sym2.ind with | _ u v =>
    have hsub : Finset.univ.filter (fun p : V × V => s(p.1, p.2) = s(u, v)) ⊆ {(u, v), (v, u)} := by
      intro ⟨a, b⟩ h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff] at h
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; exact h
    exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
  have hcount_chain : ∀ (P1 : V → V → Prop) [DecidableRel P1] (B1 : ℕ)
      (P2 : V → V → V → V → Prop) [∀ a b c, DecidablePred (P2 a b c)] (B2 : ℕ)
      (P3 : V → V → V → V → V → Prop) [∀ a b c d, DecidablePred (P3 a b c d)] (B3 : ℕ),
      (∀ (u _v : V), (Finset.univ.filter (fun x => P1 u x)).card ≤ B1) →
      (∀ u v x, (Finset.univ.filter (fun y => P2 u v x y)).card ≤ B2) →
      (∀ u v x y, (Finset.univ.filter (fun z => P3 u v x y z)).card ≤ B3) →
      (Finset.univ.filter (fun q : (V × V) × V × V × V =>
        s(q.1.1, q.1.2) = e ∧ P1 q.1.1 q.2.1 ∧ P2 q.1.1 q.1.2 q.2.1 q.2.2.1 ∧
        P3 q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)).card ≤ 2 * B1 * B2 * B3 := by
    -- Actually simpler: `Finset.card_filter` nested sums!
    intro P1 _ B1 P2 _ B2 P3 _ B3 h1 h2 h3
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have hstep1 : ∀ p : V × V,
        (∑ q : V × V × V, if s(p.1, p.2) = e ∧ P1 p.1 q.1 ∧ P2 p.1 p.2 q.1 q.2.1 ∧ P3 p.1 p.2 q.1 q.2.1 q.2.2 then 1 else 0) ≤
        if s(p.1, p.2) = e then B1 * B2 * B3 else 0 := by
      intro p
      by_cases hpe : s(p.1, p.2) = e
      · simp only [hpe, true_and, ↓reduceIte]
        rw [Fintype.sum_prod_type]
        calc ∑ x : V, ∑ yz : V × V, (if P1 p.1 x ∧ P2 p.1 p.2 x yz.1 ∧ P3 p.1 p.2 x yz.1 yz.2 then 1 else 0)
            ≤ ∑ x : V, if P1 p.1 x then B2 * B3 else 0 := by
              apply Finset.sum_le_sum; intro x _
              by_cases hx : P1 p.1 x
              · simp only [hx, true_and, ↓reduceIte]
                rw [Fintype.sum_prod_type]
                calc ∑ y : V, ∑ z : V, (if P2 p.1 p.2 x y ∧ P3 p.1 p.2 x y z then 1 else 0)
                    ≤ ∑ y : V, if P2 p.1 p.2 x y then B3 else 0 := by
                      apply Finset.sum_le_sum; intro y _
                      by_cases hy : P2 p.1 p.2 x y
                      · simp only [hy, true_and, ↓reduceIte, ← Finset.card_filter]; exact h3 p.1 p.2 x y
                      · simp [hy]
                  _ = (Finset.univ.filter (fun y => P2 p.1 p.2 x y)).card * B3 := by
                      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
                  _ ≤ B2 * B3 := Nat.mul_le_mul_right B3 (h2 p.1 p.2 x)
              · simp [hx]
          _ = (Finset.univ.filter (fun x => P1 p.1 x)).card * (B2 * B3) := by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
          _ ≤ B1 * (B2 * B3) := Nat.mul_le_mul_right _ (h1 p.1 p.2)
          _ = B1 * B2 * B3 := (Nat.mul_assoc _ _ _).symm
      · simp [hpe]
    calc ∑ p : V × V, ∑ q : V × V × V, (if s(p.1, p.2) = e ∧ P1 p.1 q.1 ∧ P2 p.1 p.2 q.1 q.2.1 ∧ P3 p.1 p.2 q.1 q.2.1 q.2.2 then 1 else 0)
        ≤ ∑ p : V × V, if s(p.1, p.2) = e then B1 * B2 * B3 else 0 := Finset.sum_le_sum (fun p _ => hstep1 p)
      _ = (Finset.univ.filter (fun p : V × V => s(p.1, p.2) = e)).card * (B1 * B2 * B3) := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * (B1 * B2 * B3) := Nat.mul_le_mul_right _ hcard_e_orient
      _ = 2 * B1 * B2 * B3 := by ring
  -- Split `GoodE` into the 3 cases (`C1: s(ψ 3, ψ 2) ∈ R`, `C2: s(ψ 1, ψ 4) ∈ R`, `C3: s(ψ 4, ψ 0) ∈ R`):
  let C1 := GoodE.filter (fun ψ => s(ψ 3, ψ 2) ∈ R)
  let C2 := GoodE.filter (fun ψ => s(ψ 1, ψ 4) ∈ R)
  let C3 := GoodE.filter (fun ψ => s(ψ 4, ψ 0) ∈ R)
  have hGoodE_sub : GoodE ⊆ C1 ∪ (C2 ∪ C3) := by
    intro ψ hψ
    simp only [C1, C2, C3, Finset.mem_union, Finset.mem_filter]
    rcases hGoodE_R ψ hψ with h | h | h
    · exact Or.inl ⟨hψ, h⟩
    · exact Or.inr (Or.inl ⟨hψ, h⟩)
    · exact Or.inr (Or.inr ⟨hψ, h⟩)
  have hC1 : C1.card ≤ 2 * r * Δ ^ 2 := by
    -- Inject `ψ ↦ ((ψ 3, ψ 0), (ψ 2, ψ 1, ψ 4))`: `s(ψ 3, ψ 0) = e`, `s(ψ 3, ψ 2) ∈ R`, `ψ 2 ~ ψ 1`, `ψ 0 ~ ψ 4`!
    let T1 := Finset.univ.filter (fun q : (V × V) × V × V × V =>
      s(q.1.1, q.1.2) = e ∧ s(q.1.1, q.2.1) ∈ R ∧ G.Adj q.2.1 q.2.2.1 ∧ G.Adj q.1.2 q.2.2.2)
    have hinj : C1.card ≤ T1.card := by
      refine Finset.card_le_card_of_injOn (fun ψ => ((ψ 3, ψ 0), (ψ 2, ψ 1, ψ 4))) ?_ ?_
      · intro ψ hψ
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hψ
        rcases hψ with ⟨⟨_, him, he03, _⟩, hR32⟩
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Sym2.eq_swap.trans he03, hR32,
          (him 2 1).mpr (by decide), (him 0 4).mpr (by decide)⟩
      · intro ψ₁ _ ψ₂ _ heq
        simp only [Prod.mk.injEq] at heq
        ext i; fin_cases i <;> simp [heq]
    have hT1 : T1.card ≤ 2 * r * Δ * Δ :=
      hcount_chain (fun u x => s(u, x) ∈ R) r (fun _ _ x y => G.Adj x y) Δ (fun _ v _ _ z => G.Adj v z) Δ
        (fun u _ => hRnbr_le u) (fun _ _ x => hGnbr_le x) (fun _ v _ _ => hGnbr_le v)
    calc C1.card ≤ T1.card := hinj
      _ ≤ 2 * r * Δ * Δ := hT1
      _ = 2 * r * Δ ^ 2 := by ring
  have hC2 : C2.card ≤ 2 * r * Δ ^ 2 := by
    -- Inject `ψ ↦ ((ψ 0, ψ 3), (ψ 4, ψ 1, ψ 2))`: `s(ψ 0, ψ 3) = e`, `ψ 0 ~ ψ 4`, `s(ψ 4, ψ 1) ∈ R`, `ψ 3 ~ ψ 2`!
    let T2 := Finset.univ.filter (fun q : (V × V) × V × V × V =>
      s(q.1.1, q.1.2) = e ∧ G.Adj q.1.1 q.2.1 ∧ s(q.2.1, q.2.2.1) ∈ R ∧ G.Adj q.1.2 q.2.2.2)
    have hinj : C2.card ≤ T2.card := by
      refine Finset.card_le_card_of_injOn (fun ψ => ((ψ 0, ψ 3), (ψ 4, ψ 1, ψ 2))) ?_ ?_
      · intro ψ hψ
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hψ
        rcases hψ with ⟨⟨_, him, he03, _⟩, hR14⟩
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, he03, (him 0 4).mpr (by decide),
          by rwa [Sym2.eq_swap], (him 3 2).mpr (by decide)⟩
      · intro ψ₁ _ ψ₂ _ heq
        simp only [Prod.mk.injEq] at heq
        ext i; fin_cases i <;> simp [heq]
    have hT2 : T2.card ≤ 2 * Δ * r * Δ :=
      hcount_chain (fun u x => G.Adj u x) Δ (fun _ _ x y => s(x, y) ∈ R) r (fun _ v _ _ z => G.Adj v z) Δ
        (fun u _ => hGnbr_le u) (fun _ _ x => hRnbr_le x) (fun _ v _ _ => hGnbr_le v)
    calc C2.card ≤ T2.card := hinj
      _ ≤ 2 * Δ * r * Δ := hT2
      _ = 2 * r * Δ ^ 2 := by ring
  have hC3 : C3.card ≤ 2 * r * Δ ^ 2 := by
    -- Inject `ψ ↦ ((ψ 0, ψ 3), (ψ 4, ψ 1, ψ 2))`: `s(ψ 0, ψ 3) = e`, `s(ψ 0, ψ 4) ∈ R`, `ψ 4 ~ ψ 1`, `ψ 3 ~ ψ 2`!
    let T3 := Finset.univ.filter (fun q : (V × V) × V × V × V =>
      s(q.1.1, q.1.2) = e ∧ s(q.1.1, q.2.1) ∈ R ∧ G.Adj q.2.1 q.2.2.1 ∧ G.Adj q.1.2 q.2.2.2)
    have hinj : C3.card ≤ T3.card := by
      refine Finset.card_le_card_of_injOn (fun ψ => ((ψ 0, ψ 3), (ψ 4, ψ 1, ψ 2))) ?_ ?_
      · intro ψ hψ
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hψ
        rcases hψ with ⟨⟨_, him, he03, _⟩, hR40⟩
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, he03, by rwa [Sym2.eq_swap],
          (him 4 1).mpr (by decide), (him 3 2).mpr (by decide)⟩
      · intro ψ₁ _ ψ₂ _ heq
        simp only [Prod.mk.injEq] at heq
        ext i; fin_cases i <;> simp [heq]
    have hT3 : T3.card ≤ 2 * r * Δ * Δ :=
      hcount_chain (fun u x => s(u, x) ∈ R) r (fun _ _ x y => G.Adj x y) Δ (fun _ v _ _ z => G.Adj v z) Δ
        (fun u _ => hRnbr_le u) (fun _ _ x => hGnbr_le x) (fun _ v _ _ => hGnbr_le v)
    calc C3.card ≤ T3.card := hinj
      _ ≤ 2 * r * Δ * Δ := hT3
      _ = 2 * r * Δ ^ 2 := by ring
  have hGoodE_le : GoodE.card ≤ C1.card + C2.card + C3.card := by
    calc GoodE.card ≤ (C1 ∪ (C2 ∪ C3)).card := Finset.card_le_card hGoodE_sub
      _ ≤ C1.card + (C2 ∪ C3).card := Finset.card_union_le _ _
      _ ≤ C1.card + (C2.card + C3.card) := by gcongr; exact Finset.card_union_le _ _
      _ = C1.card + C2.card + C3.card := by ring
  calc ∑ f ∈ Q, C_ef G e f ≤ GoodE.card := by omega
    _ ≤ C1.card + C2.card + C3.card := hGoodE_le
    _ ≤ 2 * r * Δ ^ 2 + 2 * r * Δ ^ 2 + 2 * r * Δ ^ 2 := by omega
    _ = 6 * r * Δ ^ 2 := by ring

theorem erdos_nesetril_induced_c5_cover : InducedC5CoverReciprocalStmt.{u} := by
  intro V _ _ G _ Δ r hΔ hmax R hRsub hRdeg hRhit
  dsimp only
  set c : ℝ := 1 + (1 / 4 : ℝ) *
    min ((886634826 / 1000000000 : ℝ) + 9 * (3 * (r : ℝ) / (Δ : ℝ)))
        ((896893636 / 1000000000 : ℝ) + (28 / 5 : ℝ) * (3 * (r : ℝ) / (Δ : ℝ)))
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro Q hQsub hQlink
    have hQ : IsStrongClique G Q := ⟨fun e he => (Finset.mem_sdiff.mp (hQsub he)).1, hQlink⟩
    have hrow : ∀ e ∈ Q, ∑ f ∈ Q, (C_ef G e f : ℝ) ≤ 2 * (3 * (r : ℝ) / (Δ : ℝ)) * (Δ : ℝ) ^ 3 := by
      intro e he
      have hnat := cover_row_bound hmax hRsub hRdeg hRhit hQsub he
      have hreal : (∑ f ∈ Q, (C_ef G e f : ℝ)) ≤ 6 * (r : ℝ) * (Δ : ℝ) ^ 2 := by exact_mod_cast hnat
      have heq : 2 * (3 * (r : ℝ) / (Δ : ℝ)) * (Δ : ℝ) ^ 3 = 6 * (r : ℝ) * (Δ : ℝ) ^ 2 := by
        have hΔne := hΔpos.ne'; field_simp; ring
      linarith
    exact reciprocal_of_row_bound hΔ hmax hQ (by positivity) hrow
  · -- Exact algebra: `c Δ² + 2 r Δ = min (1.2216587065 Δ² + 35/4 r Δ) (1.224223409 Δ² + 31/5 r Δ)`
    dsimp only [c]
    have hΔne : (Δ : ℝ) ≠ 0 := hΔpos.ne'
    have hΔ2 : (0 : ℝ) ≤ (Δ : ℝ) ^ 2 := sq_nonneg _
    rw [add_mul, one_mul, mul_assoc ((1 / 4 : ℝ)), mul_comm (min _ _) ((Δ : ℝ) ^ 2), ← mul_assoc,
      mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) * (Δ : ℝ) ^ 2),
      add_min, min_add]
    congr 1
    · field_simp; ring
    · field_simp; ring
  · -- Strict `< 5/4 Δ²` whenever `241 * r ≤ Δ`:
    intro h241
    have h241r : (241 : ℝ) * (r : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast h241
    have hmin_le : c ≤ 1 + (1 / 4 : ℝ) * ((896893636 / 1000000000 : ℝ) + (28 / 5 : ℝ) * (3 * (r : ℝ) / (Δ : ℝ))) := by
      dsimp only [c]
      linarith [min_le_right ((886634826 / 1000000000 : ℝ) + 9 * (3 * (r : ℝ) / (Δ : ℝ)))
                             ((896893636 / 1000000000 : ℝ) + (28 / 5 : ℝ) * (3 * (r : ℝ) / (Δ : ℝ)))]
    have h1 : c * (Δ : ℝ) ^ 2 + 2 * (r : ℝ) * (Δ : ℝ) ≤
        (1224223409 / 1000000000 : ℝ) * (Δ : ℝ) ^ 2 + (31 / 5 : ℝ) * (r : ℝ) * (Δ : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hmin_le (sq_nonneg (Δ : ℝ))
      have hsimp : (1 + (1 / 4 : ℝ) * ((896893636 / 1000000000 : ℝ) + (28 / 5 : ℝ) * (3 * (r : ℝ) / (Δ : ℝ)))) * (Δ : ℝ) ^ 2 +
          2 * (r : ℝ) * (Δ : ℝ) =
          (1224223409 / 1000000000 : ℝ) * (Δ : ℝ) ^ 2 + (31 / 5 : ℝ) * (r : ℝ) * (Δ : ℝ) := by
        have hΔne := hΔpos.ne'; field_simp; ring
      linarith
    have h2 : (31 / 5 : ℝ) * (r : ℝ) * (Δ : ℝ) ≤ (31 / 1205 : ℝ) * (Δ : ℝ) ^ 2 := by
      nlinarith
    have hΔ2_pos : (0 : ℝ) < (Δ : ℝ) ^ 2 := by positivity
    nlinarith

end ErdosNesetril

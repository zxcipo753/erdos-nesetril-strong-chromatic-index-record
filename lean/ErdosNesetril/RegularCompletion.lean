module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

@[expose] public section

/-!
# Local Counts, Defect Bounds, Cauchy–Schwarz Equivalence, and Regular Completion

Formalizes Sections 2 and 4.1 of the paper:
* `lem_defect`: `h_Q / (q * Δ) ≤ δ_Q ≤ 1` (`Lemma 1`).
* `lem_closed`: `d_e + 1 + |E(G[S_e])| = ∑_{z ∈ S_e} deg(z) ≤ (2 - g_e) Δ²` (`Lemma 2`),
  with exact equality for `Δ`-regular graphs.
* `cauchy_schwarz_weighted` and `card_le_of_Phi_le_one` (`eq:weighted`, `eq:size`).
* `regular_completion`: Iterated doubling `V × Bool` embeds any finite graph of maximum
  degree `≤ Δ` as an induced subgraph of a finite `Δ`-regular graph while preserving
  strong cliques, `B_Q`, `T_3`, `δ_Q`, and all induced five-cycle counts `C_ef`, and
  only increasing conflict degrees `d_e` (hence increasing `Φ(Q; c)`).
-/

namespace ErdosNesetril

section BasicDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Two edges `e, f` are *linked* in `G` if some endpoint of `e` is adjacent to some endpoint of `f`. -/
def linked (G : SimpleGraph V) (e f : Sym2 V) : Prop :=
  ∃ a ∈ e, ∃ b ∈ f, G.Adj a b

instance instDecidableLinked (G : SimpleGraph V) [DecidableRel G.Adj] (e f : Sym2 V) :
    Decidable (linked G e f) := by
  unfold linked
  exact inferInstanceAs (Decidable (∃ a ∈ e, ∃ b ∈ f, G.Adj a b))

/-- A strong clique `Q` in `G` is a subset of `G.edgeFinset` whose elements are pairwise linked. -/
def IsStrongClique (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset (Sym2 V)) : Prop :=
  Q ⊆ G.edgeFinset ∧ ∀ e ∈ Q, ∀ f ∈ Q, linked G e f

/-- Closed conflict degree `d_e + 1` in `L(G)^2`. -/
def closedConflictDeg (G : SimpleGraph V) [DecidableRel G.Adj] (e : Sym2 V) : ℕ :=
  (G.edgeFinset.filter (fun f => linked G e f)).card

/-- Deficit `γ_e = 2Δ² - (d_e + 1)`. -/
def gamma (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (e : Sym2 V) : ℝ :=
  2 * (Δ : ℝ) ^ 2 - (closedConflictDeg G e : ℝ)

/-- Reciprocal denominator `p_e(c) = 2cΔ² - (d_e + 1)`. -/
def denomP (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (c : ℝ) (e : Sym2 V) : ℝ :=
  2 * c * (Δ : ℝ) ^ 2 - (closedConflictDeg G e : ℝ)

/-- Reciprocal sum `Φ(Q; c) = ∑_{e ∈ Q} 1 / p_e(c)`. -/
noncomputable def Phi (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (Q : Finset (Sym2 V)) (c : ℝ) : ℝ :=
  ∑ e ∈ Q, (1 : ℝ) / denomP G Δ c e

/-- Red degree `r_v = d_Q(v)`. -/
def redDeg (Q : Finset (Sym2 V)) (v : V) : ℕ :=
  (Q.filter (fun e => v ∈ e)).card

/-- `B_Q = ∑_v r_v (Δ - r_v)`. -/
def B_Q (Δ : ℕ) (Q : Finset (Sym2 V)) : ℕ :=
  ∑ v : V, redDeg Q v * (Δ - redDeg Q v)

/-- `T_3` = number of all-red triangles. -/
def T_3 (Q : Finset (Sym2 V)) : ℕ :=
  ((Finset.univ : Finset V).powersetCard 3 |>.filter
    (fun t => ∀ x ∈ t, ∀ y ∈ t, x ≠ y → s(x, y) ∈ Q)).card

/-- `h_Q = ∑_T choose(|E(T) ∩ Q|, 2)`. -/
def h_Q (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset (Sym2 V)) : ℕ :=
  ∑ t ∈ ((Finset.univ : Finset V).powersetCard 3 |>.filter
    (fun t => ∀ x ∈ t, ∀ y ∈ t, x ≠ y → G.Adj x y)),
    Nat.choose (Q.filter (fun e => ∀ v ∈ e, v ∈ t)).card 2

/-- Stability defect `δ_Q = (B_Q + 6 T_3) / (2 q Δ)`. -/
noncomputable def deltaQ (Δ : ℕ) (Q : Finset (Sym2 V)) : ℝ :=
  ((B_Q Δ Q : ℝ) + 6 * (T_3 Q : ℝ)) / (2 * (Q.card : ℝ) * (Δ : ℝ))

/-- `S_e = N_G(u) ∪ N_G(v)`. -/
def S_uv (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : Finset V :=
  G.neighborFinset u ∪ G.neighborFinset v

/-- `t_e = |N_G(u) ∩ N_G(v)| / Δ`. -/
noncomputable def t_uv (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (u v : V) : ℝ :=
  ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) / (Δ : ℝ)

/-- `m_e = |E(G[S_e])| / Δ²`. -/
noncomputable def m_uv (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (u v : V) : ℝ :=
  ((G.edgeFinset.filter (fun f => ∀ x ∈ f, x ∈ S_uv G u v)).card : ℝ) / ((Δ : ℝ) ^ 2)

/-- `g_e = t_e + m_e`. -/
noncomputable def g_uv (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (u v : V) : ℝ :=
  t_uv G Δ u v + m_uv G Δ u v

/-- `C_ef`: count of induced five-cycles containing both disjoint edges `e, f`. -/
def C_ef (G : SimpleGraph V) [DecidableRel G.Adj] (e f : Sym2 V) : ℕ :=
  ((Finset.univ : Finset V).powersetCard 5 |>.filter (fun S =>
    (∀ x ∈ e, x ∈ S) ∧ (∀ y ∈ f, y ∈ S) ∧ (∀ x ∈ e, x ∉ f) ∧
    (∀ u ∈ S, (S.filter (fun v => G.Adj u v)).card = 2))).card

lemma redDeg_le_degree {G : SimpleGraph V} [DecidableRel G.Adj]
    {Q : Finset (Sym2 V)} (hQ : Q ⊆ G.edgeFinset) (v : V) :
    redDeg Q v ≤ G.degree v := by
  unfold redDeg
  have hsub : Q.filter (fun e => v ∈ e) ⊆ G.incidenceFinset v := by
    intro e he
    rw [Finset.mem_filter] at he
    rw [SimpleGraph.mem_incidenceFinset]
    exact ⟨SimpleGraph.mem_edgeFinset.mp (hQ he.1), he.2⟩
  calc (Q.filter (fun e => v ∈ e)).card
      ≤ (G.incidenceFinset v).card := Finset.card_le_card hsub
    _ = G.degree v := SimpleGraph.card_incidenceFinset_eq_degree G v

lemma redDeg_le_Δ {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hmax : G.maxDegree ≤ Δ) {Q : Finset (Sym2 V)} (hQ : Q ⊆ G.edgeFinset) (v : V) :
    redDeg Q v ≤ Δ :=
  (redDeg_le_degree hQ v).trans ((G.degree_le_maxDegree v).trans hmax)

lemma sum_redDeg {G : SimpleGraph V} [DecidableRel G.Adj]
    {Q : Finset (Sym2 V)} (hQ : Q ⊆ G.edgeFinset) :
    ∑ v : V, redDeg Q v = 2 * Q.card := by
  unfold redDeg
  have hswap : ∑ v : V, (Q.filter (fun e => v ∈ e)).card =
      ∑ e ∈ Q, (Finset.univ.filter (fun v : V => v ∈ e)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  have htwo : ∀ e ∈ Q, (Finset.univ.filter (fun v : V => v ∈ e)).card = 2 := by
    intro e he
    have heG : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (hQ he)
    induction e with
    | h a b =>
      have hab : a ≠ b := G.ne_of_adj heG
      have hset : Finset.univ.filter (fun v : V => v ∈ s(a, b)) = {a, b} := by
        ext v; simp [Sym2.mem_iff]
      rw [hset, Finset.card_pair hab]
  rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]

lemma redDeg_eq_card_neighbors {G : SimpleGraph V} [DecidableRel G.Adj]
    {Q : Finset (Sym2 V)} (hQ : Q ⊆ G.edgeFinset) (v : V) :
    redDeg Q v = (Finset.univ.filter (fun u : V => s(v, u) ∈ Q)).card := by
  unfold redDeg
  symm
  refine Finset.card_bij (fun u _ => s(v, u)) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨hu.2, by simp⟩
  · intro u₁ hu₁ u₂ hu₂ h
    rw [Finset.mem_filter] at hu₁
    have hne : v ≠ u₁ := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (hQ hu₁.2))
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h12⟩ | ⟨_, h2⟩
    · exact h12
    · exact (hne h2.symm).elim
  · intro e he
    rw [Finset.mem_filter] at he
    rcases he with ⟨heQ, hve⟩
    induction e with
    | h a b =>
      simp only [Sym2.mem_iff] at hve
      rcases hve with rfl | rfl
      · exact ⟨b, by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, heQ⟩, rfl⟩
      · exact ⟨a, by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rwa [Sym2.eq_swap]⟩,
          Sym2.eq_swap⟩

/-- Number of ordered all-red triangles equals `6 * T_3 Q`. -/
lemma six_mul_T3_eq_ordered {G : SimpleGraph V} [DecidableRel G.Adj]
    {Q : Finset (Sym2 V)} (hQ : Q ⊆ G.edgeFinset) :
    6 * T_3 Q = (Finset.univ.filter (fun p : V × V × V =>
      s(p.1, p.2.1) ∈ Q ∧ s(p.1, p.2.2) ∈ Q ∧ s(p.2.1, p.2.2) ∈ Q)).card := by
  let Ts := (Finset.univ : Finset V).powersetCard 3 |>.filter
    (fun t => ∀ x ∈ t, ∀ y ∈ t, x ≠ y → s(x, y) ∈ Q)
  let Ord := (Finset.univ : Finset (V × V × V)).filter (fun p =>
    s(p.1, p.2.1) ∈ Q ∧ s(p.1, p.2.2) ∈ Q ∧ s(p.2.1, p.2.2) ∈ Q)
  change 6 * Ts.card = Ord.card
  have hfiber : ∀ t ∈ Ts,
      (Ord.filter (fun p => ({p.1, p.2.1, p.2.2} : Finset V) = t)).card = 6 := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_powersetCard] at ht
    rcases ht with ⟨⟨_, hcard⟩, hall⟩
    rw [Finset.card_eq_three] at hcard
    rcases hcard with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have habQ : s(a, b) ∈ Q := hall a (by simp) b (by simp) hab
    have hacQ : s(a, c) ∈ Q := hall a (by simp) c (by simp) hac
    have hbcQ : s(b, c) ∈ Q := hall b (by simp) c (by simp) hbc
    have hset : Ord.filter (fun p => ({p.1, p.2.1, p.2.2} : Finset V) = {a, b, c}) =
        {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)} := by
      ext ⟨x, y, z⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Ord, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hxy, hxz, hyz⟩, heq⟩
        have hxy_ne : x ≠ y := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (hQ hxy))
        have hxz_ne : x ≠ z := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (hQ hxz))
        have hyz_ne : y ≠ z := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (hQ hyz))
        have hx : x ∈ ({a, b, c} : Finset V) := heq ▸ by simp
        have hy : y ∈ ({a, b, c} : Finset V) := heq ▸ by simp
        have hz : z ∈ ({a, b, c} : Finset V) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          rcases hz with rfl | rfl | rfl <;>
          (first | exact (hxy_ne rfl).elim | exact (hxz_ne rfl).elim |
            exact (hyz_ne rfl).elim | simp)
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · exact ⟨⟨habQ, hacQ, hbcQ⟩, by ext w; simp⟩
        · exact ⟨⟨hacQ, habQ, by rwa [Sym2.eq_swap]⟩, by ext w; simp [or_comm]⟩
        · exact ⟨⟨by rwa [Sym2.eq_swap], hbcQ, hacQ⟩, by ext w; simp [or_left_comm]⟩
        · exact ⟨⟨hbcQ, by rwa [Sym2.eq_swap], by rwa [Sym2.eq_swap]⟩,
            by ext w; simp [or_comm, or_left_comm]⟩
        · exact ⟨⟨by rwa [Sym2.eq_swap], by rwa [Sym2.eq_swap], habQ⟩,
            by ext w; simp [or_comm, or_left_comm]⟩
        · exact ⟨⟨by rwa [Sym2.eq_swap], by rwa [Sym2.eq_swap], by rwa [Sym2.eq_swap]⟩,
            by ext w; simp [or_comm, or_left_comm]⟩
    rw [hset]
    simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
  have hmaps : ∀ p ∈ Ord, ({p.1, p.2.1, p.2.2} : Finset V) ∈ Ts := by
    intro ⟨x, y, z⟩ hp
    rw [Finset.mem_filter] at hp
    rcases hp.2 with ⟨hxy, hxz, hyz⟩
    have hxy_ne : x ≠ y := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (hQ hxy))
    have hxz_ne : x ≠ z := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (hQ hxz))
    have hyz_ne : y ≠ z := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (hQ hyz))
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_eq_three]; exact ⟨x, y, z, hxy_ne, hxz_ne, hyz_ne, rfl⟩
    · intro u hu v hv huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact (huv rfl).elim
      · exact hxy
      · exact hxz
      · rwa [Sym2.eq_swap]
      · exact (huv rfl).elim
      · exact hyz
      · rwa [Sym2.eq_swap]
      · rwa [Sym2.eq_swap]
      · exact (huv rfl).elim
  have hsum := Finset.card_eq_sum_card_fiberwise (f := fun p : V × V × V => ({p.1, p.2.1, p.2.2} : Finset V))
    (s := Ord) (t := Ts) hmaps
  rw [hsum, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Lemma 1 (`lem:defect`)**: For every nonempty `Q ⊆ E(G)` with `G.maxDegree ≤ Δ`,
`h_Q / (q * Δ) ≤ δ_Q ≤ 1` and `0 ≤ δ_Q`. -/
theorem lem_defect {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (hmax : G.maxDegree ≤ Δ)
    {Q : Finset (Sym2 V)} (hQ : Q ⊆ G.edgeFinset) (hpos : 0 < Q.card) :
    0 ≤ deltaQ Δ Q ∧ (h_Q G Q : ℝ) / ((Q.card : ℝ) * (Δ : ℝ)) ≤ deltaQ Δ Q ∧ deltaQ Δ Q ≤ 1 := by
  have hden_pos : (0 : ℝ) < 2 * (Q.card : ℝ) * (Δ : ℝ) := by positivity
  have hnonneg : 0 ≤ deltaQ Δ Q := by unfold deltaQ; positivity
  -- Part 1: 2 * h_Q ≤ B_Q + 6 * T_3
  have hlower_nat : 2 * h_Q G Q ≤ B_Q Δ Q + 6 * T_3 Q := by
    let Tri := (Finset.univ : Finset V).powersetCard 3 |>.filter
      (fun t => ∀ x ∈ t, ∀ y ∈ t, x ≠ y → G.Adj x y)
    let Tri2 := Tri.filter (fun t => (Q.filter (fun e => ∀ v ∈ e, v ∈ t)).card = 2)
    let Tri3 := Tri.filter (fun t => (Q.filter (fun e => ∀ v ∈ e, v ∈ t)).card = 3)
    have hchoose_le : ∀ t ∈ Tri,
        Nat.choose (Q.filter (fun e => ∀ v ∈ e, v ∈ t)).card 2 =
        (if t ∈ Tri2 then 1 else 0) + (if t ∈ Tri3 then 3 else 0) := by
      intro t ht
      have hcard_le3 : (Q.filter (fun e => ∀ v ∈ e, v ∈ t)).card ≤ 3 := by
        have ht3 : t.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2
        rw [Finset.card_eq_three] at ht3
        rcases ht3 with ⟨a, b, c, _, _, _, rfl⟩
        have hsub : Q.filter (fun e => ∀ v ∈ e, v ∈ ({a, b, c} : Finset V)) ⊆
            ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 V)) := by
          intro e he
          rw [Finset.mem_filter] at he
          have heG := SimpleGraph.mem_edgeFinset.mp (hQ he.1)
          induction e with
          | h x y =>
            have hxy : x ≠ y := G.ne_of_adj heG
            have hx : x ∈ ({a, b, c} : Finset V) := he.2 x (by simp)
            have hy : y ∈ ({a, b, c} : Finset V) := he.2 y (by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
            · exact (hxy rfl).elim
            · left; rfl
            · right; left; rfl
            · left; exact Sym2.eq_swap
            · exact (hxy rfl).elim
            · right; right; rfl
            · right; left; exact Sym2.eq_swap
            · right; right; exact Sym2.eq_swap
            · exact (hxy rfl).elim
        exact (Finset.card_le_card hsub).trans (by
          calc ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 V)).card
              ≤ ({s(a, c), s(b, c)} : Finset (Sym2 V)).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({s(b, c)} : Finset (Sym2 V)).card + 1 + 1 := by
                gcongr; exact Finset.card_insert_le _ _
            _ = 3 := by simp)
      set k := (Q.filter (fun e => ∀ v ∈ e, v ∈ t)).card
      have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk with hk | hk | hk | hk <;>
        simp [Tri2, Tri3, ht, k, hk]
    have hhQ_eq : h_Q G Q = Tri2.card + 3 * Tri3.card := by
      change ∑ t ∈ Tri, Nat.choose (Q.filter (fun e => ∀ v ∈ e, v ∈ t)).card 2 = _
      rw [Finset.sum_congr rfl hchoose_le, Finset.sum_add_distrib]
      have h1 : ∑ t ∈ Tri, (if t ∈ Tri2 then 1 else 0) = Tri2.card := by
        rw [← Finset.card_filter]; congr 1; ext t
        simp [Tri2]
      have h2 : ∑ t ∈ Tri, (if t ∈ Tri3 then 3 else 0) = 3 * Tri3.card := by
        rw [← Finset.sum_filter]
        have hf : Tri.filter (fun t => t ∈ Tri3) = Tri3 := by ext t; simp [Tri3]
        rw [hf, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [h1, h2]
    have hTri3_le : Tri3.card ≤ T_3 Q := by
      apply Finset.card_le_card
      intro t ht
      rw [Finset.mem_filter] at ht
      rcases ht with ⟨htTri, hcard3⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard] at htTri ⊢
      refine ⟨htTri.1, ?_⟩
      have ht3 : t.card = 3 := htTri.1.2
      rw [Finset.card_eq_three] at ht3
      rcases ht3 with ⟨a, b, c, hab, hac, hbc, rfl⟩
      have hsub : Q.filter (fun e => ∀ v ∈ e, v ∈ ({a, b, c} : Finset V)) ⊆
          ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 V)) := by
        intro e he
        rw [Finset.mem_filter] at he
        have hxy_e := SimpleGraph.mem_edgeFinset.mp (hQ he.1)
        induction e with
        | h x y =>
          have hxy : x ≠ y := G.ne_of_adj hxy_e
          have hx : x ∈ ({a, b, c} : Finset V) := he.2 x (by simp)
          have hy : y ∈ ({a, b, c} : Finset V) := he.2 y (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
            first | exact (hxy rfl).elim | exact Or.inl rfl | exact Or.inl Sym2.eq_swap |
            exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl Sym2.eq_swap) |
            exact Or.inr (Or.inr rfl) | exact Or.inr (Or.inr Sym2.eq_swap)
      have h3eq : ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 V)).card = 3 := by
        have h1 : s(a, b) ≠ s(a, c) := by
          intro h; rw [Sym2.eq_iff] at h
          rcases h with ⟨_, h⟩ | ⟨h, _⟩
          · exact hbc h
          · exact hac h
        have h2 : s(a, b) ≠ s(b, c) := by
          intro h; rw [Sym2.eq_iff] at h
          rcases h with ⟨h, _⟩ | ⟨h, _⟩
          · exact hab h
          · exact hac h
        have h3 : s(a, c) ≠ s(b, c) := by
          intro h; rw [Sym2.eq_iff] at h
          rcases h with ⟨h, _⟩ | ⟨_, h⟩
          · exact hab h
          · exact hbc h.symm
        rw [Finset.card_eq_three]; exact ⟨_, _, _, h1, h2, h3, rfl⟩
      have heq : Q.filter (fun e => ∀ v ∈ e, v ∈ ({a, b, c} : Finset V)) =
          {s(a, b), s(a, c), s(b, c)} :=
        Finset.eq_of_subset_of_card_le hsub (by rw [h3eq, hcard3])
      intro x hx y hy hxy
      have hmem : s(x, y) ∈ ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 V)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first | exact (hxy rfl).elim | exact Or.inl rfl | exact Or.inl Sym2.eq_swap |
          exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl Sym2.eq_swap) |
          exact Or.inr (Or.inr rfl) | exact Or.inr (Or.inr Sym2.eq_swap)
      rw [← heq, Finset.mem_filter] at hmem
      exact hmem.1
    -- Bound 2 * Tri2.card ≤ B_Q via red-blue incidences
    let RB := (Finset.univ : Finset (V × V × V)).filter (fun p =>
      s(p.1, p.2.1) ∈ Q ∧ G.Adj p.1 p.2.2 ∧ s(p.1, p.2.2) ∉ Q)
    have hRB_le : RB.card ≤ B_Q Δ Q := by
      have hRB_eq : RB.card = ∑ v : V,
          (Finset.univ.filter (fun u : V => s(v, u) ∈ Q)).card *
          (Finset.univ.filter (fun w : V => G.Adj v w ∧ s(v, w) ∉ Q)).card := by
        have hpart : RB.card = ∑ v : V, (RB.filter (fun p => p.1 = v)).card :=
          Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := RB) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)
        rw [hpart]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.card_product]
        refine Finset.card_bij (fun p _ => (p.2.1, p.2.2)) ?_ ?_ ?_
        · intro ⟨x, u, w⟩ hp
          rw [Finset.mem_filter, Finset.mem_filter] at hp
          rcases hp with ⟨⟨_, h1, h2, h3⟩, rfl⟩
          rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
          exact ⟨⟨Finset.mem_univ _, h1⟩, ⟨Finset.mem_univ _, h2, h3⟩⟩
        · intro ⟨x₁, u₁, w₁⟩ hp₁ ⟨x₂, u₂, w₂⟩ hp₂ heq
          rw [Finset.mem_filter] at hp₁ hp₂
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact Prod.ext (hp₁.2.trans hp₂.2.symm) rfl
        · intro ⟨u, w⟩ hp
          rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
          refine ⟨(v, u, w), ?_, rfl⟩
          rw [Finset.mem_filter, Finset.mem_filter]
          exact ⟨⟨Finset.mem_univ _, hp.1.2, hp.2.2.1, hp.2.2.2⟩, rfl⟩
      rw [hRB_eq]
      unfold B_Q
      refine Finset.sum_le_sum fun v _ => ?_
      rw [← redDeg_eq_card_neighbors hQ v]
      apply Nat.mul_le_mul_left
      have hdisj : Disjoint
          (Finset.univ.filter (fun u : V => s(v, u) ∈ Q))
          (Finset.univ.filter (fun w : V => G.Adj v w ∧ s(v, w) ∉ Q)) := by
        rw [Finset.disjoint_filter]
        intro x _ h1 h2; exact h2.2 h1
      have hunion :
          (Finset.univ.filter (fun u : V => s(v, u) ∈ Q)) ∪
          (Finset.univ.filter (fun w : V => G.Adj v w ∧ s(v, w) ∉ Q)) ⊆
          G.neighborFinset v := by
        intro x hx
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hx
        rw [SimpleGraph.mem_neighborFinset]
        rcases hx with ⟨_, h1⟩ | ⟨_, h2, _⟩
        · exact SimpleGraph.mem_edgeFinset.mp (hQ h1)
        · exact h2
      have hcard_sum := Finset.card_le_card hunion
      rw [Finset.card_union_of_disjoint hdisj, ← redDeg_eq_card_neighbors hQ v,
        SimpleGraph.card_neighborFinset_eq_degree] at hcard_sum
      have hdegΔ : G.degree v ≤ Δ := (G.degree_le_maxDegree v).trans hmax
      omega
    have h2Tri2_le : 2 * Tri2.card ≤ RB.card := by
      have hfiber_ge : ∀ t ∈ Tri2,
          2 ≤ (RB.filter (fun p => ({p.1, p.2.1, p.2.2} : Finset V) = t)).card := by
        intro t ht
        rw [Finset.mem_filter] at ht
        rcases ht with ⟨htTri, hcard2⟩
        have htTri' := htTri
        rw [Finset.mem_filter, Finset.mem_powersetCard] at htTri'
        have ht3 := htTri'.1.2
        rw [Finset.card_eq_three] at ht3
        rcases ht3 with ⟨a, b, c, hab, hac, hbc, rfl⟩
        have hsub : Q.filter (fun e => ∀ v ∈ e, v ∈ ({a, b, c} : Finset V)) ⊆
            ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 V)) := by
          intro e he
          rw [Finset.mem_filter] at he
          have hxy_e := SimpleGraph.mem_edgeFinset.mp (hQ he.1)
          induction e with
          | h x y =>
            have hxy : x ≠ y := G.ne_of_adj hxy_e
            have hx : x ∈ ({a, b, c} : Finset V) := he.2 x (by simp)
            have hy : y ∈ ({a, b, c} : Finset V) := he.2 y (by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
              first | exact (hxy rfl).elim | exact Or.inl rfl | exact Or.inl Sym2.eq_swap |
              exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl Sym2.eq_swap) |
              exact Or.inr (Or.inr rfl) | exact Or.inr (Or.inr Sym2.eq_swap)
        have hmem_iff : ∀ u v : V, u ∈ ({a, b, c} : Finset V) → v ∈ ({a, b, c} : Finset V) →
            (s(u, v) ∈ Q.filter (fun e => ∀ w ∈ e, w ∈ ({a, b, c} : Finset V)) ↔ s(u, v) ∈ Q) := by
          intro u v hu hv
          rw [Finset.mem_filter]
          refine ⟨And.left, fun h => ⟨h, fun w hw => ?_⟩⟩
          simp only [Sym2.mem_iff] at hw
          rcases hw with rfl | rfl <;> assumption
        -- Exactly two of s(a,b), s(a,c), s(b,c) are in Q
        have hcase : (s(a, b) ∈ Q ∧ s(a, c) ∈ Q ∧ s(b, c) ∉ Q) ∨
                     (s(a, b) ∈ Q ∧ s(b, c) ∈ Q ∧ s(a, c) ∉ Q) ∨
                     (s(a, c) ∈ Q ∧ s(b, c) ∈ Q ∧ s(a, b) ∉ Q) := by
          by_contra hcontra
          push Not at hcontra
          rcases hcontra with ⟨h1, h2, h3⟩
          -- Count directly by checking which of the 3 edges belong to Q
          have hcard_eq : (Q.filter (fun e => ∀ v ∈ e, v ∈ ({a, b, c} : Finset V))).card =
              (if s(a, b) ∈ Q then 1 else 0) + (if s(a, c) ∈ Q then 1 else 0) +
              (if s(b, c) ∈ Q then 1 else 0) := by
            have h12 : s(a, b) ≠ s(a, c) := by
              intro h; rw [Sym2.eq_iff] at h
              rcases h with ⟨_, h⟩ | ⟨h, _⟩
              · exact hbc h
              · exact hac h
            have h13 : s(a, b) ≠ s(b, c) := by
              intro h; rw [Sym2.eq_iff] at h
              rcases h with ⟨h, _⟩ | ⟨h, _⟩
              · exact hab h
              · exact hac h
            have h23 : s(a, c) ≠ s(b, c) := by
              intro h; rw [Sym2.eq_iff] at h
              rcases h with ⟨h, _⟩ | ⟨_, h⟩
              · exact hab h
              · exact hbc h.symm
            have hfilt : Q.filter (fun e => ∀ v ∈ e, v ∈ ({a, b, c} : Finset V)) =
                ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 V)).filter (fun e => e ∈ Q) := by
              ext e
              constructor
              · intro he; exact Finset.mem_filter.mpr ⟨hsub he, (Finset.mem_filter.mp he).1⟩
              · intro he
                rw [Finset.mem_filter] at he
                rcases he with ⟨hmem, heQ⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with rfl | rfl | rfl
                · exact (hmem_iff a b (by simp) (by simp)).mpr heQ
                · exact (hmem_iff a c (by simp) (by simp)).mpr heQ
                · exact (hmem_iff b c (by simp) (by simp)).mpr heQ
            rw [hfilt, Finset.card_filter, Finset.sum_insert (by simp [h12, h13]),
              Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
            ring
          rw [hcard_eq] at hcard2
          by_cases hA : s(a, b) ∈ Q <;> by_cases hB : s(a, c) ∈ Q <;> by_cases hC : s(b, c) ∈ Q <;>
            simp_all
        have helper : ∀ x y z : V, x ≠ y → x ≠ z → y ≠ z →
            ({x, y, z} : Finset V) = {a, b, c} →
            s(x, y) ∈ Q → s(x, z) ∈ Q → s(y, z) ∉ Q →
            2 ≤ (RB.filter (fun p => ({p.1, p.2.1, p.2.2} : Finset V) = {a, b, c})).card := by
          intro x y z _ _ hyz hset hxy hxz hyz_not
          have hyz_adj : G.Adj y z := htTri'.2 y (hset ▸ by simp) z (hset ▸ by simp) hyz
          have hp1 : (y, x, z) ∈ RB.filter (fun p => ({p.1, p.2.1, p.2.2} : Finset V) = {a, b, c}) := by
            rw [Finset.mem_filter, Finset.mem_filter]
            refine ⟨⟨Finset.mem_univ _, by rwa [Sym2.eq_swap], hyz_adj, hyz_not⟩, ?_⟩
            rw [← hset]; ext w; simp [or_left_comm]
          have hp2 : (z, x, y) ∈ RB.filter (fun p => ({p.1, p.2.1, p.2.2} : Finset V) = {a, b, c}) := by
            rw [Finset.mem_filter, Finset.mem_filter]
            refine ⟨⟨Finset.mem_univ _, by rwa [Sym2.eq_swap], hyz_adj.symm,
              by rwa [Sym2.eq_swap]⟩, ?_⟩
            rw [← hset]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          have hne : (y, x, z) ≠ (z, x, y) := fun h => hyz (Prod.mk.inj h).1
          have hpair : ({(y, x, z), (z, x, y)} : Finset (V × V × V)) ⊆
              RB.filter (fun p => ({p.1, p.2.1, p.2.2} : Finset V) = {a, b, c}) := by
            intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl <;> assumption
          calc 2 = ({(y, x, z), (z, x, y)} : Finset (V × V × V)).card := (Finset.card_pair hne).symm
            _ ≤ _ := Finset.card_le_card hpair
        rcases hcase with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact helper a b c hab hac hbc rfl h1 h2 h3
        · exact helper b a c hab.symm hbc hac
            (by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
            (by rwa [Sym2.eq_swap]) h2 h3
        · exact helper c a b hac.symm hbc.symm hab
            (by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
            (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap]) h3
      have hdisj_sum :
          ∑ t ∈ Tri2, (RB.filter (fun p => ({p.1, p.2.1, p.2.2} : Finset V) = t)).card ≤ RB.card := by
        rw [← Finset.card_biUnion]
        · apply Finset.card_le_card
          intro p hp
          rw [Finset.mem_biUnion] at hp
          rcases hp with ⟨_, _, hp'⟩
          exact (Finset.mem_filter.mp hp').1
        · intro t₁ _ t₂ _ hne
          exact Finset.disjoint_left.mpr fun p hp₁ hp₂ =>
            hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
      calc 2 * Tri2.card = ∑ _t ∈ Tri2, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ t ∈ Tri2, (RB.filter (fun p => ({p.1, p.2.1, p.2.2} : Finset V) = t)).card :=
            Finset.sum_le_sum hfiber_ge
        _ ≤ RB.card := hdisj_sum
    omega
  -- Part 2: B_Q + 6 * T_3 ≤ 2 * Q.card * Δ
  have hupper_nat : B_Q Δ Q + 6 * T_3 Q ≤ 2 * Q.card * Δ := by
    rw [six_mul_T3_eq_ordered hQ]
    let Ord := (Finset.univ : Finset (V × V × V)).filter (fun p =>
      s(p.1, p.2.1) ∈ Q ∧ s(p.1, p.2.2) ∈ Q ∧ s(p.2.1, p.2.2) ∈ Q)
    have hOrd_le : Ord.card ≤ ∑ v : V, redDeg Q v * (redDeg Q v - 1) := by
      have hpart : Ord.card = ∑ v : V, (Ord.filter (fun p => p.1 = v)).card :=
        Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := Ord) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)
      rw [hpart]
      refine Finset.sum_le_sum fun v _ => ?_
      let Nv := Finset.univ.filter (fun u : V => s(v, u) ∈ Q)
      have hsub : (Ord.filter (fun p => p.1 = v)).image (fun p => (p.2.1, p.2.2)) ⊆
          Nv.offDiag := by
        intro ⟨u, w⟩ h
        rw [Finset.mem_image] at h
        rcases h with ⟨⟨x, u', w'⟩, hx, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        rw [Finset.mem_filter, Finset.mem_filter] at hx
        rcases hx with ⟨⟨_, h1, h2, h3⟩, rfl⟩
        rw [Finset.mem_offDiag]
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩,
          G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (hQ h3))⟩
      have hinj : Set.InjOn (fun p : V × V × V => (p.2.1, p.2.2)) (Ord.filter (fun p => p.1 = v)) := by
        intro ⟨x₁, u₁, w₁⟩ hx₁ ⟨x₂, u₂, w₂⟩ hx₂ heq
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        rw [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
        exact Prod.ext (hx₁.2.trans hx₂.2.symm) rfl
      calc (Ord.filter (fun p => p.1 = v)).card
          = ((Ord.filter (fun p => p.1 = v)).image (fun p => (p.2.1, p.2.2))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ Nv.offDiag.card := Finset.card_le_card hsub
        _ = Nv.card * Nv.card - Nv.card := by simp [Finset.offDiag_card]
        _ = redDeg Q v * (redDeg Q v - 1) := by
            rw [← redDeg_eq_card_neighbors hQ v, Nat.mul_sub_left_distrib, mul_one]
    have hsum_le : B_Q Δ Q + ∑ v : V, redDeg Q v * (redDeg Q v - 1) ≤ 2 * Q.card * Δ := by
      unfold B_Q
      rw [← Finset.sum_add_distrib, ← sum_redDeg hQ, Finset.sum_mul]
      refine Finset.sum_le_sum fun v _ => ?_
      have hrv : redDeg Q v ≤ Δ := redDeg_le_Δ hmax hQ v
      have hsub1 : redDeg Q v - 1 ≤ redDeg Q v := Nat.sub_le _ _
      calc redDeg Q v * (Δ - redDeg Q v) + redDeg Q v * (redDeg Q v - 1)
          ≤ redDeg Q v * (Δ - redDeg Q v) + redDeg Q v * redDeg Q v :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ hsub1) _
        _ = redDeg Q v * ((Δ - redDeg Q v) + redDeg Q v) := (Nat.mul_add _ _ _).symm
        _ = redDeg Q v * Δ := by rw [Nat.sub_add_cancel hrv]
    exact (Nat.add_le_add_left hOrd_le _).trans hsum_le
  refine ⟨hnonneg, ?_, ?_⟩
  · unfold deltaQ
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (Q.card : ℝ) * (Δ : ℝ)) hden_pos]
    have hcast : (2 * h_Q G Q : ℝ) ≤ (B_Q Δ Q : ℝ) + 6 * (T_3 Q : ℝ) := by exact_mod_cast hlower_nat
    nlinarith
  · unfold deltaQ
    rw [div_le_one hden_pos]
    have hcast : (B_Q Δ Q : ℝ) + 6 * (T_3 Q : ℝ) ≤ 2 * (Q.card : ℝ) * (Δ : ℝ) := by
      exact_mod_cast hupper_nat
    linarith

lemma linked_iff_mem_S_uv {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (f : Sym2 V) :
    linked G s(u, v) f ↔ ∃ z ∈ S_uv G u v, z ∈ f := by
  unfold linked S_uv
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    simp only [Sym2.mem_iff] at ha
    refine ⟨b, ?_, hb⟩
    rw [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
    rcases ha with rfl | rfl
    · left; exact hab
    · right; exact hab
  · rintro ⟨z, hz, hzf⟩
    rw [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hz
    rcases hz with huz | hvz
    · exact ⟨u, by simp, z, hzf, huz⟩
    · exact ⟨v, by simp, z, hzf, hvz⟩

/-- **Lemma 2 (`lem:closed`)**, exact identity:
`closedConflictDeg G s(u, v) + |E(G[S_uv])| = ∑_{z ∈ S_uv} deg_G(z)`. -/
theorem lem_closed_eq {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} :
    closedConflictDeg G s(u, v) +
      (G.edgeFinset.filter (fun f => ∀ x ∈ f, x ∈ S_uv G u v)).card =
    ∑ z ∈ S_uv G u v, G.degree z := by
      have hdeg_eq : ∀ z : V, G.degree z = (G.edgeFinset.filter (fun f => z ∈ f)).card := by
        intro z
        rw [← SimpleGraph.card_incidenceFinset_eq_degree]
        congr 1; ext f
        simp only [SimpleGraph.mem_incidenceFinset, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        rfl
      simp_rw [hdeg_eq, Finset.card_filter]
      rw [Finset.sum_comm]
      have hsum_edge : ∀ f ∈ G.edgeFinset,
          (∑ z ∈ S_uv G u v, if z ∈ f then 1 else 0) =
          (if linked G s(u, v) f then 1 else 0) + (if ∀ x ∈ f, x ∈ S_uv G u v then 1 else 0) := by
        intro f hf
        have hfG : f ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp hf
        induction f with
        | h a b =>
          have hab : a ≠ b := G.ne_of_adj hfG
          have hlink : linked G s(u, v) s(a, b) ↔ a ∈ S_uv G u v ∨ b ∈ S_uv G u v := by
            rw [linked_iff_mem_S_uv]
            constructor
            · rintro ⟨z, hz, hzm⟩; simp only [Sym2.mem_iff] at hzm
              rcases hzm with rfl | rfl <;> simp [hz]
            · rintro (h | h)
              · exact ⟨a, h, by simp⟩
              · exact ⟨b, h, by simp⟩
          have hsum_ab : (∑ z ∈ S_uv G u v, if z ∈ s(a, b) then 1 else 0) =
              (if a ∈ S_uv G u v then 1 else 0) + (if b ∈ S_uv G u v then 1 else 0) := by
            rw [← Finset.card_filter]
            have hsub : (S_uv G u v).filter (fun z => z ∈ s(a, b)) =
                ({a, b} : Finset V).filter (fun z => z ∈ S_uv G u v) := by
              ext z; simp [Sym2.mem_iff, and_comm]
            rw [hsub, Finset.card_filter, Finset.sum_pair hab]
          rw [hsum_ab]
          by_cases ha : a ∈ S_uv G u v <;> by_cases hb : b ∈ S_uv G u v <;>
            simp [hlink, Sym2.mem_iff, ha, hb]
      rw [Finset.sum_congr rfl hsum_edge, Finset.sum_add_distrib]
      unfold closedConflictDeg
      rw [Finset.card_filter]

/-- **Lemma 2 (`lem:closed`)**, inequality form and regular-graph equality. -/
theorem lem_closed_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (hmax : G.maxDegree ≤ Δ) {u v : V} :
    (closedConflictDeg G s(u, v) : ℝ) ≤ (2 - g_uv G Δ u v) * (Δ : ℝ) ^ 2 := by
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by positivity
  have heq := lem_closed_eq (G := G) (u := u) (v := v)
  have hsum_le : ∑ z ∈ S_uv G u v, G.degree z ≤ (S_uv G u v).card * Δ := by
    calc ∑ z ∈ S_uv G u v, G.degree z
        ≤ ∑ _z ∈ S_uv G u v, Δ := Finset.sum_le_sum fun z _ => (G.degree_le_maxDegree z).trans hmax
      _ = (S_uv G u v).card * Δ := by rw [Finset.sum_const, smul_eq_mul]
  have hS_card : (S_uv G u v).card + (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 2 * Δ := by
    unfold S_uv
    rw [Finset.card_union_add_card_inter, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree]
    have hu := (G.degree_le_maxDegree u).trans hmax
    have hv := (G.degree_le_maxDegree v).trans hmax
    omega
  have hnat : closedConflictDeg G s(u, v) +
      (G.edgeFinset.filter (fun f => ∀ x ∈ f, x ∈ S_uv G u v)).card +
      (G.neighborFinset u ∩ G.neighborFinset v).card * Δ ≤ 2 * Δ * Δ := by
    calc closedConflictDeg G s(u, v) +
          (G.edgeFinset.filter (fun f => ∀ x ∈ f, x ∈ S_uv G u v)).card +
          (G.neighborFinset u ∩ G.neighborFinset v).card * Δ
        = (∑ z ∈ S_uv G u v, G.degree z) + (G.neighborFinset u ∩ G.neighborFinset v).card * Δ := by
          rw [heq]
      _ ≤ (S_uv G u v).card * Δ + (G.neighborFinset u ∩ G.neighborFinset v).card * Δ := by gcongr
      _ = ((S_uv G u v).card + (G.neighborFinset u ∩ G.neighborFinset v).card) * Δ :=
          (Nat.add_mul _ _ _).symm
      _ ≤ (2 * Δ) * Δ := by gcongr
  have hcast : (closedConflictDeg G s(u, v) : ℝ) +
      ((G.edgeFinset.filter (fun f => ∀ x ∈ f, x ∈ S_uv G u v)).card : ℝ) +
      ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) * (Δ : ℝ) ≤ 2 * (Δ : ℝ) ^ 2 := by
    have : ((closedConflictDeg G s(u, v) +
        (G.edgeFinset.filter (fun f => ∀ x ∈ f, x ∈ S_uv G u v)).card +
        (G.neighborFinset u ∩ G.neighborFinset v).card * Δ : ℕ) : ℝ) ≤ ((2 * Δ * Δ : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at this
    linarith
  unfold g_uv t_uv m_uv
  field_simp
  nlinarith

theorem lem_closed_regular {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (hreg : ∀ z : V, G.degree z = Δ) {u v : V} :
    (closedConflictDeg G s(u, v) : ℝ) = (2 - g_uv G Δ u v) * (Δ : ℝ) ^ 2 := by
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by positivity
  have heq := lem_closed_eq (G := G) (u := u) (v := v)
  have hsum : ∑ z ∈ S_uv G u v, G.degree z = (S_uv G u v).card * Δ := by
    rw [Finset.sum_congr rfl (fun z _ => hreg z), Finset.sum_const, smul_eq_mul]
  have hS_card : (S_uv G u v).card + (G.neighborFinset u ∩ G.neighborFinset v).card = 2 * Δ := by
    unfold S_uv
    rw [Finset.card_union_add_card_inter, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree, hreg u, hreg v]
    omega
  have hnat : closedConflictDeg G s(u, v) +
      (G.edgeFinset.filter (fun f => ∀ x ∈ f, x ∈ S_uv G u v)).card +
      (G.neighborFinset u ∩ G.neighborFinset v).card * Δ = 2 * Δ * Δ := by
    rw [heq, hsum, ← Nat.add_mul, hS_card]
  have hcast : (closedConflictDeg G s(u, v) : ℝ) +
      ((G.edgeFinset.filter (fun f => ∀ x ∈ f, x ∈ S_uv G u v)).card : ℝ) +
      ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) * (Δ : ℝ) = 2 * (Δ : ℝ) ^ 2 := by
    have : ((closedConflictDeg G s(u, v) +
        (G.edgeFinset.filter (fun f => ∀ x ∈ f, x ∈ S_uv G u v)).card +
        (G.neighborFinset u ∩ G.neighborFinset v).card * Δ : ℕ) : ℝ) = ((2 * Δ * Δ : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at this
    linarith
  unfold g_uv t_uv m_uv
  field_simp
  linarith

lemma gamma_nonneg {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (hmax : G.maxDegree ≤ Δ) (e : Sym2 V) :
    0 ≤ gamma G Δ e := by
  induction e with
  | h u v =>
    unfold gamma
    have hle := lem_closed_le hΔ hmax (u := u) (v := v)
    have hg : 0 ≤ g_uv G Δ u v := by unfold g_uv t_uv m_uv; positivity
    nlinarith

lemma denomP_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (hmax : G.maxDegree ≤ Δ) {c : ℝ} (hc : 1 < c) (e : Sym2 V) :
    0 < denomP G Δ c e := by
  have hγ := gamma_nonneg hΔ hmax e
  unfold denomP gamma at *
  have hΔpos : (0 : ℝ) < (Δ : ℝ) ^ 2 := by positivity
  nlinarith

lemma g_uv_bounds {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (hreg : ∀ z : V, G.degree z = Δ) (u v : V) :
    0 ≤ t_uv G Δ u v ∧ t_uv G Δ u v ≤ 1 ∧ 0 ≤ m_uv G Δ u v ∧
    2 * m_uv G Δ u v ≤ 2 - t_uv G Δ u v ∧ g_uv G Δ u v ≤ 3 / 2 := by
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by positivity
  have ht0 : 0 ≤ t_uv G Δ u v := by unfold t_uv; positivity
  have hm0 : 0 ≤ m_uv G Δ u v := by unfold m_uv; positivity
  have ht1 : t_uv G Δ u v ≤ 1 := by
    unfold t_uv
    rw [div_le_one hΔpos]
    have hsub : G.neighborFinset u ∩ G.neighborFinset v ⊆ G.neighborFinset u :=
      Finset.inter_subset_left
    have hc : (G.neighborFinset u ∩ G.neighborFinset v).card ≤ Δ := by
      calc (G.neighborFinset u ∩ G.neighborFinset v).card
          ≤ (G.neighborFinset u).card := Finset.card_le_card hsub
        _ = G.degree u := SimpleGraph.card_neighborFinset_eq_degree G u
        _ = Δ := hreg u
    exact_mod_cast hc
  -- 2 * internalEdges ≤ ∑_{z ∈ S_e} deg(z) = |S_e| * Δ = (2 - t_e) Δ²
  have h2m : 2 * m_uv G Δ u v ≤ 2 - t_uv G Δ u v := by
    have hclosed := lem_closed_eq (G := G) (u := u) (v := v)
    have hsub : G.edgeFinset.filter (fun f => ∀ x ∈ f, x ∈ S_uv G u v) ⊆
        G.edgeFinset.filter (fun f => linked G s(u, v) f) := by
      intro f hf
      rw [Finset.mem_filter] at hf ⊢
      refine ⟨hf.1, ?_⟩
      rw [linked_iff_mem_S_uv]
      have hfG := SimpleGraph.mem_edgeFinset.mp hf.1
      induction f with
      | h a b => exact ⟨a, hf.2 a (by simp), by simp⟩
    have hle_cc : (G.edgeFinset.filter (fun f => ∀ x ∈ f, x ∈ S_uv G u v)).card ≤
        closedConflictDeg G s(u, v) := Finset.card_le_card hsub
    have hsum : ∑ z ∈ S_uv G u v, G.degree z = (S_uv G u v).card * Δ := by
      rw [Finset.sum_congr rfl (fun z _ => hreg z), Finset.sum_const, smul_eq_mul]
    have hS_card : (S_uv G u v).card + (G.neighborFinset u ∩ G.neighborFinset v).card = 2 * Δ := by
      unfold S_uv
      rw [Finset.card_union_add_card_inter, SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.card_neighborFinset_eq_degree, hreg u, hreg v]
      omega
    have hnat : 2 * (G.edgeFinset.filter (fun f => ∀ x ∈ f, x ∈ S_uv G u v)).card +
        (G.neighborFinset u ∩ G.neighborFinset v).card * Δ ≤ 2 * Δ * Δ := by
      have : 2 * (G.edgeFinset.filter (fun f => ∀ x ∈ f, x ∈ S_uv G u v)).card ≤
          (S_uv G u v).card * Δ := by omega
      calc 2 * (G.edgeFinset.filter (fun f => ∀ x ∈ f, x ∈ S_uv G u v)).card +
            (G.neighborFinset u ∩ G.neighborFinset v).card * Δ
          ≤ (S_uv G u v).card * Δ + (G.neighborFinset u ∩ G.neighborFinset v).card * Δ := by gcongr
        _ = ((S_uv G u v).card + (G.neighborFinset u ∩ G.neighborFinset v).card) * Δ :=
            (Nat.add_mul _ _ _).symm
        _ = 2 * Δ * Δ := by rw [hS_card]
    have hcast : 2 * ((G.edgeFinset.filter (fun f => ∀ x ∈ f, x ∈ S_uv G u v)).card : ℝ) +
        ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) * (Δ : ℝ) ≤ 2 * (Δ : ℝ) ^ 2 := by
      have : ((2 * (G.edgeFinset.filter (fun f => ∀ x ∈ f, x ∈ S_uv G u v)).card +
          (G.neighborFinset u ∩ G.neighborFinset v).card * Δ : ℕ) : ℝ) ≤ ((2 * Δ * Δ : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at this
      linarith
    unfold m_uv t_uv
    field_simp
    nlinarith
  refine ⟨ht0, ht1, hm0, h2m, ?_⟩
  unfold g_uv
  linarith

/-- **Cauchy–Schwarz weighted equivalence (`eq:weighted`)**. -/
theorem cauchy_schwarz_weighted {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (hmax : G.maxDegree ≤ Δ) {c : ℝ} (hc : 1 < c)
    (Q : Finset (Sym2 V)) (w : Sym2 V → ℝ) :
    (∑ e ∈ Q, w e) ^ 2 ≤ Phi G Δ Q c * ∑ e ∈ Q, denomP G Δ c e * (w e) ^ 2 := by
  have hpos : ∀ e ∈ Q, 0 < denomP G Δ c e := fun e _ => denomP_pos hΔ hmax hc e
  -- Standard algebraic Cauchy–Schwarz via sum of nonnegative squares
  have hsq : 0 ≤ ∑ e ∈ Q, ∑ f ∈ Q,
      (1 / denomP G Δ c e) * (1 / denomP G Δ c f) *
      (w e * denomP G Δ c e - w f * denomP G Δ c f) ^ 2 := by
    refine Finset.sum_nonneg fun e he => Finset.sum_nonneg fun f hf => ?_
    have he' := hpos e he
    have hf' := hpos f hf
    positivity
  have hexpand :
      ∑ e ∈ Q, ∑ f ∈ Q,
        (1 / denomP G Δ c e) * (1 / denomP G Δ c f) *
        (w e * denomP G Δ c e - w f * denomP G Δ c f) ^ 2 =
      2 * (Phi G Δ Q c * ∑ e ∈ Q, denomP G Δ c e * (w e) ^ 2 - (∑ e ∈ Q, w e) ^ 2) := by
    have hterm : ∀ e ∈ Q, ∀ f ∈ Q,
        (1 / denomP G Δ c e) * (1 / denomP G Δ c f) *
        (w e * denomP G Δ c e - w f * denomP G Δ c f) ^ 2 =
        (denomP G Δ c e * (w e) ^ 2) * (1 / denomP G Δ c f) +
        (1 / denomP G Δ c e) * (denomP G Δ c f * (w f) ^ 2) -
        2 * (w e * w f) := by
      intro e he f hf
      have he' : denomP G Δ c e ≠ 0 := (hpos e he).ne'
      have hf' : denomP G Δ c f ≠ 0 := (hpos f hf).ne'
      field_simp
      ring
    calc ∑ e ∈ Q, ∑ f ∈ Q,
          (1 / denomP G Δ c e) * (1 / denomP G Δ c f) *
          (w e * denomP G Δ c e - w f * denomP G Δ c f) ^ 2
        = ∑ e ∈ Q, ∑ f ∈ Q,
            ((denomP G Δ c e * (w e) ^ 2) * (1 / denomP G Δ c f) +
             (1 / denomP G Δ c e) * (denomP G Δ c f * (w f) ^ 2) -
             2 * (w e * w f)) :=
          Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun f hf => hterm e he f hf
      _ = (∑ e ∈ Q, ∑ f ∈ Q, (denomP G Δ c e * (w e) ^ 2) * (1 / denomP G Δ c f)) +
          (∑ e ∈ Q, ∑ f ∈ Q, (1 / denomP G Δ c e) * (denomP G Δ c f * (w f) ^ 2)) -
          2 * (∑ e ∈ Q, ∑ f ∈ Q, w e * w f) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      _ = 2 * (Phi G Δ Q c * ∑ e ∈ Q, denomP G Δ c e * (w e) ^ 2 - (∑ e ∈ Q, w e) ^ 2) := by
          unfold Phi
          simp only [← Finset.mul_sum, ← Finset.sum_mul]
          ring
  linarith

/-- **Cardinality bound from reciprocal bound (`eq:size`)**:
On any strong clique `Q`, `q ≤ closedConflictDeg G e` for every `e ∈ Q`, hence
`q / (2cΔ² - q) ≤ Φ(Q; c)` and `Φ(Q; c) ≤ 1 → q ≤ c Δ²`. -/
lemma card_le_closedConflictDeg {G : SimpleGraph V} [DecidableRel G.Adj]
    {Q : Finset (Sym2 V)} (hQ : IsStrongClique G Q) {e : Sym2 V} (he : e ∈ Q) :
    Q.card ≤ closedConflictDeg G e := by
  unfold closedConflictDeg
  apply Finset.card_le_card
  intro f hf
  rw [Finset.mem_filter]
  exact ⟨hQ.1 hf, hQ.2 e he f hf⟩

theorem card_div_le_Phi {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (hmax : G.maxDegree ≤ Δ) {c : ℝ} (hc : 1 < c)
    {Q : Finset (Sym2 V)} (hQ : IsStrongClique G Q) :
    (Q.card : ℝ) / (2 * c * (Δ : ℝ) ^ 2 - (Q.card : ℝ)) ≤ Phi G Δ Q c := by
  by_cases h0 : Q = ∅
  · subst h0; simp [Phi]
  · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr h0
    have hq_le : (Q.card : ℝ) ≤ (closedConflictDeg G e₀ : ℝ) := by
      exact_mod_cast card_le_closedConflictDeg hQ he₀
    have hp0 : 0 < denomP G Δ c e₀ := denomP_pos hΔ hmax hc e₀
    have hden_pos : 0 < 2 * c * (Δ : ℝ) ^ 2 - (Q.card : ℝ) := by
      unfold denomP at hp0; linarith
    have hsum : (Q.card : ℝ) / (2 * c * (Δ : ℝ) ^ 2 - (Q.card : ℝ)) =
        ∑ _e ∈ Q, (1 : ℝ) / (2 * c * (Δ : ℝ) ^ 2 - (Q.card : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hsum]
    unfold Phi
    refine Finset.sum_le_sum fun e he => ?_
    have hpe : 0 < denomP G Δ c e := denomP_pos hΔ hmax hc e
    have hqe : (Q.card : ℝ) ≤ (closedConflictDeg G e : ℝ) := by
      exact_mod_cast card_le_closedConflictDeg hQ he
    have hle : denomP G Δ c e ≤ 2 * c * (Δ : ℝ) ^ 2 - (Q.card : ℝ) := by
      unfold denomP; linarith
    exact one_div_le_one_div_of_le hpe hle

theorem card_le_of_Phi_le_one {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (hmax : G.maxDegree ≤ Δ) {c : ℝ} (hc : 1 < c)
    {Q : Finset (Sym2 V)} (hQ : IsStrongClique G Q) (hPhi : Phi G Δ Q c ≤ 1) :
    (Q.card : ℝ) ≤ c * (Δ : ℝ) ^ 2 := by
  by_cases h0 : Q = ∅
  · subst h0; simp; positivity
  · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr h0
    have hq_le : (Q.card : ℝ) ≤ (closedConflictDeg G e₀ : ℝ) := by
      exact_mod_cast card_le_closedConflictDeg hQ he₀
    have hp0 : 0 < denomP G Δ c e₀ := denomP_pos hΔ hmax hc e₀
    have hden_pos : 0 < 2 * c * (Δ : ℝ) ^ 2 - (Q.card : ℝ) := by
      unfold denomP at hp0; linarith
    have hle := (card_div_le_Phi hΔ hmax hc hQ).trans hPhi
    rw [div_le_one hden_pos] at hle
    linarith

end BasicDefs

/-! ### Section 4.1: Regular Completion by Doubling `V × Bool` -/

section RegularCompletion

/-- Single doubling step: take two disjoint copies `V × Bool` of `G` and join `(v, false)`
to `(v, true)` whenever `G.degree v < Δ`. -/
def doubleStep {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) : SimpleGraph (V × Bool) where
  Adj p q := (p.2 = q.2 ∧ G.Adj p.1 q.1) ∨ (p.2 ≠ q.2 ∧ p.1 = q.1 ∧ G.degree p.1 < Δ)
  symm := ⟨fun p q h => by
    rcases h with ⟨hb, hadj⟩ | ⟨hb, hv, hdeg⟩
    · exact Or.inl ⟨hb.symm, G.symm.symm _ _ hadj⟩
    · exact Or.inr ⟨hb.symm, hv.symm, hv ▸ hdeg⟩⟩
  loopless := ⟨fun p h => by
    rcases h with ⟨_, hadj⟩ | ⟨hb, _, _⟩
    · exact G.loopless.irrefl p.1 hadj
    · exact hb rfl⟩

instance instDecidableRelDoubleStep {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) :
    DecidableRel (doubleStep G Δ).Adj :=
  fun p q => inferInstanceAs (Decidable
    ((p.2 = q.2 ∧ G.Adj p.1 q.1) ∨ (p.2 ≠ q.2 ∧ p.1 = q.1 ∧ G.degree p.1 < Δ)))

private lemma doubleStep_degree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (p : V × Bool) :
    (doubleStep G Δ).degree p = if G.degree p.1 < Δ then G.degree p.1 + 1 else G.degree p.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let same := (G.neighborFinset p.1).map ⟨fun u => (u, p.2), fun _ _ h => (Prod.mk.inj h).1⟩
  have hsame_card : same.card = G.degree p.1 := by
    rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hlt : G.degree p.1 < Δ
  · simp only [hlt, ↓reduceIte]
    have hnbr : (doubleStep G Δ).neighborFinset p = insert (p.1, !p.2) same := by
      ext ⟨u, b⟩
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_map]
      simp only [Prod.mk.injEq, SimpleGraph.mem_neighborFinset]
      change ((p.2 = b ∧ G.Adj p.1 u) ∨ (p.2 ≠ b ∧ p.1 = u ∧ G.degree p.1 < Δ)) ↔ _
      constructor
      · rintro (⟨hb, hadj⟩ | ⟨hb, rfl, _⟩)
        · right; exact ⟨u, hadj, Prod.ext rfl hb⟩
        · left; refine ⟨rfl, ?_⟩
          cases b <;> cases hp : p.2 <;> simp_all
      · rintro (⟨rfl, rfl⟩ | ⟨u', hu', heq⟩)
        · right; exact ⟨by cases p.2 <;> decide, rfl, hlt⟩
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact Or.inl ⟨rfl, hu'⟩
    have hnotmem : (p.1, !p.2) ∉ same := by
      simp only [Finset.mem_map, same]
      rintro ⟨_, _, heq⟩
      have hb := (Prod.mk.inj heq).2
      cases hp : p.2 <;> simp [hp] at hb
    rw [hnbr, Finset.card_insert_of_notMem hnotmem, hsame_card]
  · simp only [hlt, ↓reduceIte]
    have hnbr : (doubleStep G Δ).neighborFinset p = same := by
      ext ⟨u, b⟩
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_map]
      simp only [SimpleGraph.mem_neighborFinset]
      change ((p.2 = b ∧ G.Adj p.1 u) ∨ (p.2 ≠ b ∧ p.1 = u ∧ G.degree p.1 < Δ)) ↔ _
      constructor
      · rintro (⟨hb, hadj⟩ | ⟨_, _, hdeg⟩)
        · exact ⟨u, hadj, Prod.ext rfl hb⟩
        · exact (hlt hdeg).elim
      · rintro ⟨u', hu', heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact Or.inl ⟨rfl, hu'⟩
    rw [hnbr, hsame_card]

private lemma doubleStep_C_ef {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) {e f : Sym2 V}
    (he : e ∈ G.edgeFinset) (hf : f ∈ G.edgeFinset) :
    let ι : V ↪ V × Bool := ⟨fun v => (v, false), fun _ _ h => (Prod.mk.inj h).1⟩
    C_ef (doubleStep G Δ) (e.map ι) (f.map ι) = C_ef G e f := by
  intro ι
  unfold C_ef
  have hall_false : ∀ S : Finset (V × Bool),
      S.card = 5 →
      (∀ x ∈ e.map ι, x ∈ S) →
      (∀ y ∈ f.map ι, y ∈ S) →
      (∀ x ∈ e.map ι, x ∉ f.map ι) →
      (∀ u ∈ S, (S.filter (fun v => (doubleStep G Δ).Adj u v)).card = 2) →
      ∀ p ∈ S, p.2 = false := by
    intro S hcard5 heS hfS hdisj hdeg2
    have heG := SimpleGraph.mem_edgeFinset.mp he
    have hfG := SimpleGraph.mem_edgeFinset.mp hf
    induction e with
    | h a₁ a₂ =>
      induction f with
      | h b₁ b₂ =>
        have ha12 : a₁ ≠ a₂ := G.ne_of_adj heG
        have hb12 : b₁ ≠ b₂ := G.ne_of_adj hfG
        have hab11 : a₁ ≠ b₁ := fun h => hdisj (ι a₁) (Sym2.mem_map.mpr ⟨a₁, by simp, rfl⟩)
          (Sym2.mem_map.mpr ⟨b₁, by simp, congrArg ι h.symm⟩)
        have hab12 : a₁ ≠ b₂ := fun h => hdisj (ι a₁) (Sym2.mem_map.mpr ⟨a₁, by simp, rfl⟩)
          (Sym2.mem_map.mpr ⟨b₂, by simp, congrArg ι h.symm⟩)
        have hab21 : a₂ ≠ b₁ := fun h => hdisj (ι a₂) (Sym2.mem_map.mpr ⟨a₂, by simp, rfl⟩)
          (Sym2.mem_map.mpr ⟨b₁, by simp, congrArg ι h.symm⟩)
        have hab22 : a₂ ≠ b₂ := fun h => hdisj (ι a₂) (Sym2.mem_map.mpr ⟨a₂, by simp, rfl⟩)
          (Sym2.mem_map.mpr ⟨b₂, by simp, congrArg ι h.symm⟩)
        let F4 : Finset (V × Bool) := {(a₁, false), (a₂, false), (b₁, false), (b₂, false)}
        have hF4_sub : F4 ⊆ S := by
          intro p hp
          simp only [F4, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact heS _ (Sym2.mem_map.mpr ⟨a₁, by simp, rfl⟩)
          · exact heS _ (Sym2.mem_map.mpr ⟨a₂, by simp, rfl⟩)
          · exact hfS _ (Sym2.mem_map.mpr ⟨b₁, by simp, rfl⟩)
          · exact hfS _ (Sym2.mem_map.mpr ⟨b₂, by simp, rfl⟩)
        have hF4_card : F4.card = 4 := by
          simp [F4, ha12, hb12, hab11, hab12, hab21, hab22]
        intro p hp
        by_contra hpf
        have hp_true : p.2 = true := by cases h : p.2 <;> simp_all
        have hp_not : p ∉ F4 := by
          intro hmem
          simp only [F4, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl <;> simp at hp_true
        have hsub_ins : insert p F4 ⊆ S := Finset.insert_subset_iff.mpr ⟨hp, hF4_sub⟩
        have hS_eq' : insert p F4 = S :=
          Finset.eq_of_subset_of_card_le hsub_ins (by rw [Finset.card_insert_of_notMem hp_not, hF4_card, hcard5])
        have hnbr_sub : S.filter (fun v => (doubleStep G Δ).Adj p v) ⊆ {(p.1, false)} := by
          intro q hq
          rw [Finset.mem_filter] at hq
          rw [Finset.mem_singleton]
          have hq_in : q ∈ insert p F4 := hS_eq'.symm ▸ hq.1
          rw [Finset.mem_insert] at hq_in
          rcases hq_in with rfl | hqF4
          · exact ((doubleStep G Δ).loopless.irrefl q hq.2).elim
          · have hq_false : q.2 = false := by
              simp only [F4, Finset.mem_insert, Finset.mem_singleton] at hqF4
              rcases hqF4 with rfl | rfl | rfl | rfl <;> rfl
            rcases hq.2 with ⟨hb, _⟩ | ⟨_, hfst, _⟩
            · rw [hp_true, hq_false] at hb; exact absurd hb (by decide)
            · exact Prod.ext hfst.symm hq_false
        have hle1 : (S.filter (fun v => (doubleStep G Δ).Adj p v)).card ≤ 1 :=
          (Finset.card_le_card hnbr_sub).trans (by simp)
        have heq2 := hdeg2 p hp
        omega
  refine Finset.card_bij (fun S _ => S.image Prod.fst) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS
    rcases hS with ⟨⟨_, hcard5⟩, heS, hfS, hdisj, hdeg2⟩
    have hf_all := hall_false S hcard5 heS hfS hdisj hdeg2
    have hinj : Set.InjOn Prod.fst (S : Set (V × Bool)) := by
      intro p hp q hq hfst
      exact Prod.ext hfst ((hf_all p hp).trans (hf_all q hq).symm)
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_image_of_injOn hinj, hcard5]⟩, ?_, ?_, ?_, ?_⟩
    · intro x hx
      exact Finset.mem_image.mpr ⟨(x, false), heS (x, false) (Sym2.mem_map.mpr ⟨x, hx, rfl⟩), rfl⟩
    · intro y hy
      exact Finset.mem_image.mpr ⟨(y, false), hfS (y, false) (Sym2.mem_map.mpr ⟨y, hy, rfl⟩), rfl⟩
    · intro x hxe hxf
      exact hdisj (x, false) (Sym2.mem_map.mpr ⟨x, hxe, rfl⟩) (Sym2.mem_map.mpr ⟨x, hxf, rfl⟩)
    · intro u hu
      rw [Finset.mem_image] at hu
      rcases hu with ⟨p, hpS, rfl⟩
      have hp_eq : p = (p.1, false) := Prod.ext rfl (hf_all p hpS)
      have hbij : ((S.image Prod.fst).filter (fun v => G.Adj p.1 v)).card =
          (S.filter (fun q => (doubleStep G Δ).Adj p q)).card := by
        symm
        refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
        · intro q hq
          rw [Finset.mem_filter] at hq ⊢
          refine ⟨Finset.mem_image.mpr ⟨q, hq.1, rfl⟩, ?_⟩
          have hq_f := hf_all q hq.1
          have hp_f := hf_all p hpS
          rcases hq.2 with ⟨_, hadj⟩ | ⟨hb, _, _⟩
          · exact hadj
          · exact (hb (hp_f.trans hq_f.symm)).elim
        · intro q₁ hq₁ q₂ hq₂ hfst
          exact hinj (Finset.mem_filter.mp hq₁).1 (Finset.mem_filter.mp hq₂).1 hfst
        · intro v hv
          rw [Finset.mem_filter, Finset.mem_image] at hv
          rcases hv with ⟨⟨q, hqS, rfl⟩, hadj⟩
          refine ⟨q, Finset.mem_filter.mpr ⟨hqS, Or.inl ⟨(hf_all p hpS).trans (hf_all q hqS).symm, hadj⟩⟩, rfl⟩
      rw [hbij]
      exact hdeg2 p hpS
  · intro S₁ hS₁ S₂ hS₂ hEq
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS₁ hS₂
    have hf₁ := hall_false S₁ hS₁.1.2 hS₁.2.1 hS₁.2.2.1 hS₁.2.2.2.1 hS₁.2.2.2.2
    have hf₂ := hall_false S₂ hS₂.1.2 hS₂.2.1 hS₂.2.2.1 hS₂.2.2.2.1 hS₂.2.2.2.2
    ext ⟨x, b⟩
    constructor
    · intro hx
      have hbf : b = false := hf₁ (x, b) hx
      subst hbf
      have hmem : x ∈ S₂.image Prod.fst := hEq ▸ Finset.mem_image.mpr ⟨(x, false), hx, rfl⟩
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨q, hq, hqf⟩
      have : q = (x, false) := Prod.ext hqf (hf₂ q hq)
      rwa [← this]
    · intro hx
      have hbf : b = false := hf₂ (x, b) hx
      subst hbf
      have hmem : x ∈ S₁.image Prod.fst := hEq.symm ▸ Finset.mem_image.mpr ⟨(x, false), hx, rfl⟩
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨q, hq, hqf⟩
      have : q = (x, false) := Prod.ext hqf (hf₁ q hq)
      rwa [← this]
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS
    rcases hS with ⟨⟨_, hcard5⟩, heS, hfS, hdisj, hdeg2⟩
    refine ⟨S.map ι, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, by simpa using hcard5⟩, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rw [Sym2.mem_map] at hx; rcases hx with ⟨x', hx', rfl⟩
        exact Finset.mem_map.mpr ⟨x', heS x' hx', rfl⟩
      · intro y hy
        rw [Sym2.mem_map] at hy; rcases hy with ⟨y', hy', rfl⟩
        exact Finset.mem_map.mpr ⟨y', hfS y' hy', rfl⟩
      · intro x hxe hxf
        rw [Sym2.mem_map] at hxe hxf
        rcases hxe with ⟨x₁, hx₁, rfl⟩; rcases hxf with ⟨x₂, hx₂, heq⟩
        have := ι.injective heq; subst this
        exact hdisj x₂ hx₁ hx₂
      · intro u hu
        rw [Finset.mem_map] at hu; rcases hu with ⟨u', hu', rfl⟩
        have hbij : ((S.map ι).filter (fun v => (doubleStep G Δ).Adj (ι u') v)).card =
            (S.filter (fun v => G.Adj u' v)).card := by
          refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
          · intro v hv
            rw [Finset.mem_filter, Finset.mem_map] at hv
            rcases hv with ⟨⟨v', hv', rfl⟩, hadj⟩
            rw [Finset.mem_filter]
            refine ⟨hv', ?_⟩
            rcases hadj with ⟨_, h⟩ | ⟨hb, _, _⟩
            · exact h
            · exact (hb rfl).elim
          · intro v₁ hv₁ v₂ hv₂ hfst
            rw [Finset.mem_filter, Finset.mem_map] at hv₁ hv₂
            rcases hv₁ with ⟨⟨a, _, rfl⟩, _⟩; rcases hv₂ with ⟨⟨b, _, rfl⟩, _⟩
            exact Prod.ext hfst rfl
          · intro v hv
            rw [Finset.mem_filter] at hv
            refine ⟨ι v, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨v, hv.1, rfl⟩,
              Or.inl ⟨rfl, hv.2⟩⟩, rfl⟩
        rw [hbij]; exact hdeg2 u' hu'
    · ext x
      simp only [Finset.mem_image, Finset.mem_map]
      constructor
      · rintro ⟨p, ⟨a, ha, rfl⟩, rfl⟩; exact ha
      · intro hx; exact ⟨ι x, ⟨x, hx, rfl⟩, rfl⟩

/-- **Section 4.1 Regular Completion**: Every finite simple graph `G` with `G.maxDegree ≤ Δ`
embeds as an induced subgraph `ι : V ↪ V'` of a finite `Δ`-regular simple graph `G'` such that
all induced five-cycle counts `C_ef` on old edges are preserved. -/
theorem exists_regular_completion {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hmax : G.maxDegree ≤ Δ) :
    ∃ (V' : Type) (_ : Fintype V') (_ : DecidableEq V')
      (G' : SimpleGraph V') (_ : DecidableRel G'.Adj) (ι : V ↪ V'),
      (∀ w : V', G'.degree w = Δ) ∧
      (∀ u v : V, G'.Adj (ι u) (ι v) ↔ G.Adj u v) ∧
      (∀ e ∈ G.edgeFinset, ∀ f ∈ G.edgeFinset, C_ef G' (e.map ι) (f.map ι) = C_ef G e f) := by
  -- Induction on the maximum degree deficit `m` such that `∀ v, Δ - m ≤ G.degree v`
  suffices h : ∀ (m : ℕ) {W : Type} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj],
      H.maxDegree ≤ Δ → (∀ v : W, Δ - m ≤ H.degree v) →
      ∃ (V' : Type) (_ : Fintype V') (_ : DecidableEq V')
        (G' : SimpleGraph V') (_ : DecidableRel G'.Adj) (ι : W ↪ V'),
        (∀ w : V', G'.degree w = Δ) ∧
        (∀ u v : W, G'.Adj (ι u) (ι v) ↔ H.Adj u v) ∧
        (∀ e ∈ H.edgeFinset, ∀ f ∈ H.edgeFinset, C_ef G' (e.map ι) (f.map ι) = C_ef H e f) by
    exact h Δ G hmax (fun v => by simp)
  intro m
  induction m with
  | zero =>
    intro W _ _ H _ hmaxH hminH
    refine ⟨W, inferInstance, inferInstance, H, inferInstance, Function.Embedding.refl W,
      fun w => le_antisymm ((H.degree_le_maxDegree w).trans hmaxH) (by simpa using hminH w),
      fun _ _ => Iff.rfl, fun e _ f _ => by simp⟩
  | succ m ih =>
    intro W _ _ H _ hmaxH hminH
    let H1 := doubleStep H Δ
    have hmax1 : H1.maxDegree ≤ Δ := by
      refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun p => ?_
      rw [doubleStep_degree]
      have hp : H.degree p.1 ≤ Δ := (H.degree_le_maxDegree p.1).trans hmaxH
      split_ifs with hlt <;> omega
    have hmin1 : ∀ p : W × Bool, Δ - m ≤ H1.degree p := by
      intro p
      rw [doubleStep_degree]
      have hp := hminH p.1
      split_ifs with hlt <;> omega
    rcases ih H1 hmax1 hmin1 with ⟨V', hFV', hDV', G', hDG', ι₂, hreg, hind₂, hC₂⟩
    let ι₁ : W ↪ W × Bool := ⟨fun v => (v, false), fun _ _ h => (Prod.mk.inj h).1⟩
    let ι : W ↪ V' := ι₁.trans ι₂
    refine ⟨V', hFV', hDV', G', hDG', ι, hreg, ?_, ?_⟩
    · intro u v
      change G'.Adj (ι₂ (ι₁ u)) (ι₂ (ι₁ v)) ↔ H.Adj u v
      rw [hind₂ (ι₁ u) (ι₁ v)]
      change ((false = false ∧ H.Adj u v) ∨ (false ≠ false ∧ u = v ∧ H.degree u < Δ)) ↔ H.Adj u v
      simp
    · intro e he f hf
      have he1 : e.map ι₁ ∈ H1.edgeFinset := by
        rw [SimpleGraph.mem_edgeFinset] at he ⊢
        induction e with
        | h a b => exact Or.inl ⟨rfl, he⟩
      have hf1 : f.map ι₁ ∈ H1.edgeFinset := by
        rw [SimpleGraph.mem_edgeFinset] at hf ⊢
        induction f with
        | h a b => exact Or.inl ⟨rfl, hf⟩
      have hmap : ∀ x : Sym2 W, x.map ι = (x.map ι₁).map ι₂ := fun x => by
        rw [Sym2.map_map]; rfl
      rw [hmap e, hmap f, hC₂ (e.map ι₁) he1 (f.map ι₁) hf1]
      exact doubleStep_C_ef H Δ he hf

/-- Transport of all strong-clique quantities along an induced embedding `ι : V ↪ V'`. -/
theorem induced_embedding_monotone {V V' : Type*} [Fintype V] [DecidableEq V]
    [Fintype V'] [DecidableEq V']
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {G' : SimpleGraph V'} [DecidableRel G'.Adj]
    (ι : V ↪ V') (hind : ∀ u v : V, G'.Adj (ι u) (ι v) ↔ G.Adj u v)
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (hmax' : G'.maxDegree ≤ Δ)
    {Q : Finset (Sym2 V)} (hQ : IsStrongClique G Q) :
    let Q' : Finset (Sym2 V') := Q.image (Sym2.map ι)
    IsStrongClique G' Q' ∧
    Q'.card = Q.card ∧
    B_Q Δ Q' = B_Q Δ Q ∧
    T_3 Q' = T_3 Q ∧
    deltaQ Δ Q' = deltaQ Δ Q ∧
    (∀ e ∈ G.edgeFinset, closedConflictDeg G e ≤ closedConflictDeg G' (e.map ι)) ∧
    (∀ c : ℝ, 1 < c → Phi G Δ Q c ≤ Phi G' Δ Q' c) := by
  intro Q'
  have hmap_inj : Function.Injective (Sym2.map ι) := Sym2.map.injective ι.injective
  have hmem_edge : ∀ e : Sym2 V, e.map ι ∈ G'.edgeFinset ↔ e ∈ G.edgeFinset := by
    intro e
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
    induction e with
    | h a b => exact hind a b
  have hQ'clq : IsStrongClique G' Q' := by
    refine ⟨?_, ?_⟩
    · intro f hf
      rw [Finset.mem_image] at hf; rcases hf with ⟨e, he, rfl⟩
      exact (hmem_edge e).mpr (hQ.1 he)
    · intro f₁ hf₁ f₂ hf₂
      rw [Finset.mem_image] at hf₁ hf₂
      rcases hf₁ with ⟨e₁, he₁, rfl⟩; rcases hf₂ with ⟨e₂, he₂, rfl⟩
      rcases hQ.2 e₁ he₁ e₂ he₂ with ⟨a, ha, b, hb, hab⟩
      exact ⟨ι a, Sym2.mem_map.mpr ⟨a, ha, rfl⟩, ι b, Sym2.mem_map.mpr ⟨b, hb, rfl⟩,
        (hind a b).mpr hab⟩
  have hQ'card : Q'.card = Q.card := Finset.card_image_of_injective Q hmap_inj
  have hB : B_Q Δ Q' = B_Q Δ Q := by
    unfold B_Q
    have hzero : ∀ w : V', w ∉ Finset.univ.image ι → redDeg Q' w = 0 := by
      intro w hw
      unfold redDeg
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f hf hwf
      rw [Finset.mem_image] at hf; rcases hf with ⟨e, _, rfl⟩
      rw [Sym2.mem_map] at hwf; rcases hwf with ⟨a, _, rfl⟩
      exact hw (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι))]
    · rw [Finset.sum_image (fun _ _ _ _ h => ι.injective h)]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hdeg : redDeg Q' (ι v) = redDeg Q v := by
        unfold redDeg
        symm
        refine Finset.card_bij (fun e _ => e.map ι) ?_ ?_ ?_
        · intro e he
          rw [Finset.mem_filter] at he ⊢
          exact ⟨Finset.mem_image.mpr ⟨e, he.1, rfl⟩, Sym2.mem_map.mpr ⟨v, he.2, rfl⟩⟩
        · intro e₁ _ e₂ _ h; exact hmap_inj h
        · intro f hf
          rw [Finset.mem_filter, Finset.mem_image] at hf
          rcases hf with ⟨⟨e, heQ, rfl⟩, hvf⟩
          rw [Sym2.mem_map] at hvf
          rcases hvf with ⟨a, ha, haeq⟩
          have hav : a = v := ι.injective haeq
          subst hav
          exact ⟨e, Finset.mem_filter.mpr ⟨heQ, ha⟩, rfl⟩
      rw [hdeg]
    · intro w _ hw
      rw [hzero w hw, zero_mul]
  have hT3 : T_3 Q' = T_3 Q := by
    unfold T_3
    symm
    refine Finset.card_bij (fun t _ => t.map ι) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter, Finset.mem_powersetCard] at ht ⊢
      refine ⟨⟨Finset.subset_univ _, by simpa using ht.1.2⟩, fun x hx y hy hxy => ?_⟩
      rw [Finset.mem_map] at hx hy
      rcases hx with ⟨x', hx', rfl⟩; rcases hy with ⟨y', hy', rfl⟩
      exact Finset.mem_image.mpr ⟨s(x', y'), ht.2 x' hx' y' hy' (fun h => hxy (congrArg ι h)), rfl⟩
    · intro t₁ _ t₂ _ h
      ext x
      have := Finset.ext_iff.mp h (ι x)
      simpa [Finset.mem_map] using this
    · intro t ht
      rw [Finset.mem_filter, Finset.mem_powersetCard] at ht
      rcases ht with ⟨⟨_, hcard3⟩, hall⟩
      -- Every vertex in t lies in the image of ι because t has card 3, so every x ∈ t has another y ∈ t with s(x,y) ∈ Q'
      have hin : ∀ x ∈ t, ∃ v : V, ι v = x := by
        intro x hx
        have hlt : ({x} : Finset V').card < t.card := by rw [hcard3]; simp
        obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        have hmem := hall x hx y hy (fun h => hyx (by simp [h]))
        rw [Finset.mem_image] at hmem
        rcases hmem with ⟨e, _, heq⟩
        have hx_in : x ∈ e.map ι := heq ▸ by simp
        rw [Sym2.mem_map] at hx_in
        rcases hx_in with ⟨v, _, hv⟩
        exact ⟨v, hv⟩
      let t₀ : Finset V := Finset.univ.filter (fun v => ι v ∈ t)
      have ht₀_map : t₀.map ι = t := by
        ext x
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, t₀]
        constructor
        · rintro ⟨v, hv, rfl⟩; exact hv
        · intro hx; rcases hin x hx with ⟨v, rfl⟩; exact ⟨v, hx, rfl⟩
      refine ⟨t₀, ?_, ht₀_map⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, by have := congrArg Finset.card ht₀_map; simpa [hcard3] using this⟩,
        fun a ha b hb hab => ?_⟩
      rw [Finset.mem_filter] at ha hb
      have hmem := hall (ι a) ha.2 (ι b) hb.2 (fun h => hab (ι.injective h))
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨e, heQ, heq⟩
      have : e = s(a, b) := hmap_inj heq
      rwa [← this]
  have hdelta : deltaQ Δ Q' = deltaQ Δ Q := by
    unfold deltaQ; rw [hB, hT3, hQ'card]
  have hcc : ∀ e ∈ G.edgeFinset, closedConflictDeg G e ≤ closedConflictDeg G' (e.map ι) := by
    intro e _
    unfold closedConflictDeg
    have hsub : (G.edgeFinset.filter (fun f => linked G e f)).image (Sym2.map ι) ⊆
        G'.edgeFinset.filter (fun f => linked G' (e.map ι) f) := by
      intro f hf
      rw [Finset.mem_image] at hf; rcases hf with ⟨f₀, hf₀, rfl⟩
      rw [Finset.mem_filter] at hf₀ ⊢
      refine ⟨(hmem_edge f₀).mpr hf₀.1, ?_⟩
      rcases hf₀.2 with ⟨a, ha, b, hb, hab⟩
      exact ⟨ι a, Sym2.mem_map.mpr ⟨a, ha, rfl⟩, ι b, Sym2.mem_map.mpr ⟨b, hb, rfl⟩,
        (hind a b).mpr hab⟩
    calc (G.edgeFinset.filter (fun f => linked G e f)).card
        = ((G.edgeFinset.filter (fun f => linked G e f)).image (Sym2.map ι)).card :=
          (Finset.card_image_of_injective _ hmap_inj).symm
      _ ≤ (G'.edgeFinset.filter (fun f => linked G' (e.map ι) f)).card := Finset.card_le_card hsub
  have hPhi : ∀ c : ℝ, 1 < c → Phi G Δ Q c ≤ Phi G' Δ Q' c := by
    intro c hc
    unfold Phi
    rw [Finset.sum_image (fun _ _ _ _ h => hmap_inj h)]
    refine Finset.sum_le_sum fun e he => ?_
    have hpos' : 0 < denomP G' Δ c (e.map ι) := denomP_pos hΔ hmax' hc (e.map ι)
    have hle : denomP G' Δ c (e.map ι) ≤ denomP G Δ c e := by
      unfold denomP
      have : (closedConflictDeg G e : ℝ) ≤ (closedConflictDeg G' (e.map ι) : ℝ) := by
        exact_mod_cast hcc e (hQ.1 he)
      linarith
    exact one_div_le_one_div_of_le hpos' hle
  exact ⟨hQ'clq, hQ'card, hB, hT3, hdelta, hcc, hPhi⟩

end RegularCompletion

end ErdosNesetril

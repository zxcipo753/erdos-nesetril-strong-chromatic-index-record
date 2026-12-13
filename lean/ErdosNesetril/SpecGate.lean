module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

@[expose] public section

/-!
# Spec-Gate for Erdős–Nešetřil Strong Clique Reciprocal Inequality, Rigidity, and Induced Five-Cycles

Raw Mathlib `SimpleGraph` statements (universe-polymorphic `V : Type u`, zero custom definitions
hidden inside the statements):

1. `ExactReciprocalStmt.{u}` — Theorem 1 (exact `5Δ²/4` reciprocal inequality, cardinality bound,
   defect bounds, quantitative stability for `q/Δ²` and `Φ(Q; 5/4)`, weighted Cauchy–Schwarz
   equivalence, and exact balanced `C₅`-blow-up rigidity characterization for both equalities).
2. `InducedC5WeightedStmt.{u}` — Theorem 3(a) (both induced-five-cycle weighted quadratic bounds).
3. `InducedC5FreeReciprocalStmt.{u}` — Theorem 3(b) (induced-`C₅`-free reciprocal & clique bound).
4. `InducedC5CoverReciprocalStmt.{u}` — Theorem 3(b) (edge-set cover `R` of maximum degree `≤ r`
   meeting every induced five-cycle, giving `Φ(Q; c(3r/Δ)) ≤ 1` on `E(G) \ R` and strict `< 5/4`
   for `r ≤ Δ/241`).
-/

namespace ErdosNesetril.SpecGate

universe u v

/-- **Theorem 1 (Reciprocal inequality, stability, weighted form, and rigidity)**,
raw Mathlib `SimpleGraph` statement (zero custom definitions). -/
def ExactReciprocalStmt : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ : ℕ), 1 ≤ Δ → G.maxDegree ≤ Δ →
    ∀ (Q : Finset (Sym2 V)), Q ⊆ G.edgeFinset →
      (∀ e ∈ Q, ∀ f ∈ Q, ∃ a ∈ e, ∃ b ∈ f, G.Adj a b) →
      (∑ e ∈ Q, (1 : ℝ) / ((5 / 2 : ℝ) * (Δ : ℝ) ^ 2 -
          ((G.edgeFinset.filter (fun f => ∃ a ∈ e, ∃ b ∈ f, G.Adj a b)).card : ℝ)) ≤ 1) ∧
      (Q.card ≤ (5 * Δ ^ 2) / 4) ∧
      (0 < Q.card →
        let B_Q : ℕ := ∑ v : V,
          (Q.filter (fun e => v ∈ e)).card * (Δ - (Q.filter (fun e => v ∈ e)).card)
        let T_3 : ℕ := ((Finset.univ : Finset V).powersetCard 3 |>.filter
          (fun t => ∀ x ∈ t, ∀ y ∈ t, x ≠ y → s(x, y) ∈ Q)).card
        let h_Q : ℕ := ∑ t ∈ ((Finset.univ : Finset V).powersetCard 3 |>.filter
          (fun t => ∀ x ∈ t, ∀ y ∈ t, x ≠ y → G.Adj x y)),
          Nat.choose (Q.filter (fun e => ∀ v ∈ e, v ∈ t)).card 2
        let δ_Q : ℝ := ((B_Q : ℝ) + 6 * (T_3 : ℝ)) / (2 * (Q.card : ℝ) * (Δ : ℝ))
        ((h_Q : ℝ) / ((Q.card : ℝ) * (Δ : ℝ)) ≤ δ_Q ∧ δ_Q ≤ 1) ∧
        ((Q.card : ℝ) / (Δ : ℝ) ^ 2 ≤ (5 / 4 : ℝ) - δ_Q / 200) ∧
        (∑ e ∈ Q, (1 : ℝ) / ((5 / 2 : ℝ) * (Δ : ℝ) ^ 2 -
            ((G.edgeFinset.filter (fun f => ∃ a ∈ e, ∃ b ∈ f, G.Adj a b)).card : ℝ)) ≤
          1 - δ_Q / 37500) ∧
        (∀ w : Sym2 V → ℝ,
          (∑ e ∈ Q, w e) ^ 2 ≤ (1 - δ_Q / 37500) *
            ∑ e ∈ Q, ((5 / 2 : ℝ) * (Δ : ℝ) ^ 2 -
              ((G.edgeFinset.filter (fun f => ∃ a ∈ e, ∃ b ∈ f, G.Adj a b)).card : ℝ)) *
              (w e) ^ 2)) ∧
      ((∑ e ∈ Q, (1 : ℝ) / ((5 / 2 : ℝ) * (Δ : ℝ) ^ 2 -
          ((G.edgeFinset.filter (fun f => ∃ a ∈ e, ∃ b ∈ f, G.Adj a b)).card : ℝ)) = 1) ↔
        (Even Δ ∧ ∃ C : G.ConnectedComponent,
          (∀ e, e ∈ Q ↔ e ∈ G.edgeFinset ∧ ∀ v ∈ e, v ∈ C.supp) ∧
          Nonempty (G.induce C.supp ≃g
            ({ Adj := fun (p q : ZMod 5 × Fin (Δ / 2)) => p.1 = q.1 + 1 ∨ q.1 = p.1 + 1
               symm := ⟨fun _ _ h => h.symm⟩
               loopless := ⟨fun p h => by
                 rcases h with h | h <;>
                 · have h1 : (1 : ZMod 5) = 0 := by linear_combination -h
                   exact absurd h1 (by decide)⟩ } :
              SimpleGraph (ZMod 5 × Fin (Δ / 2)))))) ∧
      ((4 * Q.card = 5 * Δ ^ 2) ↔
        (Even Δ ∧ ∃ C : G.ConnectedComponent,
          (∀ e, e ∈ Q ↔ e ∈ G.edgeFinset ∧ ∀ v ∈ e, v ∈ C.supp) ∧
          Nonempty (G.induce C.supp ≃g
            ({ Adj := fun (p q : ZMod 5 × Fin (Δ / 2)) => p.1 = q.1 + 1 ∨ q.1 = p.1 + 1
               symm := ⟨fun _ _ h => h.symm⟩
               loopless := ⟨fun p h => by
                 rcases h with h | h <;>
                 · have h1 : (1 : ZMod 5) = 0 := by linear_combination -h
                   exact absurd h1 (by decide)⟩ } :
              SimpleGraph (ZMod 5 × Fin (Δ / 2))))))

/-- **Theorem 3(a) (Weighted induced five-cycle quadratic inequality)**,
raw Mathlib `SimpleGraph` statement (zero custom definitions). -/
def InducedC5WeightedStmt : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ : ℕ), 1 ≤ Δ → G.maxDegree ≤ Δ →
    ∀ (Q : Finset (Sym2 V)), Q ⊆ G.edgeFinset →
      (∀ e ∈ Q, ∀ f ∈ Q, ∃ a ∈ e, ∃ b ∈ f, G.Adj a b) →
      ∀ (w : Sym2 V → ℝ), (∀ e ∈ Q, 0 ≤ w e) → 0 < ∑ e ∈ Q, (w e) ^ 2 →
        let W : ℝ := ∑ e ∈ Q, w e
        let Z : ℝ := ∑ e ∈ Q, (w e) ^ 2
        let C_ef : Sym2 V → Sym2 V → ℕ := fun e f =>
          ((Finset.univ : Finset V).powersetCard 5 |>.filter (fun S =>
            (∀ x ∈ e, x ∈ S) ∧ (∀ y ∈ f, y ∈ S) ∧ (∀ x ∈ e, x ∉ f) ∧
            (∀ u ∈ S, (S.filter (fun v => G.Adj u v)).card = 2))).card
        let η : ℝ := (∑ e ∈ Q, ∑ f ∈ Q, (C_ef e f : ℝ) * w e * w f) / (2 * (Δ : ℝ) ^ 3 * Z)
        W ^ 2 - ∑ e ∈ Q, (2 * (Δ : ℝ) ^ 2 -
            ((G.edgeFinset.filter (fun f => ∃ a ∈ e, ∃ b ∈ f, G.Adj a b)).card : ℝ)) *
            (w e) ^ 2 ≤
          ((Δ : ℝ) ^ 2 * Z / 2) *
            min ((886634826 / 1000000000 : ℝ) + 9 * η)
                ((896893636 / 1000000000 : ℝ) + (28 / 5 : ℝ) * η)

/-- **Theorem 3(b), part 1 (Induced-`C₅`-free reciprocal & clique bound `1.2216587065`)**,
raw Mathlib `SimpleGraph` statement (zero custom definitions). -/
def InducedC5FreeReciprocalStmt : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ : ℕ), 1 ≤ Δ → G.maxDegree ≤ Δ →
    (∀ S ∈ (Finset.univ : Finset V).powersetCard 5,
      ¬ ∀ u ∈ S, (S.filter (fun v => G.Adj u v)).card = 2) →
    ∀ (Q : Finset (Sym2 V)), Q ⊆ G.edgeFinset →
      (∀ e ∈ Q, ∀ f ∈ Q, ∃ a ∈ e, ∃ b ∈ f, G.Adj a b) →
      (∑ e ∈ Q, (1 : ℝ) / ((2 * (12216587065 / 10000000000 : ℝ)) * (Δ : ℝ) ^ 2 -
          ((G.edgeFinset.filter (fun f => ∃ a ∈ e, ∃ b ∈ f, G.Adj a b)).card : ℝ)) ≤ 1) ∧
      (Q.card ≤ (12216587065 * Δ ^ 2) / 10000000000)

/-- **Theorem 3(b), part 2 (Edge set `R` of maximum degree `≤ r` meeting every induced `C₅`)**,
raw Mathlib `SimpleGraph` statement (zero custom definitions). -/
def InducedC5CoverReciprocalStmt : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ r : ℕ), 1 ≤ Δ → G.maxDegree ≤ Δ →
    ∀ (R : Finset (Sym2 V)), R ⊆ G.edgeFinset →
      (∀ v : V, (R.filter (fun e => v ∈ e)).card ≤ r) →
      (∀ S ∈ (Finset.univ : Finset V).powersetCard 5,
        (∀ u ∈ S, (S.filter (fun v => G.Adj u v)).card = 2) →
        ∃ e ∈ R, ∀ x ∈ e, x ∈ S) →
      let c : ℝ := 1 + (1 / 4 : ℝ) *
        min ((886634826 / 1000000000 : ℝ) + 9 * (3 * (r : ℝ) / (Δ : ℝ)))
            ((896893636 / 1000000000 : ℝ) + (28 / 5 : ℝ) * (3 * (r : ℝ) / (Δ : ℝ)))
      (∀ (Q : Finset (Sym2 V)), Q ⊆ G.edgeFinset \ R →
        (∀ e ∈ Q, ∀ f ∈ Q, ∃ a ∈ e, ∃ b ∈ f, G.Adj a b) →
        ∑ e ∈ Q, (1 : ℝ) / ((2 * c) * (Δ : ℝ) ^ 2 -
            ((G.edgeFinset.filter (fun f => ∃ a ∈ e, ∃ b ∈ f, G.Adj a b)).card : ℝ)) ≤ 1) ∧
      (c * (Δ : ℝ) ^ 2 + 2 * (r : ℝ) * (Δ : ℝ) =
        min ((12216587065 / 10000000000 : ℝ) * (Δ : ℝ) ^ 2 + (35 / 4 : ℝ) * (r : ℝ) * (Δ : ℝ))
            ((1224223409 / 1000000000 : ℝ) * (Δ : ℝ) ^ 2 + (31 / 5 : ℝ) * (r : ℝ) * (Δ : ℝ))) ∧
      (241 * r ≤ Δ → c * (Δ : ℝ) ^ 2 + 2 * (r : ℝ) * (Δ : ℝ) < (5 / 4 : ℝ) * (Δ : ℝ) ^ 2)

/-! ### Helper equivalences for transport across `V ≃ W` (universe lifting) -/

/-- Pullback of `G` along `e.symm : W ≃ V` with definitional decidable adjacency. -/
def transportGraph {V : Type u} {W : Type v} (G : SimpleGraph V) (e : V ≃ W) :
    SimpleGraph W where
  Adj a b := G.Adj (e.symm a) (e.symm b)
  symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
  loopless := ⟨fun a h => G.loopless.irrefl (e.symm a) h⟩

instance instDecidableRelTransportGraph {V : Type u} {W : Type v}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ W) :
    DecidableRel (transportGraph G e).Adj :=
  fun a b => inferInstanceAs (Decidable (G.Adj (e.symm a) (e.symm b)))

/-- Canonical graph isomorphism `G ≃g transportGraph G e`. -/
def isoTransport {V : Type u} {W : Type v} (G : SimpleGraph V) (e : V ≃ W) :
    G ≃g transportGraph G e where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    change G.Adj (e.symm (e a)) (e.symm (e b)) ↔ G.Adj a b
    simp

/-- A graph isomorphism `e : G ≃g H` induces an isomorphism between corresponding
connected components. -/
def isoComponentInduce {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (C : G.ConnectedComponent) :
    G.induce C.supp ≃g H.induce (C.map e.toHom).supp where
  toFun x := ⟨e x.1, by
    rcases x with ⟨v, hv⟩
    change H.connectedComponentMk (e v) = C.map e.toHom
    have hv' : G.connectedComponentMk v = C := hv
    rw [← hv']
    rfl⟩
  invFun y := ⟨e.symm y.1, by
    rcases y with ⟨w, hw⟩
    change G.connectedComponentMk (e.symm w) = C
    have hw' : H.connectedComponentMk w = C.map e.toHom := hw
    have h1 : (G.connectedComponentMk (e.symm w)).map e.toHom = C.map e.toHom := by
      change H.connectedComponentMk (e (e.symm w)) = C.map e.toHom
      simpa using hw'
    have h2 : ((G.connectedComponentMk (e.symm w)).map e.toHom).map e.symm.toHom =
        (C.map e.toHom).map e.symm.toHom :=
      congrArg (SimpleGraph.ConnectedComponent.map e.symm.toHom) h1
    rw [SimpleGraph.ConnectedComponent.map_comp, SimpleGraph.ConnectedComponent.map_comp] at h2
    have hcomp : e.symm.toHom.comp e.toHom = SimpleGraph.Hom.id := by
      ext x; exact e.symm_apply_apply x
    rw [hcomp, SimpleGraph.ConnectedComponent.map_id, SimpleGraph.ConnectedComponent.map_id] at h2
    exact h2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := by
    intro x y
    exact e.map_rel_iff (a := x.1) (b := y.1)

private lemma mem_edgeSet_map_iff {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (iso : G ≃g H) (f : Sym2 V) :
    f.map iso ∈ H.edgeSet ↔ f ∈ G.edgeSet := by
  induction f with
  | h x y =>
    change H.Adj (iso x) (iso y) ↔ G.Adj x y
    exact iso.map_rel_iff

private lemma card_filter_edge_transport {V : Type u} {W : Type v}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (iso : G ≃g H) (e : Sym2 V) :
    (H.edgeFinset.filter (fun f => ∃ a ∈ e.map iso, ∃ b ∈ f, H.Adj a b)).card =
    (G.edgeFinset.filter (fun f => ∃ a ∈ e, ∃ b ∈ f, G.Adj a b)).card := by
  refine Finset.card_bij (fun f _ => f.map iso.symm) ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at hf ⊢
    rcases hf with ⟨hfH, a, ha, b, hb, hab⟩
    refine ⟨(mem_edgeSet_map_iff iso.symm f).mpr hfH, iso.symm a, ?_, iso.symm b, ?_,
      iso.symm.map_rel_iff.mpr hab⟩
    · rw [Sym2.mem_map] at ha
      rcases ha with ⟨a', ha', rfl⟩
      simpa using ha'
    · exact Sym2.mem_map.mpr ⟨b, hb, rfl⟩
  · intro f₁ _ f₂ _ h
    have := congrArg (Sym2.map iso) h
    simpa [Sym2.map_map] using this
  · intro f hf
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at hf
    rcases hf with ⟨hfG, a, ha, b, hb, hab⟩
    refine ⟨f.map iso, ?_, by simp [Sym2.map_map]⟩
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    exact ⟨(mem_edgeSet_map_iff iso f).mpr hfG, iso a, Sym2.mem_map.mpr ⟨a, ha, rfl⟩,
      iso b, Sym2.mem_map.mpr ⟨b, hb, rfl⟩, iso.map_rel_iff.mpr hab⟩

private lemma maxDegree_eq_of_iso {V : Type u} {W : Type v}
    [Fintype V] [Fintype W] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (iso : G ≃g H) :
    H.maxDegree = G.maxDegree := by
  apply le_antisymm
  · refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun w => ?_
    have hdeg : H.degree w = G.degree (iso.symm w) := (iso.symm.degree_eq w).symm
    rw [hdeg]
    exact G.degree_le_maxDegree (iso.symm w)
  · refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v => ?_
    have hdeg : G.degree v = H.degree (iso v) := (iso.degree_eq v).symm
    rw [hdeg]
    exact H.degree_le_maxDegree (iso v)

private lemma card_C_ef_transport {V : Type u} {W : Type v}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (iso : G ≃g H) (e f : Sym2 V) :
    ((Finset.univ : Finset W).powersetCard 5 |>.filter (fun S =>
      (∀ x ∈ e.map iso, x ∈ S) ∧ (∀ y ∈ f.map iso, y ∈ S) ∧
      (∀ x ∈ e.map iso, x ∉ f.map iso) ∧
      (∀ u ∈ S, (S.filter (fun v => H.Adj u v)).card = 2))).card =
    ((Finset.univ : Finset V).powersetCard 5 |>.filter (fun S =>
      (∀ x ∈ e, x ∈ S) ∧ (∀ y ∈ f, y ∈ S) ∧ (∀ x ∈ e, x ∉ f) ∧
      (∀ u ∈ S, (S.filter (fun v => G.Adj u v)).card = 2))).card := by
  refine Finset.card_bij (fun S _ => S.map iso.symm.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
    rcases hS with ⟨⟨_, hcard⟩, heS, hfS, hdisj, hdeg⟩
    refine ⟨⟨Finset.subset_univ _, by simpa using hcard⟩, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_map]
      exact ⟨iso x, heS (iso x) (Sym2.mem_map.mpr ⟨x, hx, rfl⟩), by simp⟩
    · intro y hy
      rw [Finset.mem_map]
      exact ⟨iso y, hfS (iso y) (Sym2.mem_map.mpr ⟨y, hy, rfl⟩), by simp⟩
    · intro x hx hxf
      exact hdisj (iso x) (Sym2.mem_map.mpr ⟨x, hx, rfl⟩) (Sym2.mem_map.mpr ⟨x, hxf, rfl⟩)
    · intro u hu
      rw [Finset.mem_map] at hu
      rcases hu with ⟨u', hu', rfl⟩
      have hbij : ((S.map iso.symm.toEquiv.toEmbedding).filter
          (fun v => G.Adj (iso.symm.toEquiv.toEmbedding u') v)).card =
          (S.filter (fun v => H.Adj u' v)).card := by
        refine Finset.card_bij (fun v _ => iso v) ?_ ?_ ?_
        · intro v hv
          rw [Finset.mem_filter, Finset.mem_map] at hv
          rcases hv with ⟨⟨v', hv', rfl⟩, hadj⟩
          rw [Finset.mem_filter]
          refine ⟨by simpa using hv', ?_⟩
          simpa using (iso.symm.map_rel_iff (a := u') (b := v')).mp hadj
        · intro v₁ _ v₂ _ h; exact iso.injective h
        · intro v hv
          rw [Finset.mem_filter] at hv
          refine ⟨iso.symm v, ?_, by simp⟩
          rw [Finset.mem_filter, Finset.mem_map]
          exact ⟨⟨v, hv.1, rfl⟩, iso.symm.map_rel_iff.mpr hv.2⟩
      rw [hbij]
      exact hdeg u' hu'
  · intro S₁ _ S₂ _ h
    ext w
    have hmem := Finset.ext_iff.mp h (iso.symm w)
    simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hmem
    constructor
    · intro hw
      obtain ⟨w', hw', heq⟩ := hmem.mp ⟨w, hw, rfl⟩
      rw [← iso.symm.injective heq]; exact hw'
    · intro hw
      obtain ⟨w', hw', heq⟩ := hmem.mpr ⟨w, hw, rfl⟩
      rw [← iso.symm.injective heq]; exact hw'
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    rcases hS with ⟨⟨_, hcard⟩, heS, hfS, hdisj, hdeg⟩
    refine ⟨S.map iso.toEquiv.toEmbedding, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, by simpa using hcard⟩, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rw [Sym2.mem_map] at hx; rcases hx with ⟨x', hx', rfl⟩
        exact Finset.mem_map.mpr ⟨x', heS x' hx', rfl⟩
      · intro y hy
        rw [Sym2.mem_map] at hy; rcases hy with ⟨y', hy', rfl⟩
        exact Finset.mem_map.mpr ⟨y', hfS y' hy', rfl⟩
      · intro x hx hxf
        rw [Sym2.mem_map] at hx hxf
        rcases hx with ⟨x₁, hx₁, rfl⟩
        rcases hxf with ⟨x₂, hx₂, heq⟩
        have := iso.injective heq
        subst this
        exact hdisj x₂ hx₁ hx₂
      · intro u hu
        rw [Finset.mem_map] at hu; rcases hu with ⟨u', hu', rfl⟩
        have hbij : ((S.map iso.toEquiv.toEmbedding).filter
            (fun v => H.Adj (iso.toEquiv.toEmbedding u') v)).card =
            (S.filter (fun v => G.Adj u' v)).card := by
          refine Finset.card_bij (fun v _ => iso.symm v) ?_ ?_ ?_
          · intro v hv
            rw [Finset.mem_filter, Finset.mem_map] at hv
            rcases hv with ⟨⟨v', hv', rfl⟩, hadj⟩
            rw [Finset.mem_filter]
            exact ⟨by simpa using hv', by simpa using (iso.map_rel_iff (a := u') (b := v')).mp hadj⟩
          · intro v₁ _ v₂ _ h; exact iso.symm.injective h
          · intro v hv
            rw [Finset.mem_filter] at hv
            refine ⟨iso v, ?_, by simp⟩
            rw [Finset.mem_filter, Finset.mem_map]
            exact ⟨⟨v, hv.1, rfl⟩, iso.map_rel_iff.mpr hv.2⟩
        rw [hbij]
        exact hdeg u' hu'
    · ext x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨w, ⟨v, hv, rfl⟩, heq⟩
        have : v = x := by simpa using heq
        rwa [← this]
      · intro hx
        exact ⟨iso x, ⟨x, hx, rfl⟩, by simp⟩

/-- Universe lifting for `ExactReciprocalStmt` from `Type 0` to arbitrary `Type u`. -/
theorem lift_exactReciprocal (h0 : ExactReciprocalStmt.{0}) : ExactReciprocalStmt.{u} := by
  intro V _ _ G _ Δ hΔ hmax Q hQsub hQclq
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H : SimpleGraph (Fin (Fintype.card V)) := transportGraph G e
  let iso : G ≃g H := isoTransport G e
  let Q' : Finset (Sym2 (Fin (Fintype.card V))) := Q.image (Sym2.map e)
  have hmap_inj : Function.Injective (Sym2.map e) := Sym2.map.injective e.injective
  have hQ'card : Q'.card = Q.card := Finset.card_image_of_injective Q hmap_inj
  have hHmax : H.maxDegree ≤ Δ := by rw [maxDegree_eq_of_iso iso]; exact hmax
  have hQ'sub : Q' ⊆ H.edgeFinset := by
    intro f hf
    rw [Finset.mem_image] at hf; rcases hf with ⟨f₀, hf₀, rfl⟩
    rw [SimpleGraph.mem_edgeFinset]
    exact (mem_edgeSet_map_iff iso f₀).mpr (SimpleGraph.mem_edgeFinset.mp (hQsub hf₀))
  have hQ'clq : ∀ f₁ ∈ Q', ∀ f₂ ∈ Q', ∃ a ∈ f₁, ∃ b ∈ f₂, H.Adj a b := by
    intro f₁ hf₁ f₂ hf₂
    rw [Finset.mem_image] at hf₁ hf₂
    rcases hf₁ with ⟨e₁, he₁, rfl⟩; rcases hf₂ with ⟨e₂, he₂, rfl⟩
    rcases hQclq e₁ he₁ e₂ he₂ with ⟨a, ha, b, hb, hab⟩
    exact ⟨e a, Sym2.mem_map.mpr ⟨a, ha, rfl⟩, e b, Sym2.mem_map.mpr ⟨b, hb, rfl⟩,
      iso.map_rel_iff.mpr hab⟩
  have hres := h0 H Δ hΔ hHmax Q' hQ'sub hQ'clq
  have hΦeq :
      (∑ f ∈ Q', (1 : ℝ) / ((5 / 2 : ℝ) * (Δ : ℝ) ^ 2 -
        ((H.edgeFinset.filter (fun g => ∃ a ∈ f, ∃ b ∈ g, H.Adj a b)).card : ℝ))) =
      (∑ f ∈ Q, (1 : ℝ) / ((5 / 2 : ℝ) * (Δ : ℝ) ^ 2 -
        ((G.edgeFinset.filter (fun g => ∃ a ∈ f, ∃ b ∈ g, G.Adj a b)).card : ℝ))) := by
    rw [Finset.sum_image (fun x _ y _ h => hmap_inj h)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hc : (H.edgeFinset.filter (fun g => ∃ a ∈ x.map e, ∃ b ∈ g, H.Adj a b)).card =
        (G.edgeFinset.filter (fun g => ∃ a ∈ x, ∃ b ∈ g, G.Adj a b)).card := by
      simpa [iso, isoTransport] using card_filter_edge_transport iso x
    rw [hc]
  have hBeq :
      (∑ v : Fin (Fintype.card V),
        (Q'.filter (fun f => v ∈ f)).card * (Δ - (Q'.filter (fun f => v ∈ f)).card)) =
      (∑ v : V,
        (Q.filter (fun f => v ∈ f)).card * (Δ - (Q.filter (fun f => v ∈ f)).card)) := by
    refine Fintype.sum_equiv e.symm _ _ fun w => ?_
    have hc : (Q'.filter (fun f => w ∈ f)).card = (Q.filter (fun f => e.symm w ∈ f)).card := by
      refine Finset.card_bij (fun f _ => f.map e.symm) ?_ ?_ ?_
      · intro f hf
        rw [Finset.mem_filter, Finset.mem_image] at hf
        rcases hf with ⟨⟨f₀, hf₀, rfl⟩, hwf⟩
        rw [Finset.mem_filter]
        refine ⟨by simpa [Sym2.map_map] using hf₀, ?_⟩
        rw [Sym2.mem_map] at hwf; rcases hwf with ⟨x, hx, rfl⟩
        simpa [Sym2.map_map] using hx
      · intro f₁ _ f₂ _ h
        have := congrArg (Sym2.map e) h; simpa [Sym2.map_map] using this
      · intro f hf
        rw [Finset.mem_filter] at hf
        refine ⟨f.map e, ?_, by simp [Sym2.map_map]⟩
        rw [Finset.mem_filter, Finset.mem_image]
        exact ⟨⟨f, hf.1, rfl⟩, Sym2.mem_map.mpr ⟨e.symm w, hf.2, by simp⟩⟩
    rw [hc]
  have hT3eq :
      ((Finset.univ : Finset (Fin (Fintype.card V))).powersetCard 3 |>.filter
        (fun t => ∀ x ∈ t, ∀ y ∈ t, x ≠ y → s(x, y) ∈ Q')).card =
      ((Finset.univ : Finset V).powersetCard 3 |>.filter
        (fun t => ∀ x ∈ t, ∀ y ∈ t, x ≠ y → s(x, y) ∈ Q)).card := by
    refine Finset.card_bij (fun t _ => t.map e.symm.toEmbedding) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter, Finset.mem_powersetCard] at ht ⊢
      refine ⟨⟨Finset.subset_univ _, by simpa using ht.1.2⟩, fun x hx y hy hxy => ?_⟩
      rw [Finset.mem_map] at hx hy
      rcases hx with ⟨x', hx', rfl⟩; rcases hy with ⟨y', hy', rfl⟩
      have hmem := ht.2 x' hx' y' hy' (fun h => hxy (congrArg e.symm h))
      rw [Finset.mem_image] at hmem; rcases hmem with ⟨f, hf, hfeq⟩
      have : s(e.symm.toEmbedding x', e.symm.toEmbedding y') = f := by
        have := congrArg (Sym2.map e.symm) hfeq
        simpa [Sym2.map_map] using this.symm
      rw [this]; exact hf
    · intro t₁ _ t₂ _ h
      ext w
      have := Finset.ext_iff.mp h (e.symm w)
      simpa [Finset.mem_map] using this
    · intro t ht
      rw [Finset.mem_filter, Finset.mem_powersetCard] at ht
      refine ⟨t.map e.toEmbedding, ?_, by ext x; simp⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, by simpa using ht.1.2⟩, fun x hx y hy hxy => ?_⟩
      rw [Finset.mem_map] at hx hy
      rcases hx with ⟨x', hx', rfl⟩; rcases hy with ⟨y', hy', rfl⟩
      exact Finset.mem_image.mpr ⟨s(x', y'), ht.2 x' hx' y' hy' (fun h => hxy (congrArg e h)), rfl⟩
  have hhQeq :
      (∑ t ∈ ((Finset.univ : Finset (Fin (Fintype.card V))).powersetCard 3 |>.filter
        (fun t => ∀ x ∈ t, ∀ y ∈ t, x ≠ y → H.Adj x y)),
        Nat.choose (Q'.filter (fun f => ∀ v ∈ f, v ∈ t)).card 2) =
      (∑ t ∈ ((Finset.univ : Finset V).powersetCard 3 |>.filter
        (fun t => ∀ x ∈ t, ∀ y ∈ t, x ≠ y → G.Adj x y)),
        Nat.choose (Q.filter (fun f => ∀ v ∈ f, v ∈ t)).card 2) := by
    refine Finset.sum_bij (fun t _ => t.map e.symm.toEmbedding) ?_ ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter, Finset.mem_powersetCard] at ht ⊢
      refine ⟨⟨Finset.subset_univ _, by simpa using ht.1.2⟩, fun x hx y hy hxy => ?_⟩
      rw [Finset.mem_map] at hx hy
      rcases hx with ⟨x', hx', rfl⟩; rcases hy with ⟨y', hy', rfl⟩
      exact iso.symm.map_rel_iff.mpr (ht.2 x' hx' y' hy' (fun h => hxy (congrArg e.symm h)))
    · intro t₁ _ t₂ _ h
      ext w
      have := Finset.ext_iff.mp h (e.symm w)
      simpa [Finset.mem_map] using this
    · intro t ht
      rw [Finset.mem_filter, Finset.mem_powersetCard] at ht
      refine ⟨t.map e.toEmbedding, ?_, by ext x; simp⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, by simpa using ht.1.2⟩, fun x hx y hy hxy => ?_⟩
      rw [Finset.mem_map] at hx hy
      rcases hx with ⟨x', hx', rfl⟩; rcases hy with ⟨y', hy', rfl⟩
      exact iso.map_rel_iff.mpr (ht.2 x' hx' y' hy' (fun h => hxy (congrArg e h)))
    · intro t _
      congr 1
      refine Finset.card_bij (fun f _ => f.map e.symm) ?_ ?_ ?_
      · intro f hf
        rw [Finset.mem_filter, Finset.mem_image] at hf
        rcases hf with ⟨⟨f₀, hf₀, rfl⟩, hft⟩
        rw [Finset.mem_filter]
        refine ⟨by simpa [Sym2.map_map] using hf₀, fun v hv => ?_⟩
        rw [Finset.mem_map]
        have hv' : e v ∈ f₀.map e := Sym2.mem_map.mpr ⟨v, by simpa [Sym2.map_map] using hv, rfl⟩
        exact ⟨e v, hft (e v) hv', by simp⟩
      · intro f₁ _ f₂ _ h
        have := congrArg (Sym2.map e) h; simpa [Sym2.map_map] using this
      · intro f hf
        rw [Finset.mem_filter] at hf
        refine ⟨f.map e, ?_, by simp [Sym2.map_map]⟩
        rw [Finset.mem_filter, Finset.mem_image]
        refine ⟨⟨f, hf.1, rfl⟩, fun v hv => ?_⟩
        rw [Sym2.mem_map] at hv; rcases hv with ⟨v', hv', rfl⟩
        have hmem := hf.2 v' hv'
        rw [Finset.mem_map] at hmem; rcases hmem with ⟨w, hw, hweq⟩
        have : e v' = w := by simpa using congrArg e hweq.symm
        rw [this]; exact hw
  have hcomp_iff :
      (Even Δ ∧ ∃ C : H.ConnectedComponent,
        (∀ f, f ∈ Q' ↔ f ∈ H.edgeFinset ∧ ∀ v ∈ f, v ∈ C.supp) ∧
        Nonempty (H.induce C.supp ≃g
          ({ Adj := fun (p q : ZMod 5 × Fin (Δ / 2)) => p.1 = q.1 + 1 ∨ q.1 = p.1 + 1
             symm := ⟨fun _ _ h => h.symm⟩
             loopless := ⟨fun p h => by
               rcases h with h | h <;>
               · have h1 : (1 : ZMod 5) = 0 := by linear_combination -h
                 exact absurd h1 (by decide)⟩ } :
            SimpleGraph (ZMod 5 × Fin (Δ / 2))))) ↔
      (Even Δ ∧ ∃ C : G.ConnectedComponent,
        (∀ f, f ∈ Q ↔ f ∈ G.edgeFinset ∧ ∀ v ∈ f, v ∈ C.supp) ∧
        Nonempty (G.induce C.supp ≃g
          ({ Adj := fun (p q : ZMod 5 × Fin (Δ / 2)) => p.1 = q.1 + 1 ∨ q.1 = p.1 + 1
             symm := ⟨fun _ _ h => h.symm⟩
             loopless := ⟨fun p h => by
               rcases h with h | h <;>
               · have h1 : (1 : ZMod 5) = 0 := by linear_combination -h
                 exact absurd h1 (by decide)⟩ } :
            SimpleGraph (ZMod 5 × Fin (Δ / 2))))) := by
    constructor
    · rintro ⟨hEv, C, hQ'C, ⟨hiso⟩⟩
      let C₀ : G.ConnectedComponent := C.map iso.symm.toHom
      refine ⟨hEv, C₀, ?_, ⟨(isoComponentInduce iso.symm C).symm.trans hiso⟩⟩
      intro f
      have hmem : f ∈ Q ↔ f.map e ∈ Q' := by
        constructor
        · intro hf; exact Finset.mem_image.mpr ⟨f, hf, rfl⟩
        · intro hf; rw [Finset.mem_image] at hf; rcases hf with ⟨f₀, hf₀, heq⟩
          rw [← hmap_inj heq]; exact hf₀
      rw [hmem, hQ'C, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
      constructor
      · rintro ⟨hfH, hsupp⟩
        refine ⟨(mem_edgeSet_map_iff iso f).mp hfH, fun v hv => ?_⟩
        have hv' : e v ∈ C.supp := hsupp (e v) (Sym2.mem_map.mpr ⟨v, hv, rfl⟩)
        change G.connectedComponentMk v = C.map iso.symm.toHom
        have h1 : (H.connectedComponentMk (e v)).map iso.symm.toHom = C.map iso.symm.toHom :=
          congrArg (SimpleGraph.ConnectedComponent.map iso.symm.toHom) hv'
        change G.connectedComponentMk (iso.symm (e v)) = C.map iso.symm.toHom at h1
        simpa [iso, isoTransport] using h1
      · rintro ⟨hfG, hsupp⟩
        refine ⟨(mem_edgeSet_map_iff iso f).mpr hfG, fun w hw => ?_⟩
        rw [Sym2.mem_map] at hw; rcases hw with ⟨v, hv, rfl⟩
        have hv' : G.connectedComponentMk v = C.map iso.symm.toHom := hsupp v hv
        have h1 := congrArg (SimpleGraph.ConnectedComponent.map iso.toHom) hv'
        rw [SimpleGraph.ConnectedComponent.map_comp] at h1
        have hcomp : iso.toHom.comp iso.symm.toHom = SimpleGraph.Hom.id :=
          DFunLike.ext _ _ (fun x => iso.apply_symm_apply x)
        rw [hcomp, SimpleGraph.ConnectedComponent.map_id] at h1
        exact h1
    · rintro ⟨hEv, C, hQC, ⟨hiso⟩⟩
      let C' : H.ConnectedComponent := C.map iso.toHom
      refine ⟨hEv, C', ?_, ⟨(isoComponentInduce iso C).symm.trans hiso⟩⟩
      intro f
      have hmem : f ∈ Q' ↔ f.map e.symm ∈ Q := by
        constructor
        · intro hf; rw [Finset.mem_image] at hf; rcases hf with ⟨f₀, hf₀, rfl⟩
          simpa [Sym2.map_map] using hf₀
        · intro hf; exact Finset.mem_image.mpr ⟨f.map e.symm, hf, by simp [Sym2.map_map]⟩
      rw [hmem, hQC, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
      constructor
      · rintro ⟨hfG, hsupp⟩
        refine ⟨(mem_edgeSet_map_iff iso.symm f).mp hfG, fun w hw => ?_⟩
        have hv' : G.connectedComponentMk (e.symm w) = C :=
          hsupp (e.symm w) (Sym2.mem_map.mpr ⟨w, hw, rfl⟩)
        have h1 := congrArg (SimpleGraph.ConnectedComponent.map iso.toHom) hv'
        change H.connectedComponentMk (iso (e.symm w)) = C' at h1
        simpa [iso, isoTransport] using h1
      · rintro ⟨hfH, hsupp⟩
        refine ⟨(mem_edgeSet_map_iff iso.symm f).mpr hfH, fun v hv => ?_⟩
        rw [Sym2.mem_map] at hv; rcases hv with ⟨w, hw, rfl⟩
        have hw' : H.connectedComponentMk w = C.map iso.toHom := hsupp w hw
        have h1 := congrArg (SimpleGraph.ConnectedComponent.map iso.symm.toHom) hw'
        rw [SimpleGraph.ConnectedComponent.map_comp] at h1
        have hcomp : iso.symm.toHom.comp iso.toHom = SimpleGraph.Hom.id :=
          DFunLike.ext _ _ (fun x => iso.symm_apply_apply x)
        rw [hcomp, SimpleGraph.ConnectedComponent.map_id] at h1
        exact h1
  rcases hres with ⟨h1, h2, h3, h4, h5⟩
  refine ⟨by rw [← hΦeq]; convert h1, by rwa [← hQ'card], ?_, ?_, ?_⟩
  · intro hpos
    have hpos' : 0 < Q'.card := by rwa [hQ'card]
    rcases h3 hpos' with ⟨h3a, h3b, h3c, h3d⟩
    dsimp only at h3a h3b h3c h3d ⊢
    have hδ_eq :
        (((∑ v : Fin (Fintype.card V),
            (Q'.filter (fun f => v ∈ f)).card * (Δ - (Q'.filter (fun f => v ∈ f)).card) : ℕ) : ℝ) +
          6 * (((Finset.univ : Finset (Fin (Fintype.card V))).powersetCard 3 |>.filter
            (fun t => ∀ x ∈ t, ∀ y ∈ t, x ≠ y → s(x, y) ∈ Q')).card : ℝ)) /
          (2 * (Q'.card : ℝ) * (Δ : ℝ)) =
        (((∑ v : V,
            (Q.filter (fun f => v ∈ f)).card * (Δ - (Q.filter (fun f => v ∈ f)).card) : ℕ) : ℝ) +
          6 * (((Finset.univ : Finset V).powersetCard 3 |>.filter
            (fun t => ∀ x ∈ t, ∀ y ∈ t, x ≠ y → s(x, y) ∈ Q)).card : ℝ)) /
          (2 * (Q.card : ℝ) * (Δ : ℝ)) := by
      rw [hQ'card]
      congr 2
      · exact_mod_cast hBeq
      · congr 1; exact_mod_cast hT3eq
    have hhQ_r :
        ((∑ t ∈ ((Finset.univ : Finset (Fin (Fintype.card V))).powersetCard 3 |>.filter
            (fun t => ∀ x ∈ t, ∀ y ∈ t, x ≠ y → H.Adj x y)),
            Nat.choose (Q'.filter (fun f => ∀ v ∈ f, v ∈ t)).card 2 : ℕ) : ℝ) =
        ((∑ t ∈ ((Finset.univ : Finset V).powersetCard 3 |>.filter
            (fun t => ∀ x ∈ t, ∀ y ∈ t, x ≠ y → G.Adj x y)),
            Nat.choose (Q.filter (fun f => ∀ v ∈ f, v ∈ t)).card 2 : ℕ) : ℝ) := by
      exact_mod_cast hhQeq
    refine ⟨⟨?_, ?_⟩, ?_, ?_, fun w => ?_⟩
    · rw [← hδ_eq, ← hhQ_r, ← hQ'card]; convert h3a.1
    · rw [← hδ_eq]; convert h3a.2
    · rw [← hδ_eq, ← hQ'card]; convert h3b
    · rw [← hδ_eq, ← hΦeq]; convert h3c
    · let w' : Sym2 (Fin (Fintype.card V)) → ℝ := fun f => w (f.map e.symm)
      have h3dw := h3d w'
      have hsum1 : ∑ f ∈ Q', w' f = ∑ f ∈ Q, w f := by
        rw [Finset.sum_image (fun x _ y _ h => hmap_inj h)]
        refine Finset.sum_congr rfl fun x _ => by simp [w', Sym2.map_map]
      have hsum2 :
          ∑ f ∈ Q', ((5 / 2 : ℝ) * (Δ : ℝ) ^ 2 -
              ((H.edgeFinset.filter (fun g => ∃ a ∈ f, ∃ b ∈ g, H.Adj a b)).card : ℝ)) *
              (w' f) ^ 2 =
          ∑ f ∈ Q, ((5 / 2 : ℝ) * (Δ : ℝ) ^ 2 -
              ((G.edgeFinset.filter (fun g => ∃ a ∈ f, ∃ b ∈ g, G.Adj a b)).card : ℝ)) *
              (w f) ^ 2 := by
        rw [Finset.sum_image (fun x _ y _ h => hmap_inj h)]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hc : (H.edgeFinset.filter (fun g => ∃ a ∈ x.map e, ∃ b ∈ g, H.Adj a b)).card =
            (G.edgeFinset.filter (fun g => ∃ a ∈ x, ∃ b ∈ g, G.Adj a b)).card := by
          simpa [iso, isoTransport] using card_filter_edge_transport iso x
        rw [hc]
        simp [w', Sym2.map_map]
      rw [← hsum1, ← hsum2, ← hδ_eq]
      convert h3dw
  · rw [← hΦeq, ← hcomp_iff]; convert h4
  · rw [← hQ'card, ← hcomp_iff]; exact h5

/-- Universe lifting for `InducedC5WeightedStmt` from `Type 0` to arbitrary `Type u`. -/
theorem lift_inducedC5Weighted (h0 : InducedC5WeightedStmt.{0}) : InducedC5WeightedStmt.{u} := by
  intro V _ _ G _ Δ hΔ hmax Q hQsub hQclq w hw hZ
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H : SimpleGraph (Fin (Fintype.card V)) := transportGraph G e
  let iso : G ≃g H := isoTransport G e
  let Q' : Finset (Sym2 (Fin (Fintype.card V))) := Q.image (Sym2.map e)
  let w' : Sym2 (Fin (Fintype.card V)) → ℝ := fun f => w (f.map e.symm)
  have hmap_inj : Function.Injective (Sym2.map e) := Sym2.map.injective e.injective
  have hHmax : H.maxDegree ≤ Δ := by rw [maxDegree_eq_of_iso iso]; exact hmax
  have hQ'sub : Q' ⊆ H.edgeFinset := by
    intro f hf; rw [Finset.mem_image] at hf; rcases hf with ⟨f₀, hf₀, rfl⟩
    rw [SimpleGraph.mem_edgeFinset]
    exact (mem_edgeSet_map_iff iso f₀).mpr (SimpleGraph.mem_edgeFinset.mp (hQsub hf₀))
  have hQ'clq : ∀ f₁ ∈ Q', ∀ f₂ ∈ Q', ∃ a ∈ f₁, ∃ b ∈ f₂, H.Adj a b := by
    intro f₁ hf₁ f₂ hf₂
    rw [Finset.mem_image] at hf₁ hf₂
    rcases hf₁ with ⟨e₁, he₁, rfl⟩; rcases hf₂ with ⟨e₂, he₂, rfl⟩
    rcases hQclq e₁ he₁ e₂ he₂ with ⟨a, ha, b, hb, hab⟩
    exact ⟨e a, Sym2.mem_map.mpr ⟨a, ha, rfl⟩, e b, Sym2.mem_map.mpr ⟨b, hb, rfl⟩,
      iso.map_rel_iff.mpr hab⟩
  have hw' : ∀ f ∈ Q', 0 ≤ w' f := by
    intro f hf; rw [Finset.mem_image] at hf; rcases hf with ⟨f₀, hf₀, rfl⟩
    simpa [w', Sym2.map_map] using hw f₀ hf₀
  have hWeq : ∑ f ∈ Q', w' f = ∑ f ∈ Q, w f := by
    rw [Finset.sum_image (fun x _ y _ h => hmap_inj h)]
    refine Finset.sum_congr rfl fun x _ => by simp [w', Sym2.map_map]
  have hZeq : ∑ f ∈ Q', (w' f) ^ 2 = ∑ f ∈ Q, (w f) ^ 2 := by
    rw [Finset.sum_image (fun x _ y _ h => hmap_inj h)]
    refine Finset.sum_congr rfl fun x _ => by simp [w', Sym2.map_map]
  have hZ' : 0 < ∑ f ∈ Q', (w' f) ^ 2 := by rwa [hZeq]
  have hres := h0 H Δ hΔ hHmax Q' hQ'sub hQ'clq w' hw' hZ'
  dsimp only at hres ⊢
  have hγeq :
      ∑ f ∈ Q', (2 * (Δ : ℝ) ^ 2 -
          ((H.edgeFinset.filter (fun g => ∃ a ∈ f, ∃ b ∈ g, H.Adj a b)).card : ℝ)) * (w' f) ^ 2 =
      ∑ f ∈ Q, (2 * (Δ : ℝ) ^ 2 -
          ((G.edgeFinset.filter (fun g => ∃ a ∈ f, ∃ b ∈ g, G.Adj a b)).card : ℝ)) * (w f) ^ 2 := by
    rw [Finset.sum_image (fun x _ y _ h => hmap_inj h)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hc : (H.edgeFinset.filter (fun g => ∃ a ∈ x.map e, ∃ b ∈ g, H.Adj a b)).card =
        (G.edgeFinset.filter (fun g => ∃ a ∈ x, ∃ b ∈ g, G.Adj a b)).card := by
      simpa [iso, isoTransport] using card_filter_edge_transport iso x
    rw [hc]
    simp [w', Sym2.map_map]
  have hCsum :
      ∑ f₁ ∈ Q', ∑ f₂ ∈ Q',
        ((((Finset.univ : Finset (Fin (Fintype.card V))).powersetCard 5 |>.filter (fun S =>
          (∀ x ∈ f₁, x ∈ S) ∧ (∀ y ∈ f₂, y ∈ S) ∧ (∀ x ∈ f₁, x ∉ f₂) ∧
          (∀ u ∈ S, (S.filter (fun v => H.Adj u v)).card = 2))).card : ℝ) * w' f₁ * w' f₂) =
      ∑ f₁ ∈ Q, ∑ f₂ ∈ Q,
        ((((Finset.univ : Finset V).powersetCard 5 |>.filter (fun S =>
          (∀ x ∈ f₁, x ∈ S) ∧ (∀ y ∈ f₂, y ∈ S) ∧ (∀ x ∈ f₁, x ∉ f₂) ∧
          (∀ u ∈ S, (S.filter (fun v => G.Adj u v)).card = 2))).card : ℝ) * w f₁ * w f₂) := by
    rw [Finset.sum_image (fun x _ y _ h => hmap_inj h)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_image (fun a _ b _ h => hmap_inj h)]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hc : ((Finset.univ : Finset (Fin (Fintype.card V))).powersetCard 5 |>.filter (fun S =>
        (∀ x_1 ∈ x.map e, x_1 ∈ S) ∧ (∀ y_1 ∈ y.map e, y_1 ∈ S) ∧ (∀ x_1 ∈ x.map e, x_1 ∉ y.map e) ∧
        (∀ u ∈ S, (S.filter (fun v => H.Adj u v)).card = 2))).card =
      ((Finset.univ : Finset V).powersetCard 5 |>.filter (fun S =>
        (∀ x_1 ∈ x, x_1 ∈ S) ∧ (∀ y_1 ∈ y, y_1 ∈ S) ∧ (∀ x_1 ∈ x, x_1 ∉ y) ∧
        (∀ u ∈ S, (S.filter (fun v => G.Adj u v)).card = 2))).card := by
      simpa [iso, isoTransport] using card_C_ef_transport iso x y
    rw [hc]
    simp [w', Sym2.map_map]
  rw [← hWeq, ← hZeq, ← hγeq, ← hCsum]
  convert hres

/-- Universe lifting for `InducedC5FreeReciprocalStmt` from `Type 0` to arbitrary `Type u`. -/
theorem lift_inducedC5FreeReciprocal (h0 : InducedC5FreeReciprocalStmt.{0}) :
    InducedC5FreeReciprocalStmt.{u} := by
  intro V _ _ G _ Δ hΔ hmax hnoC5 Q hQsub hQclq
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H : SimpleGraph (Fin (Fintype.card V)) := transportGraph G e
  let iso : G ≃g H := isoTransport G e
  let Q' : Finset (Sym2 (Fin (Fintype.card V))) := Q.image (Sym2.map e)
  have hmap_inj : Function.Injective (Sym2.map e) := Sym2.map.injective e.injective
  have hHmax : H.maxDegree ≤ Δ := by rw [maxDegree_eq_of_iso iso]; exact hmax
  have hnoC5' : ∀ S ∈ (Finset.univ : Finset (Fin (Fintype.card V))).powersetCard 5,
      ¬ ∀ u ∈ S, (S.filter (fun v => H.Adj u v)).card = 2 := by
    intro S hS hdeg
    let S₀ : Finset V := S.map e.symm.toEmbedding
    have hS₀ : S₀ ∈ (Finset.univ : Finset V).powersetCard 5 := by
      rw [Finset.mem_powersetCard] at hS ⊢
      exact ⟨Finset.subset_univ _, by simpa [S₀] using hS.2⟩
    refine hnoC5 S₀ hS₀ fun u hu => ?_
    rw [Finset.mem_map] at hu; rcases hu with ⟨u', hu', rfl⟩
    have hbij : (S₀.filter (fun v => G.Adj (e.symm u') v)).card =
        (S.filter (fun v => H.Adj u' v)).card := by
      refine Finset.card_bij (fun v _ => e v) ?_ ?_ ?_
      · intro v hv
        rw [Finset.mem_filter, Finset.mem_map] at hv
        rcases hv with ⟨⟨v', hv', rfl⟩, hadj⟩
        rw [Finset.mem_filter]
        exact ⟨by simpa using hv', by simpa using iso.symm.map_rel_iff.mp hadj⟩
      · intro v₁ _ v₂ _ h; exact e.injective h
      · intro v hv
        rw [Finset.mem_filter] at hv
        refine ⟨e.symm v, ?_, by simp⟩
        rw [Finset.mem_filter, Finset.mem_map]
        exact ⟨⟨v, hv.1, rfl⟩, iso.symm.map_rel_iff.mpr hv.2⟩
    change (S₀.filter (fun v => G.Adj (e.symm u') v)).card = 2
    rw [hbij]
    exact hdeg u' hu'
  have hQ'sub : Q' ⊆ H.edgeFinset := by
    intro f hf; rw [Finset.mem_image] at hf; rcases hf with ⟨f₀, hf₀, rfl⟩
    rw [SimpleGraph.mem_edgeFinset]
    exact (mem_edgeSet_map_iff iso f₀).mpr (SimpleGraph.mem_edgeFinset.mp (hQsub hf₀))
  have hQ'clq : ∀ f₁ ∈ Q', ∀ f₂ ∈ Q', ∃ a ∈ f₁, ∃ b ∈ f₂, H.Adj a b := by
    intro f₁ hf₁ f₂ hf₂
    rw [Finset.mem_image] at hf₁ hf₂
    rcases hf₁ with ⟨e₁, he₁, rfl⟩; rcases hf₂ with ⟨e₂, he₂, rfl⟩
    rcases hQclq e₁ he₁ e₂ he₂ with ⟨a, ha, b, hb, hab⟩
    exact ⟨e a, Sym2.mem_map.mpr ⟨a, ha, rfl⟩, e b, Sym2.mem_map.mpr ⟨b, hb, rfl⟩,
      iso.map_rel_iff.mpr hab⟩
  rcases h0 H Δ hΔ hHmax hnoC5' Q' hQ'sub hQ'clq with ⟨h1, h2⟩
  have hΦeq :
      ∑ f ∈ Q', (1 : ℝ) / ((2 * (12216587065 / 10000000000 : ℝ)) * (Δ : ℝ) ^ 2 -
          ((H.edgeFinset.filter (fun g => ∃ a ∈ f, ∃ b ∈ g, H.Adj a b)).card : ℝ)) =
      ∑ f ∈ Q, (1 : ℝ) / ((2 * (12216587065 / 10000000000 : ℝ)) * (Δ : ℝ) ^ 2 -
          ((G.edgeFinset.filter (fun g => ∃ a ∈ f, ∃ b ∈ g, G.Adj a b)).card : ℝ)) := by
    rw [Finset.sum_image (fun x _ y _ h => hmap_inj h)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hc : (H.edgeFinset.filter (fun g => ∃ a ∈ x.map e, ∃ b ∈ g, H.Adj a b)).card =
        (G.edgeFinset.filter (fun g => ∃ a ∈ x, ∃ b ∈ g, G.Adj a b)).card := by
      simpa [iso, isoTransport] using card_filter_edge_transport iso x
    rw [hc]
  refine ⟨by rw [← hΦeq]; convert h1, by rwa [← Finset.card_image_of_injective Q hmap_inj]⟩

/-- Universe lifting for `InducedC5CoverReciprocalStmt` from `Type 0` to arbitrary `Type u`. -/
theorem lift_inducedC5CoverReciprocal (h0 : InducedC5CoverReciprocalStmt.{0}) :
    InducedC5CoverReciprocalStmt.{u} := by
  intro V _ _ G _ Δ r hΔ hmax R hRsub hRdeg hRhit
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H : SimpleGraph (Fin (Fintype.card V)) := transportGraph G e
  let iso : G ≃g H := isoTransport G e
  let R' : Finset (Sym2 (Fin (Fintype.card V))) := R.image (Sym2.map e)
  have hmap_inj : Function.Injective (Sym2.map e) := Sym2.map.injective e.injective
  have hHmax : H.maxDegree ≤ Δ := by rw [maxDegree_eq_of_iso iso]; exact hmax
  have hR'sub : R' ⊆ H.edgeFinset := by
    intro f hf; rw [Finset.mem_image] at hf; rcases hf with ⟨f₀, hf₀, rfl⟩
    rw [SimpleGraph.mem_edgeFinset]
    exact (mem_edgeSet_map_iff iso f₀).mpr (SimpleGraph.mem_edgeFinset.mp (hRsub hf₀))
  have hR'deg : ∀ w : Fin (Fintype.card V), (R'.filter (fun f => w ∈ f)).card ≤ r := by
    intro w
    have hc : (R'.filter (fun f => w ∈ f)).card = (R.filter (fun f => e.symm w ∈ f)).card := by
      refine Finset.card_bij (fun f _ => f.map e.symm) ?_ ?_ ?_
      · intro f hf
        rw [Finset.mem_filter, Finset.mem_image] at hf
        rcases hf with ⟨⟨f₀, hf₀, rfl⟩, hwf⟩
        rw [Finset.mem_filter]
        refine ⟨by simpa [Sym2.map_map] using hf₀, ?_⟩
        rw [Sym2.mem_map] at hwf; rcases hwf with ⟨x, hx, rfl⟩
        simpa [Sym2.map_map] using hx
      · intro f₁ _ f₂ _ h
        have := congrArg (Sym2.map e) h; simpa [Sym2.map_map] using this
      · intro f hf
        rw [Finset.mem_filter] at hf
        refine ⟨f.map e, ?_, by simp [Sym2.map_map]⟩
        rw [Finset.mem_filter, Finset.mem_image]
        exact ⟨⟨f, hf.1, rfl⟩, Sym2.mem_map.mpr ⟨e.symm w, hf.2, by simp⟩⟩
    rw [hc]; exact hRdeg (e.symm w)
  have hR'hit : ∀ S ∈ (Finset.univ : Finset (Fin (Fintype.card V))).powersetCard 5,
      (∀ u ∈ S, (S.filter (fun v => H.Adj u v)).card = 2) →
      ∃ f ∈ R', ∀ x ∈ f, x ∈ S := by
    intro S hS hdeg
    let S₀ : Finset V := S.map e.symm.toEmbedding
    have hS₀ : S₀ ∈ (Finset.univ : Finset V).powersetCard 5 := by
      rw [Finset.mem_powersetCard] at hS ⊢
      exact ⟨Finset.subset_univ _, by simpa [S₀] using hS.2⟩
    have hdeg₀ : ∀ u ∈ S₀, (S₀.filter (fun v => G.Adj u v)).card = 2 := by
      intro u hu
      rw [Finset.mem_map] at hu; rcases hu with ⟨u', hu', rfl⟩
      have hbij : (S₀.filter (fun v => G.Adj (e.symm u') v)).card =
          (S.filter (fun v => H.Adj u' v)).card := by
        refine Finset.card_bij (fun v _ => e v) ?_ ?_ ?_
        · intro v hv
          rw [Finset.mem_filter, Finset.mem_map] at hv
          rcases hv with ⟨⟨v', hv', rfl⟩, hadj⟩
          rw [Finset.mem_filter]
          exact ⟨by simpa using hv', by simpa using iso.symm.map_rel_iff.mp hadj⟩
        · intro v₁ _ v₂ _ h; exact e.injective h
        · intro v hv
          rw [Finset.mem_filter] at hv
          refine ⟨e.symm v, ?_, by simp⟩
          rw [Finset.mem_filter, Finset.mem_map]
          exact ⟨⟨v, hv.1, rfl⟩, iso.symm.map_rel_iff.mpr hv.2⟩
      change (S₀.filter (fun v => G.Adj (e.symm u') v)).card = 2
      rw [hbij]; exact hdeg u' hu'
    rcases hRhit S₀ hS₀ hdeg₀ with ⟨f₀, hf₀, hf₀S⟩
    refine ⟨f₀.map e, Finset.mem_image.mpr ⟨f₀, hf₀, rfl⟩, fun x hx => ?_⟩
    rw [Sym2.mem_map] at hx; rcases hx with ⟨x', hx', rfl⟩
    have := hf₀S x' hx'
    rw [Finset.mem_map] at this; rcases this with ⟨w, hw, hweq⟩
    have : e x' = w := by simpa using congrArg e hweq.symm
    rw [this]; exact hw
  rcases h0 H Δ r hΔ hHmax R' hR'sub hR'deg hR'hit with ⟨h1, h2, h3⟩
  refine ⟨fun Q hQsub hQclq => ?_, h2, h3⟩
  let Q' : Finset (Sym2 (Fin (Fintype.card V))) := Q.image (Sym2.map e)
  have hQ'sub : Q' ⊆ H.edgeFinset \ R' := by
    intro f hf; rw [Finset.mem_image] at hf; rcases hf with ⟨f₀, hf₀, rfl⟩
    have hf₀s := hQsub hf₀
    rw [Finset.mem_sdiff] at hf₀s ⊢
    refine ⟨SimpleGraph.mem_edgeFinset.mpr
      ((mem_edgeSet_map_iff iso f₀).mpr (SimpleGraph.mem_edgeFinset.mp hf₀s.1)), ?_⟩
    intro hmem
    rw [Finset.mem_image] at hmem; rcases hmem with ⟨f₁, hf₁, heq⟩
    have hfeq : f₁ = f₀ := hmap_inj heq
    subst hfeq
    exact hf₀s.2 hf₁
  have hQ'clq : ∀ f₁ ∈ Q', ∀ f₂ ∈ Q', ∃ a ∈ f₁, ∃ b ∈ f₂, H.Adj a b := by
    intro f₁ hf₁ f₂ hf₂
    rw [Finset.mem_image] at hf₁ hf₂
    rcases hf₁ with ⟨e₁, he₁, rfl⟩; rcases hf₂ with ⟨e₂, he₂, rfl⟩
    rcases hQclq e₁ he₁ e₂ he₂ with ⟨a, ha, b, hb, hab⟩
    exact ⟨e a, Sym2.mem_map.mpr ⟨a, ha, rfl⟩, e b, Sym2.mem_map.mpr ⟨b, hb, rfl⟩,
      iso.map_rel_iff.mpr hab⟩
  have h1' := h1 Q' hQ'sub hQ'clq
  have hΦeq :
      ∑ f ∈ Q', (1 : ℝ) / ((2 * (1 + (1 / 4 : ℝ) *
        min ((886634826 / 1000000000 : ℝ) + 9 * (3 * (r : ℝ) / (Δ : ℝ)))
            ((896893636 / 1000000000 : ℝ) + (28 / 5 : ℝ) * (3 * (r : ℝ) / (Δ : ℝ))))) *
        (Δ : ℝ) ^ 2 -
        ((H.edgeFinset.filter (fun g => ∃ a ∈ f, ∃ b ∈ g, H.Adj a b)).card : ℝ)) =
      ∑ f ∈ Q, (1 : ℝ) / ((2 * (1 + (1 / 4 : ℝ) *
        min ((886634826 / 1000000000 : ℝ) + 9 * (3 * (r : ℝ) / (Δ : ℝ)))
            ((896893636 / 1000000000 : ℝ) + (28 / 5 : ℝ) * (3 * (r : ℝ) / (Δ : ℝ))))) *
        (Δ : ℝ) ^ 2 -
        ((G.edgeFinset.filter (fun g => ∃ a ∈ f, ∃ b ∈ g, G.Adj a b)).card : ℝ)) := by
    rw [Finset.sum_image (fun x _ y _ h => hmap_inj h)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hc : (H.edgeFinset.filter (fun g => ∃ a ∈ x.map e, ∃ b ∈ g, H.Adj a b)).card =
        (G.edgeFinset.filter (fun g => ∃ a ∈ x, ∃ b ∈ g, G.Adj a b)).card := by
      simpa [iso, isoTransport] using card_filter_edge_transport iso x
    rw [hc]
  rw [← hΦeq]
  convert h1'

end ErdosNesetril.SpecGate

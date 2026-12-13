module

public import ErdosNesetril.MainTheorem
public import ErdosNesetril.InducedC5Deduction
import Mathlib.Tactic

@[expose] public section

/-!
# Erdős–Nešetřil Strong Clique Reciprocal Inequality, Rigidity, and Induced Five-Cycles

Root entry module exporting all four universe-polymorphic main theorems (`V : Type u`) and
their definitional `rfl` Spec-Gates against raw Mathlib `SimpleGraph`:

1. `erdos_nesetril_exact_reciprocal` — Theorem 1 (exact `5Δ²/4` reciprocal bound, cardinality
   bound, defect bounds, quantitative stability, weighted form, and balanced `C₅`-blow-up rigidity).
2. `erdos_nesetril_induced_c5_weighted` — Theorem 3(a) (both induced-five-cycle weighted quadratic
   inequalities).
3. `erdos_nesetril_induced_c5_free` — Theorem 3(b) part 1 (induced-`C₅`-free reciprocal & clique
   bound `1.2216587065`).
4. `erdos_nesetril_induced_c5_cover` — Theorem 3(b) part 2 (edge-cover reciprocal bound on
   `E(G) \ R` and strict `< 5/4` for `r ≤ Δ/241`).

*(Note: Section 6's probabilistic moving-holes coloring transfer remains prose-only.)*
-/

namespace ErdosNesetril

universe u

/-- Definitional `rfl` Spec-Gate for Theorem 1 (`ExactReciprocalStmt`). -/
theorem spec_gate_rfl_exact_reciprocal :
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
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
                SimpleGraph (ZMod 5 × Fin (Δ / 2))))))) =
    SpecGate.ExactReciprocalStmt.{u} := rfl

/-- Definitional `rfl` Spec-Gate for Theorem 3(a) (`InducedC5WeightedStmt`). -/
theorem spec_gate_rfl_induced_c5_weighted :
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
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
                  ((896893636 / 1000000000 : ℝ) + (28 / 5 : ℝ) * η)) =
    SpecGate.InducedC5WeightedStmt.{u} := rfl

/-- Definitional `rfl` Spec-Gate for Theorem 3(b) part 1 (`InducedC5FreeReciprocalStmt`). -/
theorem spec_gate_rfl_induced_c5_free :
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (Δ : ℕ), 1 ≤ Δ → G.maxDegree ≤ Δ →
      (∀ S ∈ (Finset.univ : Finset V).powersetCard 5,
        ¬ ∀ u ∈ S, (S.filter (fun v => G.Adj u v)).card = 2) →
      ∀ (Q : Finset (Sym2 V)), Q ⊆ G.edgeFinset →
        (∀ e ∈ Q, ∀ f ∈ Q, ∃ a ∈ e, ∃ b ∈ f, G.Adj a b) →
        (∑ e ∈ Q, (1 : ℝ) / ((2 * (12216587065 / 10000000000 : ℝ)) * (Δ : ℝ) ^ 2 -
            ((G.edgeFinset.filter (fun f => ∃ a ∈ e, ∃ b ∈ f, G.Adj a b)).card : ℝ)) ≤ 1) ∧
        (Q.card ≤ (12216587065 * Δ ^ 2) / 10000000000)) =
    SpecGate.InducedC5FreeReciprocalStmt.{u} := rfl

/-- Definitional `rfl` Spec-Gate for Theorem 3(b) part 2 (`InducedC5CoverReciprocalStmt`). -/
theorem spec_gate_rfl_induced_c5_cover :
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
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
        (241 * r ≤ Δ → c * (Δ : ℝ) ^ 2 + 2 * (r : ℝ) * (Δ : ℝ) < (5 / 4 : ℝ) * (Δ : ℝ) ^ 2)) =
    SpecGate.InducedC5CoverReciprocalStmt.{u} := rfl

end ErdosNesetril

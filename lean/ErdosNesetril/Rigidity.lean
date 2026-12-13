module

public import ErdosNesetril.RegularCompletion
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

@[expose] public section

/-!
# Section 4.2: Balanced Five-Cycle Blow-Up Rigidity

Proves both directions of the exact equality characterization in Theorem 1:
* `balancedC5Blowup`: the graph on `ZMod 5 × Fin a` with `(i, x) ~ (j, y) ↔ i = j + 1 ∨ j = i + 1`.
* `rigidity_converse`: if `Even Δ`, `Q` is the full edge set of a connected component `C`, and
  `G.induce C.supp ≃g balancedC5Blowup (Δ / 2)`, then `Phi G Δ Q (5 / 4) = 1` and
  `4 * Q.card = 5 * Δ ^ 2`.
* `rigidity_forward`: conversely, if `δ_Q = 0` (which follows from either `Phi G Δ Q (5 / 4) = 1`
  or `4 * Q.card = 5 * Δ ^ 2` via `eq:stability`) AND `Q.card > 0` AND
  `(Phi G Δ Q (5 / 4) = 1 ∨ 4 * Q.card = 5 * Δ ^ 2)`, then `Even Δ` and `Q` is the full edge set
  of a connected component isomorphic to `balancedC5Blowup (Δ / 2)`.
-/

namespace ErdosNesetril

/-- Balanced blow-up of the five-cycle with part size `a`. -/
def balancedC5Blowup (a : ℕ) : SimpleGraph (ZMod 5 × Fin a) where
  Adj p q := p.1 = q.1 + 1 ∨ q.1 = p.1 + 1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun p h => by
    rcases h with h | h <;>
    · have h1 : (1 : ZMod 5) = 0 := by linear_combination -h
      exact absurd h1 (by decide)⟩

instance instDecidableRelBalancedC5 (a : ℕ) : DecidableRel (balancedC5Blowup a).Adj :=
  fun p q => inferInstanceAs (Decidable (p.1 = q.1 + 1 ∨ q.1 = p.1 + 1))

private lemma zmod5_edges_linked (i j : ZMod 5) :
    ((i = j + 1 ∨ j = i + 1) ∨ (i = (j + 1) + 1 ∨ (j + 1) = i + 1)) ∨
    (((i + 1) = j + 1 ∨ j = (i + 1) + 1) ∨ ((i + 1) = (j + 1) + 1 ∨ (j + 1) = (i + 1) + 1)) := by
  decide +revert

private lemma zmod5_ne_add_one (i : ZMod 5) : i ≠ i + 1 := by
  decide +revert

private lemma zmod5_add_two_ne (i : ZMod 5) : i + 1 + 1 ≠ i := by
  decide +revert

/-- Cardinality of the edge set of `balancedC5Blowup a` is `5 * a ^ 2`. -/
lemma card_edgeFinset_balancedC5 (a : ℕ) :
    (balancedC5Blowup a).edgeFinset.card = 5 * a ^ 2 := by
  have hbij : (balancedC5Blowup a).edgeFinset.card =
      (Finset.univ : Finset (ZMod 5 × Fin a × Fin a)).card := by
    symm
    refine Finset.card_bij (fun (t : ZMod 5 × Fin a × Fin a) _ =>
        s((t.1, t.2.1), (t.1 + 1, t.2.2))) ?_ ?_ ?_
    · intro ⟨i, x, y⟩ _
      rw [SimpleGraph.mem_edgeFinset]
      exact Or.inr rfl
    · intro ⟨i₁, x₁, y₁⟩ _ ⟨i₂, x₂, y₂⟩ _ h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        rcases Prod.mk.inj h2 with ⟨_, rfl⟩
        rfl
      · have h1' := (Prod.mk.inj h1).1
        have h2' := (Prod.mk.inj h2).1
        have : i₁ = i₁ + 1 + 1 := by linear_combination h1' - h2'
        exact (zmod5_add_two_ne i₁ this.symm).elim
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e with
      | h p q =>
        rcases he with h | h
        · refine ⟨(q.1, q.2, p.2), Finset.mem_univ _, ?_⟩
          rw [Sym2.eq_swap]; congr 1; exact Prod.ext h.symm rfl
        · refine ⟨(p.1, p.2, q.2), Finset.mem_univ _, ?_⟩
          congr 1; exact Prod.ext h.symm rfl
  rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_fin]
  ring

/-- Converse direction of rigidity: a balanced `C₅`-blow-up component achieves both equalities. -/
theorem rigidity_converse {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    {Q : Finset (Sym2 V)} (hEv : Even Δ)
    (C : G.ConnectedComponent)
    (hQC : ∀ e, e ∈ Q ↔ e ∈ G.edgeFinset ∧ ∀ v ∈ e, v ∈ C.supp)
    (iso : G.induce C.supp ≃g balancedC5Blowup (Δ / 2)) :
    Phi G Δ Q (5 / 4) = 1 ∧ 4 * Q.card = 5 * Δ ^ 2 := by
  have h2a : 2 * (Δ / 2) = Δ := by rcases hEv with ⟨k, rfl⟩; omega
  have ha_pos : 1 ≤ Δ / 2 := by omega
  -- 1. Q.card = (balancedC5Blowup (Δ / 2)).edgeFinset.card = 5 * (Δ / 2)^2
  have hQcard : Q.card = 5 * (Δ / 2) ^ 2 := by
    rw [← card_edgeFinset_balancedC5 (Δ / 2)]
    symm
    refine Finset.card_bij (fun e _ => e.map (fun p => (iso.symm p).1)) ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      rw [hQC, SimpleGraph.mem_edgeFinset]
      induction e with
      | h p q =>
        refine ⟨?_, fun v hv => ?_⟩
        · have hadj : (G.induce C.supp).Adj (iso.symm p) (iso.symm q) :=
            iso.symm.map_rel_iff.mpr he
          exact hadj
        · simp only [Sym2.map_mk, Sym2.mem_iff] at hv
          rcases hv with rfl | rfl
          · exact (iso.symm p).2
          · exact (iso.symm q).2
    · intro e₁ _ e₂ _ h
      have hinj : Function.Injective (fun p : ZMod 5 × Fin (Δ / 2) => (iso.symm p).1) :=
        Subtype.val_injective.comp iso.symm.injective
      exact Sym2.map.injective hinj h
    · intro e he
      rw [hQC, SimpleGraph.mem_edgeFinset] at he
      rcases he with ⟨heG, hsupp⟩
      induction e with
      | h u v =>
        have hu : u ∈ C.supp := hsupp u (by simp)
        have hv : v ∈ C.supp := hsupp v (by simp)
        refine ⟨s(iso ⟨u, hu⟩, iso ⟨v, hv⟩), ?_, ?_⟩
        · rw [SimpleGraph.mem_edgeFinset]
          exact iso.map_rel_iff.mpr heG
        · simp
  have h4Q : 4 * Q.card = 5 * Δ ^ 2 := by
    rw [hQcard]
    calc 4 * (5 * (Δ / 2) ^ 2) = 5 * (2 * (Δ / 2)) ^ 2 := by ring
      _ = 5 * Δ ^ 2 := by rw [h2a]
  -- 2. Every edge in Q has closedConflictDeg G e = Q.card
  have hcc : ∀ e ∈ Q, closedConflictDeg G e = Q.card := by
    intro e he
    unfold closedConflictDeg
    congr 1
    ext f
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hfG, a, ha, b, hb, hab⟩
      rw [hQC]
      refine ⟨hfG, fun w hw => ?_⟩
      have haC : a ∈ C.supp := (hQC e).mp he |>.2 a ha
      have hreach_ab : G.Reachable a b := SimpleGraph.Adj.reachable hab
      have hbC : b ∈ C.supp := by
        change G.connectedComponentMk b = C
        rw [← haC]
        exact SimpleGraph.ConnectedComponent.sound hreach_ab.symm
      have hfG' := SimpleGraph.mem_edgeFinset.mp hfG
      induction f with
      | h x y =>
        simp only [Sym2.mem_iff] at hb hw
        rcases hb with hbx | hby <;> rcases hw with hwx | hwy
        · subst hbx hwx; exact hbC
        · subst hbx hwy; change G.connectedComponentMk w = C
          rw [← hbC]; exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hfG').symm
        · subst hby hwx; change G.connectedComponentMk w = C
          rw [← hbC]; exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hfG')
        · subst hby hwy; exact hbC
    · intro hfQ
      have hfG := ((hQC f).mp hfQ).1
      refine ⟨hfG, ?_⟩
      -- Map endpoints of e and f into balancedC5Blowup (Δ / 2) and use zmod5_edges_linked
      have heG := ((hQC e).mp he).1
      have heS := ((hQC e).mp he).2
      have hfS := ((hQC f).mp hfQ).2
      induction e with
      | h u₁ u₂ =>
        induction f with
        | h v₁ v₂ =>
          have hadj1 : (balancedC5Blowup (Δ / 2)).Adj (iso ⟨u₁, heS u₁ (by simp)⟩)
              (iso ⟨u₂, heS u₂ (by simp)⟩) :=
            iso.map_rel_iff.mpr (SimpleGraph.mem_edgeFinset.mp heG)
          have hadj2 : (balancedC5Blowup (Δ / 2)).Adj (iso ⟨v₁, hfS v₁ (by simp)⟩)
              (iso ⟨v₂, hfS v₂ (by simp)⟩) :=
            iso.map_rel_iff.mpr (SimpleGraph.mem_edgeFinset.mp hfG)
          set p₁ := iso ⟨u₁, heS u₁ (by simp)⟩
          set p₂ := iso ⟨u₂, heS u₂ (by simp)⟩
          set q₁ := iso ⟨v₁, hfS v₁ (by simp)⟩
          set q₂ := iso ⟨v₂, hfS v₂ (by simp)⟩
          have hlink_pq : (balancedC5Blowup (Δ / 2)).Adj p₁ q₁ ∨
              (balancedC5Blowup (Δ / 2)).Adj p₁ q₂ ∨
              (balancedC5Blowup (Δ / 2)).Adj p₂ q₁ ∨
              (balancedC5Blowup (Δ / 2)).Adj p₂ q₂ := by
            change (p₁.1 = q₁.1 + 1 ∨ q₁.1 = p₁.1 + 1) ∨
              (p₁.1 = q₂.1 + 1 ∨ q₂.1 = p₁.1 + 1) ∨
              (p₂.1 = q₁.1 + 1 ∨ q₁.1 = p₂.1 + 1) ∨
              (p₂.1 = q₂.1 + 1 ∨ q₂.1 = p₂.1 + 1)
            rcases hadj1 with h1 | h1 <;> rcases hadj2 with h2 | h2
            · rw [h1, h2]; have := zmod5_edges_linked p₂.1 q₂.1; tauto
            · rw [h1, h2]; have := zmod5_edges_linked p₂.1 q₁.1; tauto
            · rw [h1, h2]; have := zmod5_edges_linked p₁.1 q₂.1; tauto
            · rw [h1, h2]; have := zmod5_edges_linked p₁.1 q₁.1; tauto
          rcases hlink_pq with h | h | h | h
          · exact ⟨u₁, by simp, v₁, by simp, iso.map_rel_iff.mp h⟩
          · exact ⟨u₁, by simp, v₂, by simp, iso.map_rel_iff.mp h⟩
          · exact ⟨u₂, by simp, v₁, by simp, iso.map_rel_iff.mp h⟩
          · exact ⟨u₂, by simp, v₂, by simp, iso.map_rel_iff.mp h⟩
  -- 3. Compute Phi G Δ Q (5/4) = 1
  have hPhi : Phi G Δ Q (5 / 4) = 1 := by
    have hQpos : (0 : ℝ) < (Q.card : ℝ) := by
      have : 0 < Q.card := by rw [hQcard]; positivity
      exact_mod_cast this
    have h4Q_r : 4 * (Q.card : ℝ) = 5 * (Δ : ℝ) ^ 2 := by exact_mod_cast h4Q
    unfold Phi
    have hterm : ∀ e ∈ Q, (1 : ℝ) / denomP G Δ (5 / 4) e = (1 : ℝ) / (Q.card : ℝ) := by
      intro e he
      unfold denomP
      rw [hcc e he]
      congr 1
      linarith
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div,
      div_self hQpos.ne']
  exact ⟨hPhi, h4Q⟩

/-! ### Forward direction of rigidity: from `δ_Q = 0` and equality to balanced `C₅`-blow-up -/

/-- Minimum-length odd closed walk in a simple graph gives a chordless odd cycle. -/
private lemma exists_chordless_odd_cycle {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hodd : ∃ (u : W) (p : H.Walk u u), Odd p.length) :
    ∃ (L : ℕ), Odd L ∧ 3 ≤ L ∧
      ∃ (f : Fin L → W), Function.Injective f ∧
        (∀ i j : Fin L, H.Adj (f i) (f j) ↔
          (i.1 + 1) % L = j.1 ∨ (j.1 + 1) % L = i.1) := by
  classical
  -- Choose minimum odd length L of a closed walk
  have hexL : ∃ L : ℕ, Odd L ∧ ∃ (u : W) (p : H.Walk u u), p.length = L := by
    rcases hodd with ⟨u, p, hp⟩; exact ⟨p.length, hp, u, p, rfl⟩
  let L := Nat.find hexL
  have hL_spec := Nat.find_spec hexL
  have hL_min : ∀ L' : ℕ, L' < L → ¬ (Odd L' ∧ ∃ (u : W) (p : H.Walk u u), p.length = L') :=
    fun L' hlt => Nat.find_min hexL hlt
  rcases hL_spec with ⟨hL_odd, u₀, p, hp_len⟩
  have hL_ge3 : 3 ≤ L := by
    rcases hL_odd with ⟨k, hk⟩
    have hne1 : L ≠ 1 := by
      intro h1
      have hp1 : p.length = 1 := hp_len.trans h1
      cases p with
      | nil => simp at hp1
      | cons h p' =>
        cases p' with
        | nil => exact H.loopless.irrefl _ h
        | cons _ _ => simp at hp1
    omega
  -- Define vertices f : Fin L → W along p using p.getVert
  let f : Fin L → W := fun i => p.getVert i.1
  -- Helper: adjacent consecutive vertices along p
  have hstep : ∀ i : ℕ, i < L → H.Adj (p.getVert i) (p.getVert (i + 1)) := by
    intro i hi
    exact p.adj_getVert_succ (by omega)
  have hwrap : p.getVert L = p.getVert 0 := by
    have h0 : p.getVert p.length = p.getVert 0 := by
      rw [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
    rwa [hp_len] at h0
  -- Helper: shortest walk segment of length j - i between p.getVert i and p.getVert j for i ≤ j ≤ L
  have hdist_walk : ∀ i j : ℕ, i ≤ j → j ≤ L →
      ∃ q : H.Walk (p.getVert i) (p.getVert j), q.length = j - i := by
    intro i j hij hjL
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => exact ⟨SimpleGraph.Walk.nil, by simp⟩
    | succ d ih =>
      obtain ⟨q, hq⟩ := ih (by omega) (by omega)
      have hadj := hstep (i + d) (by omega)
      refine ⟨q.concat hadj, ?_⟩
      simp [hq]
  -- Key claim: no two vertices at cyclic distance d ∈ [2, L - 2] are equal or adjacent!
  have hno_short : ∀ i j : Fin L, i.1 < j.1 →
      f i ≠ f j ∧ (2 ≤ j.1 - i.1 → j.1 - i.1 ≤ L - 2 → ¬ H.Adj (f i) (f j)) := by
    intro i j hij
    obtain ⟨q1, hq1⟩ := hdist_walk i.1 j.1 hij.le j.2.le
    obtain ⟨q2a, hq2a⟩ := hdist_walk j.1 L j.2.le le_rfl
    obtain ⟨q2b, hq2b⟩ := hdist_walk 0 i.1 (Nat.zero_le _) i.2.le
    have hq2_ex : ∃ q2 : H.Walk (f j) (f i), q2.length = L - (j.1 - i.1) := by
      let q2a' : H.Walk (f j) (p.getVert 0) := q2a.copy rfl hwrap
      refine ⟨q2a'.append q2b, ?_⟩
      rw [SimpleGraph.Walk.length_append]
      have hlen_a : q2a'.length = L - j.1 := by simp [q2a', hq2a]
      omega
    rcases hq2_ex with ⟨q2, hq2⟩
    constructor
    · intro heq
      have hq1_lt : q1.length < L := by omega
      have hq2_lt : q2.length < L := by omega
      have hone_odd : Odd q1.length ∨ Odd q2.length := by
        rcases Nat.even_or_odd q1.length with ⟨k1, hk1⟩ | h1
        · right; rcases hL_odd with ⟨m, hm⟩; exact ⟨m - k1, by omega⟩
        · exact Or.inl h1
      rcases hone_odd with h1 | h2
      · exact hL_min q1.length hq1_lt ⟨h1, f i, q1.copy rfl heq.symm, by simp⟩
      · exact hL_min q2.length hq2_lt ⟨h2, f j, q2.copy rfl heq, by simp⟩
    · -- If H.Adj (f i) (f j) with 2 ≤ j - i ≤ L - 2, then q1.concat hadj.symm and q2.concat hadj
      -- have lengths (j - i) + 1 < L and L - (j - i) + 1 < L, sum L + 2 (odd), so one is odd!
      intro hge2 hle2 hadj
      let c1 : H.Walk (f i) (f i) := q1.concat hadj.symm
      let c2 : H.Walk (f j) (f j) := q2.concat hadj
      have hc1 : c1.length = j.1 - i.1 + 1 := by simp [c1, hq1]
      have hc2 : c2.length = L - (j.1 - i.1) + 1 := by simp [c2, hq2]
      have hc1_lt : c1.length < L := by omega
      have hc2_lt : c2.length < L := by omega
      have hone_odd : Odd c1.length ∨ Odd c2.length := by
        rcases Nat.even_or_odd c1.length with ⟨k1, hk1⟩ | h1
        · right; rcases hL_odd with ⟨m, hm⟩; exact ⟨m + 1 - k1, by omega⟩
        · exact Or.inl h1
      rcases hone_odd with h1 | h2
      · exact hL_min c1.length hc1_lt ⟨h1, f i, c1, rfl⟩
      · exact hL_min c2.length hc2_lt ⟨h2, f j, c2, rfl⟩
  have hinj : Function.Injective f := by
    intro i j heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact (hno_short i j hlt).1 heq
    · exact (hno_short j i hgt).1 heq.symm
  refine ⟨L, hL_odd, hL_ge3, f, hinj, fun i j => ?_⟩
  constructor
  · intro hadj
    have hne : i ≠ j := fun h => H.loopless.irrefl (f i) (h ▸ hadj)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hcase : j.1 - i.1 = 1 ∨ j.1 - i.1 = L - 1 := by
        by_contra hnot
        exact (hno_short i j hlt).2 (by omega) (by omega) hadj
      rcases hcase with h1 | h1
      · left; have : i.1 + 1 = j.1 := by omega
        rw [this, Nat.mod_eq_of_lt j.2]
      · right; have hi0 : i.1 = 0 := by omega
        have hjL : j.1 + 1 = L := by omega
        rw [hjL, hi0, Nat.mod_self]
    · have hcase : i.1 - j.1 = 1 ∨ i.1 - j.1 = L - 1 := by
        by_contra hnot
        exact (hno_short j i hgt).2 (by omega) (by omega) hadj.symm
      rcases hcase with h1 | h1
      · right; have : j.1 + 1 = i.1 := by omega
        rw [this, Nat.mod_eq_of_lt i.2]
      · left; have hj0 : j.1 = 0 := by omega
        have hiL : i.1 + 1 = L := by omega
        rw [hiL, hj0, Nat.mod_self]
  · intro hmod
    have hadj_next : ∀ k : Fin L, H.Adj (f k) (f ⟨(k.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
      intro k
      by_cases hlast : k.1 + 1 = L
      · have hmod0 : (k.1 + 1) % L = 0 := by rw [hlast, Nat.mod_self]
        have := hstep k.1 k.2
        rw [hlast, hwrap] at this
        simpa [f, hmod0] using this
      · have hlt : k.1 + 1 < L := by omega
        have hmodk : (k.1 + 1) % L = k.1 + 1 := Nat.mod_eq_of_lt hlt
        simpa [f, hmodk] using hstep k.1 k.2
    rcases hmod with h | h
    · have hj : j = ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext h.symm
      rw [hj]; exact hadj_next i
    · have hi : i = ⟨(j.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext h.symm
      rw [hi]; exact (hadj_next j).symm

private lemma zmod5_adj_iff (i j : ZMod 5) :
    (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val ↔ i = j + 1 ∨ j = i + 1 := by
  revert i j; decide

private lemma zmod5_cases (x : ZMod 5) :
    x = 0 ∨ x = 1 ∨ x = 4 ∨ x = 2 ∨ x = 3 := by
  revert x; decide

private lemma zmod5_ne_zero_1 : (1 : ZMod 5) ≠ 0 := by decide
private lemma zmod5_ne_zero_2 : (2 : ZMod 5) ≠ 0 := by decide
private lemma zmod5_ne_zero_3 : (3 : ZMod 5) ≠ 0 := by decide
private lemma zmod5_ne_zero_4 : (4 : ZMod 5) ≠ 0 := by decide
private lemma zmod5_five : (5 : ZMod 5) = 0 := by decide

private lemma zmod5_add_eq :
    (0 : ZMod 5) - 1 = 4 ∧ (0 : ZMod 5) + 1 = 1 ∧
    (1 : ZMod 5) - 1 = 0 ∧ (1 : ZMod 5) + 1 = 2 ∧
    (2 : ZMod 5) - 1 = 1 ∧ (2 : ZMod 5) + 1 = 3 ∧
    (3 : ZMod 5) - 1 = 2 ∧ (3 : ZMod 5) + 1 = 4 ∧
    (4 : ZMod 5) - 1 = 3 ∧ (4 : ZMod 5) + 1 = 0 := by decide

/-- Forward direction of rigidity: in any graph `G` with `G.maxDegree ≤ Δ`, `1 ≤ Δ`,
if a nonempty strong clique `Q` satisfies `deltaQ Δ Q = 0` and `(Phi G Δ Q (5 / 4) = 1 ∨ 4 * Q.card = 5 * Δ ^ 2)`,
then `Even Δ` and `Q` is the entire edge set of a component isomorphic to `balancedC5Blowup (Δ / 2)`. -/
theorem rigidity_forward {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ) (hmax : G.maxDegree ≤ Δ)
    {Q : Finset (Sym2 V)} (hQ : IsStrongClique G Q) (hpos : 0 < Q.card)
    (hdelta0 : deltaQ Δ Q = 0)
    (heq_or : Phi G Δ Q (5 / 4) = 1 ∨ 4 * Q.card = 5 * Δ ^ 2) :
    Even Δ ∧ ∃ C : G.ConnectedComponent,
      (∀ e, e ∈ Q ↔ e ∈ G.edgeFinset ∧ ∀ v ∈ e, v ∈ C.supp) ∧
      Nonempty (G.induce C.supp ≃g balancedC5Blowup (Δ / 2)) := by
  classical
  -- Step 1: Extract B_Q = 0 and T_3 = 0 from deltaQ = 0
  have hden_pos : (0 : ℝ) < 2 * (Q.card : ℝ) * (Δ : ℝ) := by positivity
  have hnum0 : (B_Q Δ Q : ℝ) + 6 * (T_3 Q : ℝ) = 0 := by
    unfold deltaQ at hdelta0
    exact (div_eq_zero_iff.mp hdelta0).resolve_right hden_pos.ne'
  have hB0 : B_Q Δ Q = 0 := by
    have : (B_Q Δ Q : ℝ) = 0 := by
      have h1 : (0 : ℝ) ≤ (B_Q Δ Q : ℝ) := by positivity
      have h2 : (0 : ℝ) ≤ 6 * (T_3 Q : ℝ) := by positivity
      linarith
    exact_mod_cast this
  have hT3_0 : T_3 Q = 0 := by
    have : (T_3 Q : ℝ) = 0 := by
      have h1 : (0 : ℝ) ≤ (B_Q Δ Q : ℝ) := by positivity
      have h2 : (0 : ℝ) ≤ 6 * (T_3 Q : ℝ) := by positivity
      linarith
    exact_mod_cast this
  -- Every vertex with redDeg > 0 has redDeg = Δ = G.degree, so all its incident edges are in Q
  have hred_dichot : ∀ v : V, redDeg Q v = 0 ∨ redDeg Q v = Δ := by
    intro v
    have hsum0 : ∑ w : V, redDeg Q w * (Δ - redDeg Q w) = 0 := hB0
    have hv0 : redDeg Q v * (Δ - redDeg Q v) = 0 :=
      (Finset.sum_eq_zero_iff.mp hsum0) v (Finset.mem_univ v)
    rcases Nat.mul_eq_zero.mp hv0 with h0 | hsub0
    · exact Or.inl h0
    · right; have hle := redDeg_le_Δ hmax hQ.1 v; omega
  have hall_red_of_pos : ∀ v : V, 0 < redDeg Q v →
      G.degree v = Δ ∧ ∀ u : V, G.Adj v u → s(v, u) ∈ Q := by
    intro v hvpos
    have hvΔ : redDeg Q v = Δ := (hred_dichot v).resolve_left hvpos.ne'
    have hdeg_le : G.degree v ≤ Δ := (G.degree_le_maxDegree v).trans hmax
    have hred_le : redDeg Q v ≤ G.degree v := redDeg_le_degree hQ.1 v
    have hdegΔ : G.degree v = Δ := by omega
    refine ⟨hdegΔ, fun u huv => ?_⟩
    have hsub : Finset.univ.filter (fun w : V => s(v, w) ∈ Q) ⊆ G.neighborFinset v := by
      intro w hw
      rw [Finset.mem_filter] at hw
      rw [SimpleGraph.mem_neighborFinset]
      exact SimpleGraph.mem_edgeFinset.mp (hQ.1 hw.2)
    have hcard_eq : (Finset.univ.filter (fun w : V => s(v, w) ∈ Q)).card = (G.neighborFinset v).card := by
      rw [← redDeg_eq_card_neighbors hQ.1 v, SimpleGraph.card_neighborFinset_eq_degree, hvΔ, hdegΔ]
    have heq_set := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
    have hu_mem : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).mpr huv
    rw [← heq_set, Finset.mem_filter] at hu_mem
    exact hu_mem.2
  -- Pick an initial edge e₀ ∈ Q and its component C
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hpos
  have he₀G := SimpleGraph.mem_edgeFinset.mp (hQ.1 he₀)
  obtain ⟨u₀, v₀, he₀_eq⟩ : ∃ u₀ v₀, s(u₀, v₀) = e₀ := by
    induction e₀ with
    | h a b => exact ⟨a, b, rfl⟩
  subst he₀_eq
  let C : G.ConnectedComponent := G.connectedComponentMk u₀
  have hu₀_pos : 0 < redDeg Q u₀ := by
    unfold redDeg
    exact Finset.card_pos.mpr ⟨s(u₀, v₀), Finset.mem_filter.mpr ⟨he₀, by simp⟩⟩
  -- Every vertex in C.supp has redDeg > 0 (by walk induction from u₀)
  have hwalk_red : ∀ {a b : V}, G.Walk a b → 0 < redDeg Q a → 0 < redDeg Q b := by
    intro a b walk
    induction walk with
    | nil => intro h; exact h
    | @cons x y z hxy _ ih =>
      intro hx
      have hxyQ : s(x, y) ∈ Q := (hall_red_of_pos x hx).2 y hxy
      have hy : 0 < redDeg Q y := by
        unfold redDeg
        exact Finset.card_pos.mpr ⟨s(x, y), Finset.mem_filter.mpr ⟨hxyQ, by simp⟩⟩
      exact ih hy
  have hC_red : ∀ w : V, w ∈ C.supp → 0 < redDeg Q w := by
    intro w hw
    have hreach : G.Reachable u₀ w :=
      SimpleGraph.ConnectedComponent.exact
        (show G.connectedComponentMk u₀ = G.connectedComponentMk w from hw.symm)
    obtain ⟨walk⟩ := hreach
    exact hwalk_red walk hu₀_pos
  -- Therefore Q is EXACTLY the edge set of component C!
  have hQC : ∀ e, e ∈ Q ↔ e ∈ G.edgeFinset ∧ ∀ v ∈ e, v ∈ C.supp := by
    intro e
    constructor
    · intro heQ
      refine ⟨hQ.1 heQ, fun v hv => ?_⟩
      rcases hQ.2 s(u₀, v₀) he₀ e heQ with ⟨a, ha, b, hb, hab⟩
      have haC : a ∈ C.supp := by
        simp only [Sym2.mem_iff] at ha
        rcases ha with hau | hav
        · subst hau; rfl
        · subst hav; change G.connectedComponentMk a = G.connectedComponentMk u₀
          exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable he₀G).symm
      have hbC : b ∈ C.supp := by
        change G.connectedComponentMk b = C
        rw [← haC]
        exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hab).symm
      have heG := SimpleGraph.mem_edgeFinset.mp (hQ.1 heQ)
      induction e with
      | h x y =>
        simp only [Sym2.mem_iff] at hb hv
        rcases hb with hbx | hby <;> rcases hv with hvx | hvy
        · subst hbx hvx; exact hbC
        · subst hbx hvy; change G.connectedComponentMk v = C
          rw [← hbC]; exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable heG).symm
        · subst hby hvx; change G.connectedComponentMk v = C
          rw [← hbC]; exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable heG)
        · subst hby hvy; exact hbC
    · rintro ⟨heG, hsupp⟩
      induction e with
      | h x y =>
        have hx := hsupp x (by simp)
        exact (hall_red_of_pos x (hC_red x hx)).2 y (SimpleGraph.mem_edgeFinset.mp heG)
  -- Work inside the induced subgraph H := G.induce C.supp
  let H : SimpleGraph C.supp := G.induce C.supp
  have : Nonempty C.supp := ⟨⟨u₀, rfl⟩⟩
  -- H is connected, Δ-regular, triangle-free, and every two edges are linked
  have hH_conn : H.Connected := SimpleGraph.Connected.mk fun x y => by
    have hreach : G.Reachable x.1 y.1 :=
      SimpleGraph.ConnectedComponent.exact (x.2.trans y.2.symm)
    obtain ⟨walk⟩ := hreach
    have hlift : ∀ {a b : V} (ha : a ∈ C.supp) (hb : b ∈ C.supp),
        G.Walk a b → H.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b ha hb w
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons p q r hpq _ ih =>
        have hq : q ∈ C.supp := by
          change G.connectedComponentMk q = C
          rw [← ha]
          exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hpq).symm
        exact (SimpleGraph.Adj.reachable (show H.Adj ⟨p, ha⟩ ⟨q, hq⟩ from hpq)).trans (ih hq hb)
    exact hlift x.2 y.2 walk
  have hH_deg : ∀ x : C.supp, H.degree x = Δ := by
    intro x
    have hdegG : G.degree x.1 = Δ := (hall_red_of_pos x.1 (hC_red x.1 x.2)).1
    rw [← hdegG, ← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy ⊢; exact hy
    · intro y₁ _ y₂ _ h; exact Subtype.ext h
    · intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      have hvC : v ∈ C.supp := by
        change G.connectedComponentMk v = C
        rw [← x.2]; exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hv).symm
      exact ⟨⟨v, hvC⟩, (SimpleGraph.mem_neighborFinset H x ⟨v, hvC⟩).mpr hv, rfl⟩
  have hH_tri : ∀ x y z : C.supp, H.Adj x y → H.Adj y z → ¬ H.Adj x z := by
    intro x y z hxy hyz hxz
    have hxyQ : s(x.1, y.1) ∈ Q := (hall_red_of_pos x.1 (hC_red x.1 x.2)).2 y.1 hxy
    have hyzQ : s(y.1, z.1) ∈ Q := (hall_red_of_pos y.1 (hC_red y.1 y.2)).2 z.1 hyz
    have hxzQ : s(x.1, z.1) ∈ Q := (hall_red_of_pos x.1 (hC_red x.1 x.2)).2 z.1 hxz
    have hord := six_mul_T3_eq_ordered hQ.1
    rw [hT3_0, mul_zero] at hord
    have hpos_ord : 0 < (Finset.univ.filter (fun p : V × V × V =>
        s(p.1, p.2.1) ∈ Q ∧ s(p.1, p.2.2) ∈ Q ∧ s(p.2.1, p.2.2) ∈ Q)).card :=
      Finset.card_pos.mpr ⟨(x.1, y.1, z.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxyQ, hxzQ, hyzQ⟩⟩
    omega
  have hH_link : ∀ x₁ x₂ y₁ y₂ : C.supp, H.Adj x₁ x₂ → H.Adj y₁ y₂ →
      H.Adj x₁ y₁ ∨ H.Adj x₁ y₂ ∨ H.Adj x₂ y₁ ∨ H.Adj x₂ y₂ := by
    intro x₁ x₂ y₁ y₂ hx hy
    have hxQ : s(x₁.1, x₂.1) ∈ Q := (hall_red_of_pos x₁.1 (hC_red x₁.1 x₁.2)).2 x₂.1 hx
    have hyQ : s(y₁.1, y₂.1) ∈ Q := (hall_red_of_pos y₁.1 (hC_red y₁.1 y₁.2)).2 y₂.1 hy
    rcases hQ.2 _ hxQ _ hyQ with ⟨a, ha, b, hb, hab⟩
    simp only [Sym2.mem_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Or.inl hab
    · exact Or.inr (Or.inl hab)
    · exact Or.inr (Or.inr (Or.inl hab))
    · exact Or.inr (Or.inr (Or.inr hab))
  -- Also Q.card = H.edgeFinset.card and every e ∈ Q has closedConflictDeg G e = Q.card
  have hQ_eq_H : Q.card = H.edgeFinset.card := by
    symm
    refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      rw [hQC, SimpleGraph.mem_edgeFinset]
      induction e with
      | h a b =>
        refine ⟨he, fun v hv => ?_⟩
        simp only [Sym2.map_mk, Sym2.mem_iff] at hv
        rcases hv with rfl | rfl
        · exact a.2
        · exact b.2
    · intro e₁ _ e₂ _ h; exact Sym2.map.injective Subtype.val_injective h
    · intro e he
      rw [hQC, SimpleGraph.mem_edgeFinset] at he
      rcases he with ⟨heG, hsupp⟩
      induction e with
      | h a b =>
        exact ⟨s(⟨a, hsupp a (by simp)⟩, ⟨b, hsupp b (by simp)⟩),
          SimpleGraph.mem_edgeFinset.mpr heG, rfl⟩
  have hcc_eq_Q : ∀ e ∈ Q, closedConflictDeg G e = Q.card := by
    intro e he
    unfold closedConflictDeg
    congr 1; ext f
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hfG, a, ha, b, hb, hab⟩
      rw [hQC]
      refine ⟨hfG, fun w hw => ?_⟩
      have haC : a ∈ C.supp := ((hQC e).mp he).2 a ha
      have hbC : b ∈ C.supp := by
        change G.connectedComponentMk b = C
        rw [← haC]; exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hab).symm
      have hfG' := SimpleGraph.mem_edgeFinset.mp hfG
      induction f with
      | h x y =>
        simp only [Sym2.mem_iff] at hb hw
        rcases hb with hbx | hby <;> rcases hw with hwx | hwy
        · subst hbx hwx; exact hbC
        · subst hbx hwy; change G.connectedComponentMk w = C
          rw [← hbC]; exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hfG').symm
        · subst hby hwx; change G.connectedComponentMk w = C
          rw [← hbC]; exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hfG')
        · subst hby hwy; exact hbC
    · intro hfQ
      exact ⟨hQ.1 hfQ, hQ.2 e he f hfQ⟩
  -- Note: because closedConflictDeg = Q.card for all e ∈ Q, Phi = 1 ALSO implies 4 * Q.card = 5 * Δ^2!
  have h4Q_eq : 4 * Q.card = 5 * Δ ^ 2 := by
    rcases heq_or with hPhi1 | h4Q
    · have hterm : ∀ e ∈ Q, (1 : ℝ) / denomP G Δ (5 / 4) e =
          (1 : ℝ) / ((5 / 2 : ℝ) * (Δ : ℝ) ^ 2 - (Q.card : ℝ)) := by
        intro e he; unfold denomP; rw [hcc_eq_Q e he]; ring_nf
      have hsum : Phi G Δ Q (5 / 4) = (Q.card : ℝ) / ((5 / 2 : ℝ) * (Δ : ℝ) ^ 2 - (Q.card : ℝ)) := by
        unfold Phi
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      rw [hPhi1] at hsum
      have hden_pos : (0 : ℝ) < (5 / 2 : ℝ) * (Δ : ℝ) ^ 2 - (Q.card : ℝ) := by
        have hp := denomP_pos hΔ hmax (by norm_num : (1 : ℝ) < 5 / 4) s(u₀, v₀)
        unfold denomP at hp
        rw [hcc_eq_Q s(u₀, v₀) he₀] at hp
        linarith
      have hreal : (Q.card : ℝ) = (5 / 2 : ℝ) * (Δ : ℝ) ^ 2 - (Q.card : ℝ) := by
        have := (div_eq_iff hden_pos.ne').mp hsum.symm
        linarith
      have h4r : (4 * Q.card : ℝ) = (5 * Δ ^ 2 : ℝ) := by linarith
      exact_mod_cast h4r
    · exact h4Q
  -- Step 2: H is NOT bipartite! (Otherwise H = K_{Δ, Δ} so Q.card = Δ², contradicting 4 * Δ² = 5 * Δ²)
  have hnot_bip : ¬ ∃ col : C.supp → Bool, ∀ x y : C.supp, H.Adj x y → col x ≠ col y := by
    rintro ⟨col, hcol⟩
    -- Same-color vertices have identical neighbor sets
    have hsame_nbr : ∀ x y : C.supp, col x = col y → H.neighborFinset x = H.neighborFinset y := by
      intro x y hxy
      by_contra hne
      have hcard_eq : (H.neighborFinset x).card = (H.neighborFinset y).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
          hH_deg x, hH_deg y]
      have hnot_sub1 : ¬ H.neighborFinset x ⊆ H.neighborFinset y := fun hs =>
        hne (Finset.eq_of_subset_of_card_le hs hcard_eq.ge)
      have hnot_sub2 : ¬ H.neighborFinset y ⊆ H.neighborFinset x := fun hs =>
        hne (Finset.eq_of_subset_of_card_le hs hcard_eq.le).symm
      rw [Finset.not_subset] at hnot_sub1 hnot_sub2
      rcases hnot_sub1 with ⟨a, ha_x, ha_ny⟩
      rcases hnot_sub2 with ⟨b, hb_y, hb_nx⟩
      rw [SimpleGraph.mem_neighborFinset] at ha_x ha_ny hb_y hb_nx
      have hca : col a ≠ col x := (hcol x a ha_x).symm
      have hcb : col b ≠ col y := (hcol y b hb_y).symm
      have hcab : col a = col b := by
        revert hxy hca hcb
        cases col x <;> cases col y <;> cases col a <;> cases col b <;> decide
      have hnot_xy : ¬ H.Adj x y := fun h => hcol x y h hxy
      have hnot_ab : ¬ H.Adj a b := fun h => hcol a b h hcab
      rcases hH_link x a y b ha_x hb_y with h | h | h | h
      · exact hnot_xy h
      · exact hb_nx h
      · exact ha_ny h.symm
      · exact hnot_ab h
    -- Hence every vertex of side 0 has the same Δ neighbors (all of side 1!), so |side 0| = |side 1| = Δ
    let x₀ : C.supp := ⟨u₀, rfl⟩
    let y₀ : C.supp := ⟨v₀, by
      change G.connectedComponentMk v₀ = C
      exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable he₀G).symm⟩
    have hx₀y₀ : H.Adj x₀ y₀ := he₀G
    have hside1 : Finset.univ.filter (fun z : C.supp => col z = col y₀) = H.neighborFinset x₀ := by
      ext z
      rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      constructor
      · intro ⟨_, hz⟩
        have heq := hsame_nbr z y₀ hz
        have hx_in : x₀ ∈ H.neighborFinset y₀ := (SimpleGraph.mem_neighborFinset H y₀ x₀).mpr hx₀y₀.symm
        rw [← heq, SimpleGraph.mem_neighborFinset] at hx_in
        exact hx_in.symm
      · intro hxz
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 := hcol x₀ z hxz
        have h2 := hcol x₀ y₀ hx₀y₀
        revert h1 h2; cases col x₀ <;> cases col z <;> cases col y₀ <;> decide
    have hside0 : Finset.univ.filter (fun z : C.supp => col z = col x₀) = H.neighborFinset y₀ := by
      ext z
      rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      constructor
      · intro ⟨_, hz⟩
        have heq := hsame_nbr z x₀ hz
        have hy_in : y₀ ∈ H.neighborFinset x₀ := (SimpleGraph.mem_neighborFinset H x₀ y₀).mpr hx₀y₀
        rw [← heq, SimpleGraph.mem_neighborFinset] at hy_in
        exact hy_in.symm
      · intro hyz
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 := hcol y₀ z hyz
        have h2 := hcol x₀ y₀ hx₀y₀
        revert h1 h2; cases col x₀ <;> cases col z <;> cases col y₀ <;> decide
    have hcard_V : Fintype.card C.supp = 2 * Δ := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun z : C.supp => col z = col x₀))
          (Finset.univ.filter (fun z : C.supp => col z = col y₀)) := by
        rw [Finset.disjoint_filter]
        intro z _ h1 h2; exact hcol x₀ y₀ hx₀y₀ (h1.symm.trans h2)
      have hunion :
          (Finset.univ.filter (fun z : C.supp => col z = col x₀)) ∪
          (Finset.univ.filter (fun z : C.supp => col z = col y₀)) = Finset.univ := by
        ext z
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have hne := hcol x₀ y₀ hx₀y₀
        revert hne; cases col x₀ <;> cases col y₀ <;> cases col z <;> decide
      have := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, hside0, hside1,
        SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
        hH_deg y₀, hH_deg x₀, Finset.card_univ] at this
      omega
    -- Handshaking lemma in H: 2 * H.edgeFinset.card = ∑ x, H.degree x = (2 Δ) * Δ = 2 Δ²
    have hhandshake : 2 * H.edgeFinset.card = ∑ x : C.supp, H.degree x :=
      H.sum_degrees_eq_twice_card_edges.symm
    rw [Finset.sum_congr rfl (fun x _ => hH_deg x), Finset.sum_const, Finset.card_univ,
      smul_eq_mul, hcard_V] at hhandshake
    have hQΔ2 : Q.card = Δ ^ 2 := by rw [hQ_eq_H]; nlinarith
    rw [hQΔ2] at h4Q_eq
    have : 0 < Δ ^ 2 := by positivity
    omega
  -- Step 3: Non-bipartite connected graph has an odd closed walk
  have hodd_walk : ∃ (x : C.supp) (p : H.Walk x x), Odd p.length := by
    let x₀ : C.supp := ⟨u₀, rfl⟩
    let col : C.supp → Bool := fun z => decide (H.dist x₀ z % 2 = 0)
    have hex_edge : ∃ a b : C.supp, H.Adj a b ∧ col a = col b := by
      by_contra h
      push Not at h
      exact hnot_bip ⟨col, h⟩
    rcases hex_edge with ⟨a, b, hab, hcol_eq⟩
    obtain ⟨pa, hpa⟩ := hH_conn.exists_walk_length_eq_dist x₀ a
    obtain ⟨pb, hpb⟩ := hH_conn.exists_walk_length_eq_dist x₀ b
    let loop : H.Walk x₀ x₀ := (pa.concat hab).append pb.reverse
    have hlen : loop.length = H.dist x₀ a + 1 + H.dist x₀ b := by
      simp [loop, hpa, hpb]
    have hmod_eq : H.dist x₀ a % 2 = H.dist x₀ b % 2 := by
      dsimp only [col] at hcol_eq
      have : (H.dist x₀ a % 2 = 0) ↔ (H.dist x₀ b % 2 = 0) := by
        simpa using congrArg (· = true) hcol_eq
      omega
    refine ⟨x₀, loop, ?_⟩
    rw [hlen]
    exact ⟨H.dist x₀ a / 2 + H.dist x₀ b / 2 + (H.dist x₀ a % 2), by omega⟩
  -- Step 4: Minimum odd cycle is an induced C₅!
  rcases exists_chordless_odd_cycle hodd_walk with ⟨L, hL_odd, hL_ge3, cyc, hcyc_inj, hcyc_adj⟩
  have hL_ne3 : L ≠ 3 := by
    intro h3; subst h3
    have h01 : H.Adj (cyc ⟨0, by omega⟩) (cyc ⟨1, by omega⟩) := (hcyc_adj _ _).mpr (Or.inl rfl)
    have h12 : H.Adj (cyc ⟨1, by omega⟩) (cyc ⟨2, by omega⟩) := (hcyc_adj _ _).mpr (Or.inl rfl)
    have h02 : H.Adj (cyc ⟨0, by omega⟩) (cyc ⟨2, by omega⟩) := (hcyc_adj _ _).mpr (Or.inr (by norm_num))
    exact hH_tri _ _ _ h01 h12 h02
  have hL_lt7 : L < 7 := by
    by_contra hge7
    push Not at hge7
    let i0 : Fin L := ⟨0, by omega⟩
    let i1 : Fin L := ⟨1, by omega⟩
    let i3 : Fin L := ⟨3, by omega⟩
    let i4 : Fin L := ⟨4, by omega⟩
    have h01 : H.Adj (cyc i0) (cyc i1) :=
      (hcyc_adj i0 i1).mpr (Or.inl (by dsimp [i0, i1]; exact Nat.mod_eq_of_lt (by omega)))
    have h34 : H.Adj (cyc i3) (cyc i4) :=
      (hcyc_adj i3 i4).mpr (Or.inl (by dsimp [i3, i4]; exact Nat.mod_eq_of_lt (by omega)))
    rcases hH_link (cyc i0) (cyc i1) (cyc i3) (cyc i4) h01 h34 with h | h | h | h
    · rw [hcyc_adj] at h; rcases h with h | h <;> (simp [i0, i3, Nat.mod_eq_of_lt (by omega : 1 < L),
        Nat.mod_eq_of_lt (by omega : 4 < L)] at h)
    · rw [hcyc_adj] at h; rcases h with h | h <;> (simp [i0, i4, Nat.mod_eq_of_lt (by omega : 1 < L),
        Nat.mod_eq_of_lt (by omega : 5 < L)] at h)
    · rw [hcyc_adj] at h; rcases h with h | h <;> (simp [i1, i3, Nat.mod_eq_of_lt (by omega : 2 < L),
        Nat.mod_eq_of_lt (by omega : 4 < L)] at h)
    · rw [hcyc_adj] at h; rcases h with h | h <;> (simp [i1, i4, Nat.mod_eq_of_lt (by omega : 2 < L),
        Nat.mod_eq_of_lt (by omega : 5 < L)] at h)
  have hL5 : L = 5 := by rcases hL_odd with ⟨k, hk⟩; omega
  subst hL5
  -- Reindex cyc by ZMod 5: v : ZMod 5 → C.supp
  let v : ZMod 5 → C.supp := fun i => cyc ⟨i.val, i.val_lt⟩
  have hv_adj : ∀ i j : ZMod 5, H.Adj (v i) (v j) ↔ i = j + 1 ∨ j = i + 1 := by
    intro i j
    dsimp only [v]
    rw [hcyc_adj]
    exact zmod5_adj_iff i j
  -- Step 5: Every vertex x : C.supp has a unique index idx(x) : ZMod 5 such that
  -- x sees v(idx x - 1) and v(idx x + 1) and NO other vertices on the 5-cycle!
  have hno_consec : ∀ (x : C.supp) (i : ZMod 5), ¬ (H.Adj x (v i) ∧ H.Adj x (v (i + 1))) := by
    intro x i ⟨h1, h2⟩
    exact hH_tri x (v i) (v (i + 1)) h1 ((hv_adj i (i + 1)).mpr (Or.inr rfl)) h2
  have hex_one_nbr : ∀ x : C.supp, ∃ i : ZMod 5, H.Adj x (v i) := by
    intro x
    by_contra hnone
    push Not at hnone
    -- Pick any neighbor y of x (since H.degree x = Δ ≥ 1)
    have hnpos : 0 < (H.neighborFinset x).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hH_deg x]; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hnpos
    rw [SimpleGraph.mem_neighborFinset] at hy
    -- Edge xy must be linked to ALL 5 cycle edges v(i)v(i+1); since x sees none, y sees ≥ 1 of {v(i), v(i+1)} for all i!
    have hy_cover : ∀ i : ZMod 5, H.Adj y (v i) ∨ H.Adj y (v (i + 1)) := by
      intro i
      have hci : H.Adj (v i) (v (i + 1)) := (hv_adj i (i + 1)).mpr (Or.inr rfl)
      rcases hH_link x y (v i) (v (i + 1)) hy hci with h | h | h | h
      · exact (hnone i h).elim
      · exact (hnone (i + 1) h).elim
      · exact Or.inl h
      · exact Or.inr h
    -- Impossible for a 5-cycle independent set to hit all 5 edges!
    rcases zmod5_add_eq with ⟨_, h01, _, h12, _, h23, _, h34, _, h45⟩
    have h0 := hy_cover 0; rw [h01] at h0
    have h1 := hy_cover 1; rw [h12] at h1
    have h2 := hy_cover 2; rw [h23] at h2
    have h3 := hy_cover 3; rw [h34] at h3
    have h4 := hy_cover 4; rw [h45] at h4
    have hc0 := hno_consec y 0; rw [h01] at hc0
    have hc1 := hno_consec y 1; rw [h12] at hc1
    have hc2 := hno_consec y 2; rw [h23] at hc2
    have hc3 := hno_consec y 3; rw [h34] at hc3
    have hc4 := hno_consec y 4; rw [h45] at hc4
    rcases h0 with a0 | a1
    · have na1 : ¬ H.Adj y (v 1) := fun a1 => hc0 ⟨a0, a1⟩
      have a2 : H.Adj y (v 2) := h1.resolve_left na1
      have na3 : ¬ H.Adj y (v 3) := fun a3 => hc2 ⟨a2, a3⟩
      have a4 : H.Adj y (v 4) := h3.resolve_left na3
      exact hc4 ⟨a4, a0⟩
    · have na2 : ¬ H.Adj y (v 2) := fun a2 => hc1 ⟨a1, a2⟩
      have a3 : H.Adj y (v 3) := h2.resolve_left na2
      have na4 : ¬ H.Adj y (v 4) := fun a4 => hc3 ⟨a3, a4⟩
      have a0 : H.Adj y (v 0) := h4.resolve_left na4
      exact hc0 ⟨a0, a1⟩
  have hex_uniq_idx : ∀ x : C.supp, ∃! i : ZMod 5,
      ∀ j : ZMod 5, H.Adj x (v j) ↔ j = i + 1 ∨ i = j + 1 := by
    intro x
    obtain ⟨i₀, hi₀⟩ := hex_one_nbr x
    -- Edge x (v i₀) must be linked to v(i₀ + 2) v(i₀ + 3)!
    have hlink23 : H.Adj x (v (i₀ + 2)) ∨ H.Adj x (v (i₀ + 3)) := by
      have hc : H.Adj (v (i₀ + 2)) (v (i₀ + 3)) := (hv_adj (i₀ + 2) (i₀ + 3)).mpr (Or.inr (by ring))
      rcases hH_link x (v i₀) (v (i₀ + 2)) (v (i₀ + 3)) hi₀ hc with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        have := (hv_adj i₀ (i₀ + 2)).mp h
        rcases this with heq | heq
        · exact zmod5_ne_zero_3 (by linear_combination -heq)
        · exact zmod5_ne_zero_1 (by linear_combination heq)
      · exfalso
        have := (hv_adj i₀ (i₀ + 3)).mp h
        rcases this with heq | heq
        · exact zmod5_ne_zero_4 (by linear_combination -heq)
        · exact zmod5_ne_zero_2 (by linear_combination heq)
    -- Either x sees v(i₀) and v(i₀+2) [so i = i₀ + 1], or x sees v(i₀) and v(i₀+3) [so i = i₀ - 1]!
    have hbuild : ∀ i : ZMod 5, H.Adj x (v (i - 1)) → H.Adj x (v (i + 1)) →
        ∃! k : ZMod 5, ∀ j : ZMod 5, H.Adj x (v j) ↔ j = k + 1 ∨ k = j + 1 := by
      intro i hm hp
      have hspec : ∀ j : ZMod 5, H.Adj x (v j) ↔ j = i + 1 ∨ i = j + 1 := by
        intro j
        have hcase : j = i ∨ j = i + 1 ∨ j = i - 1 ∨ j = i + 2 ∨ j = i + 3 := by
          rcases zmod5_cases (j - i) with h | h | h | h | h
          · left; linear_combination h
          · right; left; linear_combination h
          · right; right; left; linear_combination h + zmod5_five
          · right; right; right; left; linear_combination h
          · right; right; right; right; linear_combination h
        rcases hcase with hji | rfl | rfl | rfl | rfl
        · rw [hji]
          constructor
          · intro h; exact (hno_consec x i ⟨h, hp⟩).elim
          · rintro (h | h) <;> exact (zmod5_ne_zero_1 (by linear_combination -h)).elim
        · exact ⟨fun _ => Or.inl rfl, fun _ => hp⟩
        · exact ⟨fun _ => Or.inr (by ring), fun _ => hm⟩
        · constructor
          · intro h; exact (hno_consec x (i + 1) ⟨hp, by convert h using 2; ring⟩).elim
          · rintro (h | h)
            · exact (zmod5_ne_zero_1 (by linear_combination h)).elim
            · exact (zmod5_ne_zero_3 (by linear_combination -h)).elim
        · constructor
          · intro h; exact (hno_consec x (i + 3) ⟨h, by convert hm using 2; linear_combination zmod5_five⟩).elim
          · rintro (h | h)
            · exact (zmod5_ne_zero_2 (by linear_combination h)).elim
            · exact (zmod5_ne_zero_4 (by linear_combination -h)).elim
      refine ⟨i, hspec, fun k hk => ?_⟩
      have hk1 := (hk (i + 1)).mp ((hspec (i + 1)).mpr (Or.inl rfl))
      have hk2 := (hk (i - 1)).mp ((hspec (i - 1)).mpr (Or.inr (by ring)))
      rcases hk1 with h1 | h1 <;> rcases hk2 with h2 | h2
      · linear_combination -h1
      · linear_combination -h1
      · exact (zmod5_ne_zero_4 (by linear_combination -h1 - h2)).elim
      · linear_combination h2
    rcases hlink23 with h2 | h3
    · exact hbuild (i₀ + 1) (by convert hi₀ using 2; ring) (by convert h2 using 2; ring)
    · exact hbuild (i₀ + 4) (by convert h3 using 2; ring) (by convert hi₀ using 2; linear_combination zmod5_five)
  -- Define idx : C.supp → ZMod 5
  let idx : C.supp → ZMod 5 := fun x => (hex_uniq_idx x).choose
  have hidx_spec : ∀ x : C.supp, ∀ j : ZMod 5, H.Adj x (v j) ↔ j = idx x + 1 ∨ idx x = j + 1 :=
    fun x => (hex_uniq_idx x).choose_spec.1
  -- Step 6: H.Adj x y ↔ idx x = idx y + 1 ∨ idx y = idx x + 1!
  have hH_adj_iff : ∀ x y : C.supp, H.Adj x y ↔ idx x = idx y + 1 ∨ idx y = idx x + 1 := by
    intro x y
    constructor
    · intro hxy
      rcases zmod5_cases (idx x - idx y) with h | h | h | h | h
      · exfalso
        have heq : idx x = idx y := by linear_combination h
        have hx1 : H.Adj x (v (idx x + 1)) := (hidx_spec x _).mpr (Or.inl rfl)
        have hy1 : H.Adj y (v (idx x + 1)) := (hidx_spec y _).mpr (Or.inl (by rw [heq]))
        exact hH_tri x y (v (idx x + 1)) hxy hy1 hx1
      · left; linear_combination h
      · right; linear_combination -h - zmod5_five
      · exfalso
        have heq : idx x = idx y + 2 := by linear_combination h
        have hx1 : H.Adj x (v (idx y + 1)) := (hidx_spec x _).mpr (Or.inr (by rw [heq]; ring))
        have hy1 : H.Adj y (v (idx y + 1)) := (hidx_spec y _).mpr (Or.inl rfl)
        exact hH_tri x y (v (idx y + 1)) hxy hy1 hx1
      · exfalso
        have heq : idx y = idx x + 2 := by linear_combination -h - zmod5_five
        have hx1 : H.Adj x (v (idx x + 1)) := (hidx_spec x _).mpr (Or.inl rfl)
        have hy1 : H.Adj y (v (idx x + 1)) := (hidx_spec y _).mpr (Or.inr (by rw [heq]; ring))
        exact hH_tri x y (v (idx x + 1)) hxy hy1 hx1
    · intro hadj_idx
      -- Symmetrically reduce to idx y = idx x + 1
      have hstep_adj : ∀ a b : C.supp, idx b = idx a + 1 → H.Adj a b := by
        intro a b hab
        set i := idx a
        have ha_m : H.Adj a (v (i - 1)) := (hidx_spec a _).mpr (Or.inr (by ring))
        have hb_p : H.Adj b (v (i + 2)) := (hidx_spec b _).mpr (Or.inl (by rw [hab]; ring))
        rcases hH_link a (v (i - 1)) b (v (i + 2)) ha_m hb_p with h | h | h | h
        · exact h
        · exfalso
          have := (hidx_spec a (i + 2)).mp h
          rcases this with heq | heq
          · exact zmod5_ne_zero_1 (by linear_combination heq)
          · exact zmod5_ne_zero_3 (by linear_combination -heq)
        · exfalso
          have := (hidx_spec b (i - 1)).mp h.symm
          rw [hab] at this
          rcases this with heq | heq
          · exact zmod5_ne_zero_3 (by linear_combination -heq)
          · exact zmod5_ne_zero_1 (by linear_combination heq)
        · exfalso
          have := (hv_adj (i - 1) (i + 2)).mp h
          rcases this with heq | heq
          · exact zmod5_ne_zero_4 (by linear_combination -heq)
          · exact zmod5_ne_zero_2 (by linear_combination heq)
      rcases hadj_idx with h | h
      · exact (hstep_adj y x h).symm
      · exact hstep_adj x y h
  -- Step 7: Each part A_i = {x | idx x = i} has size Δ / 2, and Even Δ!
  let A : ZMod 5 → Finset C.supp := fun i => Finset.univ.filter (fun x => idx x = i)
  have hpart_sum : ∀ i : ZMod 5, (A (i - 1)).card + (A (i + 1)).card = Δ := by
    intro i
    -- Use v i ∈ A i!
    have hvi_idx : idx (v i) = i := by
      have huniq := (hex_uniq_idx (v i)).choose_spec.2 i (fun j => (hv_adj i j).trans or_comm)
      exact huniq.symm
    have hnbr_eq : H.neighborFinset (v i) = A (i - 1) ∪ A (i + 1) := by
      ext y
      rw [SimpleGraph.mem_neighborFinset, hH_adj_iff, hvi_idx, Finset.mem_union,
        Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      constructor
      · rintro (h | h)
        · left; linear_combination -h
        · right; exact h
      · rintro (h | h)
        · left; linear_combination -h
        · right; exact h
    have hdisj : Disjoint (A (i - 1)) (A (i + 1)) := by
      rw [Finset.disjoint_filter]
      intro x _ h1 h2
      exact zmod5_ne_zero_2 (by linear_combination h1 - h2)
    have hcard := congrArg Finset.card hnbr_eq
    rw [SimpleGraph.card_neighborFinset_eq_degree, hH_deg (v i),
      Finset.card_union_of_disjoint hdisj] at hcard
    exact hcard.symm
  have h0 := hpart_sum 0
  have h1 := hpart_sum 1
  have h2 := hpart_sum 2
  have h3 := hpart_sum 3
  have h4 := hpart_sum 4
  rcases zmod5_add_eq with ⟨h40, h01, h10, h12, h21, h23, h32, h34, h43, h45⟩
  rw [h40, h01] at h0
  rw [h10, h12] at h1
  rw [h21, h23] at h2
  rw [h32, h34] at h3
  rw [h43, h45] at h4
  have hEv : Even Δ := ⟨(A 0).card, by omega⟩
  have hA_card : ∀ i : ZMod 5, (A i).card = Δ / 2 := by
    intro i; rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;> omega
  -- Step 8: Assemble the graph isomorphism H ≃g balancedC5Blowup (Δ / 2)!
  have heq_part : ∀ i : ZMod 5, Nonempty ({x : C.supp // idx x = i} ≃ Fin (Δ / 2)) := by
    intro i
    apply Fintype.card_eq.mp
    rw [Fintype.card_fin]
    have hcard_sub : Fintype.card {x : C.supp // idx x = i} = (A i).card := by
      rw [Fintype.card_subtype]
    rw [hcard_sub, hA_card i]
  let φ : ∀ i : ZMod 5, {x : C.supp // idx x = i} ≃ Fin (Δ / 2) := fun i => (heq_part i).some
  let toEquiv : C.supp ≃ ZMod 5 × Fin (Δ / 2) :=
    { toFun := fun x => (idx x, φ (idx x) ⟨x, rfl⟩)
      invFun := fun p => ((φ p.1).symm p.2).1
      left_inv := fun x => by simp
      right_inv := fun ⟨i, k⟩ => by
        have hidx_eq : idx ((φ i).symm k).1 = i := ((φ i).symm k).2
        apply Prod.ext hidx_eq
        dsimp only
        have hsub : ∀ (j : ZMod 5) (h : j = i) (y : {x : C.supp // idx x = j}),
            φ j y = φ i ⟨y.1, h ▸ y.2⟩ := by
          intro j h y; subst h; rfl
        rw [hsub _ hidx_eq]
        exact (φ i).apply_symm_apply k }
  let hiso : H ≃g balancedC5Blowup (Δ / 2) :=
    { toEquiv := toEquiv
      map_rel_iff' := by
        intro x y
        exact (hH_adj_iff x y).symm }
  exact ⟨hEv, C, hQC, ⟨hiso⟩⟩

end ErdosNesetril

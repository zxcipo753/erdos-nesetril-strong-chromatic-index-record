module

public import ErdosNesetril.MarkedCounts
public import ErdosNesetril.MomentsDeduction
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

@[expose] public section

/-!
# Section 3: Colored Induced-Map Counts `Y(n, g, r)` and Exact Identities

Formalizes all mathematical identities for the colored induced-map counts `Y(n, g, r)`
in a `Δ`-regular finite simple graph `G` with a nonempty strong clique `Q` (Section 3):
* Bitmask colored-pattern predicates (`isSubmask`, `isLinkedMask`, `validColored`).
* `Y_nonneg`, `Y_perm`, `Y_unlinked`.
* `Y_degree` (`eq:degree` — degree-extension `D` identities).
* `Y_attach` (`eq:multiply` — red-edge multiplication `L`/`U` identities).
* `Y_square` (`eq:square` — rooted colored flag-product `S` identities).
* `Y_defect` (`eq:defect` — `δ_Q = Y(3,3,1) + Y(3,7,1) + Y(3,7,3) + Y(3,7,7)`).
* `Y_moment` (Section 3.3 — all 10 monomials `1, t, m, s, t², mt, st, m², ms, s²`).
-/

namespace ErdosNesetril

/-! ### Colored Pattern Bitmask Primitives -/

/-- All-ones bitmask for the `sizeAt n` pairs on `n` vertices. -/
def allPairsMask (n : ℕ) : ℕ := (1 <<< sizeAt n) - 1

/-- Test whether bitmask `r` is a submask of `g` (`(r &&& g) == r`). -/
def isSubmask (r g : ℕ) : Bool := (r &&& g) == r

/-- Test whether every pair of red edges in `r` is linked in `g` (`n ≤ 6`, so pairs `< 15`). -/
def isLinkedMask (g r : ℕ) : Bool :=
  let rec go (e : ℕ) : Bool :=
    match e with
    | 0 => true
    | e' + 1 =>
      let rec inner (f : ℕ) : Bool :=
        match f with
        | 0 => true
        | f' + 1 =>
          (if (((r >>> e') &&& 1) == 1) && (((r >>> f') &&& 1) == 1)
           then isJoined g e' f' else true) && inner f'
      inner e' && go e'
  go 15

/-- Full validity predicate for a colored pattern `(n, g, r)` (`2 ≤ n ≤ 6`). -/
def validColored (n g r : ℕ) : Bool :=
  2 ≤ n && n ≤ 6 &&
  g < (1 <<< sizeAt n) &&
  0 < r && isSubmask r g &&
  isConnected n g &&
  isLinkedMask g r

/-- All `3^(|L|)` colored pairs `(h, q)` with `q ⊆ h ⊆ L` generated in one pass. -/
def subsetColored : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | b :: bs =>
    let rest := subsetColored bs
    let bit := 1 <<< b
    rest ++ rest.map (fun p => (p.1 ||| bit, p.2)) ++ rest.map (fun p => (p.1 ||| bit, p.2 ||| bit))

/-- All `3^(m²)` colored cross-edge states `(h, q)` between `[k, k+m)` and `[k+m, k+2*m)`. -/
def crossColored (k m : ℕ) : List (ℕ × ℕ) :=
  subsetColored (crossPairs k m)

lemma isSubmask_iff_testBit (r g : ℕ) :
    isSubmask r g = true ↔ ∀ b : ℕ, r.testBit b = true → g.testBit b = true := by
  unfold isSubmask
  rw [beq_iff_eq]
  constructor
  · intro h b hb
    have h1 := congrArg (fun x => x.testBit b) h
    rw [Nat.testBit_and, hb, Bool.true_and] at h1
    exact h1
  · intro h
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_and]
    cases hr : r.testBit b
    · simp
    · simp [h b hr]

lemma isSubmask_le {r g : ℕ} (h : isSubmask r g = true) : r ≤ g := by
  unfold isSubmask at h
  rw [beq_iff_eq] at h
  rw [← h]
  exact Nat.and_le_right

lemma isSubmask_lt {r g M : ℕ} (h : isSubmask r g = true) (hg : g < M) : r < M :=
  lt_of_le_of_lt (isSubmask_le h) hg

lemma isJoined_symm (g e f : ℕ) : isJoined g e f = isJoined g f e := by
  unfold isJoined
  simp only [hasEdge_symm g (pairEnd e).1 (pairEnd f).1,
    hasEdge_symm g (pairEnd e).1 (pairEnd f).2,
    hasEdge_symm g (pairEnd e).2 (pairEnd f).1,
    hasEdge_symm g (pairEnd e).2 (pairEnd f).2]
  cases hasEdge g (pairEnd f).1 (pairEnd e).1 <;>
  cases hasEdge g (pairEnd f).1 (pairEnd e).2 <;>
  cases hasEdge g (pairEnd f).2 (pairEnd e).1 <;>
  cases hasEdge g (pairEnd f).2 (pairEnd e).2 <;> rfl

lemma isLinkedMask_inner_eq_true (g r e' k : ℕ) :
    isLinkedMask.go.inner g r e' k = true ↔
      ∀ f < k, r.testBit e' = true → r.testBit f = true → isJoined g e' f = true := by
  induction k with
  | zero => simp [isLinkedMask.go.inner]
  | succ k' ih =>
    simp only [isLinkedMask.go.inner, Bool.and_eq_true, ih, ← nat_testBit_eq_shr_and]
    constructor
    · rintro ⟨h1, h2⟩ f hf he hf'
      by_cases hlt : f < k'
      · exact h2 f hlt he hf'
      · have : f = k' := by omega
        subst this
        simp only [he, hf', and_self, ↓reduceIte] at h1
        exact h1
    · intro hall
      refine ⟨?_, fun f hf => hall f (by omega)⟩
      split_ifs with hc
      · exact hall k' (by omega) hc.1 hc.2
      · rfl

lemma isLinkedMask_go_eq_true (g r k : ℕ) :
    isLinkedMask.go g r k = true ↔
      ∀ e < k, ∀ f < e, r.testBit e = true → r.testBit f = true → isJoined g e f = true := by
  induction k with
  | zero => simp [isLinkedMask.go]
  | succ k' ih =>
    simp only [isLinkedMask.go, Bool.and_eq_true, isLinkedMask_inner_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ e he f hfe hre hrf
      by_cases hlt : e < k'
      · exact h2 e hlt f hfe hre hrf
      · have : e = k' := by omega
        subst this
        exact h1 f hfe hre hrf
    · intro hall
      exact ⟨fun f hfk => hall k' (by omega) f hfk, fun e he => hall e (by omega)⟩

lemma isLinkedMask_eq_true_iff (g r : ℕ) :
    isLinkedMask g r = true ↔
      ∀ e < 15, ∀ f < e, r.testBit e = true → r.testBit f = true → isJoined g e f = true :=
  isLinkedMask_go_eq_true g r 15

lemma isLinkedMask_eq_false_iff (g r : ℕ) :
    isLinkedMask g r = false ↔
      ∃ e < 15, ∃ f < e, r.testBit e = true ∧ r.testBit f = true ∧ isJoined g e f = false := by
  rw [Bool.eq_false_iff, ne_eq, isLinkedMask_eq_true_iff]
  push Not
  simp only [Bool.eq_false_iff]

lemma subsetColored_nodup {L : List ℕ} (hnd : L.Nodup) :
    (subsetColored L).Nodup ∧
    ∀ p ∈ subsetColored L,
      isSubmask p.2 p.1 = true ∧
      (∀ b, p.1.testBit b = true → b ∈ L) ∧
      (∀ b, p.2.testBit b = true → b ∈ L) := by
  induction L with
  | nil =>
    refine ⟨by simp [subsetColored], fun p hp => ?_⟩
    simp only [subsetColored, List.mem_singleton] at hp
    subst hp
    refine ⟨by decide, fun b hb => by simp at hb, fun b hb => by simp at hb⟩
  | cons a bs ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hnd_bs, hsupp_bs⟩ := ih hnd.2
    have hnot_a : ∀ p ∈ subsetColored bs, p.1.testBit a = false ∧ p.2.testBit a = false := by
      intro p hp
      have hs := hsupp_bs p hp
      constructor
      · by_contra h; simp only [Bool.not_eq_false] at h; exact hnd.1 (hs.2.1 a h)
      · by_contra h; simp only [Bool.not_eq_false] at h; exact hnd.1 (hs.2.2 a h)
    let rest := subsetColored bs
    let m1 := rest.map (fun p => (p.1 ||| (1 <<< a), p.2))
    let m2 := rest.map (fun p => (p.1 ||| (1 <<< a), p.2 ||| (1 <<< a)))
    have hnd1 : m1.Nodup := by
      rw [List.nodup_map_iff_inj_on hnd_bs]
      intro p hp q hq heq
      simp only [Prod.mk.injEq] at heq
      apply Prod.ext
      · apply Nat.eq_of_testBit_eq; intro b
        by_cases hba : b = a
        · subst hba; rw [(hnot_a p hp).1, (hnot_a q hq).1]
        · have := congrArg (fun z => z.testBit b) heq.1
          simp only [Nat.testBit_or, testBit_one_shiftLeft_ne hba, Bool.or_false] at this
          exact this
      · exact heq.2
    have hnd2 : m2.Nodup := by
      rw [List.nodup_map_iff_inj_on hnd_bs]
      intro p hp q hq heq
      simp only [Prod.mk.injEq] at heq
      apply Prod.ext
      · apply Nat.eq_of_testBit_eq; intro b
        by_cases hba : b = a
        · subst hba; rw [(hnot_a p hp).1, (hnot_a q hq).1]
        · have := congrArg (fun z => z.testBit b) heq.1
          simp only [Nat.testBit_or, testBit_one_shiftLeft_ne hba, Bool.or_false] at this
          exact this
      · apply Nat.eq_of_testBit_eq; intro b
        by_cases hba : b = a
        · subst hba; rw [(hnot_a p hp).2, (hnot_a q hq).2]
        · have := congrArg (fun z => z.testBit b) heq.2
          simp only [Nat.testBit_or, testBit_one_shiftLeft_ne hba, Bool.or_false] at this
          exact this
    have hd01 : ∀ x ∈ rest, ∀ y ∈ m1, x ≠ y := by
      intro x hx y hy heq
      rcases List.mem_map.mp hy with ⟨z, _, rfl⟩
      have := congrArg (fun p => p.1.testBit a) heq
      simp [(hnot_a x hx).1] at this
    have hd02 : ∀ x ∈ rest, ∀ y ∈ m2, x ≠ y := by
      intro x hx y hy heq
      rcases List.mem_map.mp hy with ⟨z, _, rfl⟩
      have := congrArg (fun p => p.1.testBit a) heq
      simp [(hnot_a x hx).1] at this
    have hd12 : ∀ x ∈ m1, ∀ y ∈ m2, x ≠ y := by
      intro x hx y hy heq
      rcases List.mem_map.mp hx with ⟨z1, hz1, rfl⟩
      rcases List.mem_map.mp hy with ⟨z2, _, rfl⟩
      have := congrArg (fun p => p.2.testBit a) heq
      simp [(hnot_a z1 hz1).2] at this
    have hnd_all : (rest ++ m1 ++ m2).Nodup := by
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨hnd_bs, hnd1, hd01⟩, hnd2, ?_⟩
      intro x hx y hy
      rcases List.mem_append.mp hx with hx0 | hx1
      · exact hd02 x hx0 y hy
      · exact hd12 x hx1 y hy
    refine ⟨hnd_all, ?_⟩
    intro p hp
    simp only [subsetColored, List.mem_append, List.mem_map] at hp
    rcases hp with (hp | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
    · have hs := hsupp_bs p hp
      exact ⟨hs.1, fun b hb => List.mem_cons_of_mem a (hs.2.1 b hb),
        fun b hb => List.mem_cons_of_mem a (hs.2.2 b hb)⟩
    · have hs := hsupp_bs z hz
      refine ⟨(isSubmask_iff_testBit _ _).mpr fun b hb => ?_, ?_, ?_⟩
      · simp only [Nat.testBit_or, Bool.or_eq_true]
        exact Or.inl ((isSubmask_iff_testBit _ _).mp hs.1 b hb)
      · intro b hb
        simp only [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft_eq] at hb
        rcases hb with hzb | rfl
        · exact List.mem_cons_of_mem a (hs.2.1 b hzb)
        · exact List.mem_cons_self
      · intro b hb
        exact List.mem_cons_of_mem a (hs.2.2 b hb)
    · have hs := hsupp_bs z hz
      refine ⟨(isSubmask_iff_testBit _ _).mpr fun b hb => ?_, ?_, ?_⟩
      · simp only [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft_eq] at hb ⊢
        rcases hb with hzb | rfl
        · exact Or.inl ((isSubmask_iff_testBit _ _).mp hs.1 b hzb)
        · exact Or.inr rfl
      · intro b hb
        simp only [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft_eq] at hb
        rcases hb with hzb | rfl
        · exact List.mem_cons_of_mem a (hs.2.1 b hzb)
        · exact List.mem_cons_self
      · intro b hb
        simp only [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft_eq] at hb
        rcases hb with hzb | rfl
        · exact List.mem_cons_of_mem a (hs.2.2 b hzb)
        · exact List.mem_cons_self

lemma subsetColored_exists_unique {L : List ℕ} (hnd : L.Nodup) (P Q : ℕ → Bool)
    (hQP : ∀ b ∈ L, Q b = true → P b = true) :
    ∃! p, p ∈ subsetColored L ∧ (∀ b ∈ L, p.1.testBit b = P b ∧ p.2.testBit b = Q b) := by
  induction L with
  | nil =>
    refine ⟨(0, 0), ⟨by simp [subsetColored], fun _ h => by simp at h⟩, fun y ⟨hy, _⟩ => ?_⟩
    simp [subsetColored] at hy; exact hy
  | cons a bs ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨p₀, ⟨hp₀, hpp₀⟩, huniq⟩ := ih hnd.2 (fun b hb => hQP b (List.mem_cons_of_mem a hb))
    have hnot_a : ∀ y ∈ subsetColored bs, y.1.testBit a = false ∧ y.2.testBit a = false := by
      intro y hy
      have hs := (subsetColored_nodup hnd.2).2 y hy
      constructor
      · by_contra h; simp only [Bool.not_eq_false] at h; exact hnd.1 (hs.2.1 a h)
      · by_contra h; simp only [Bool.not_eq_false] at h; exact hnd.1 (hs.2.2 a h)
    cases hPa : P a <;> cases hQa : Q a
    · -- P a = false, Q a = false
      refine ⟨p₀, ⟨by simp [subsetColored, hp₀], fun b hb => ?_⟩, ?_⟩
      · rcases List.mem_cons.mp hb with rfl | hb'
        · rw [(hnot_a p₀ hp₀).1, (hnot_a p₀ hp₀).2, hPa, hQa]; exact ⟨rfl, rfl⟩
        · exact hpp₀ b hb'
      · rintro y ⟨hy, hpy⟩
        simp only [subsetColored, List.mem_append, List.mem_map] at hy
        rcases hy with (hy | ⟨z, _, rfl⟩) | ⟨z, _, rfl⟩
        · exact huniq y ⟨hy, fun b hb => hpy b (List.mem_cons_of_mem a hb)⟩
        · have := (hpy a List.mem_cons_self).1; simp [hPa] at this
        · have := (hpy a List.mem_cons_self).1; simp [hPa] at this
    · -- P a = false, Q a = true: impossible by hQP
      exact absurd (hQP a List.mem_cons_self hQa) (by simp [hPa])
    · -- P a = true, Q a = false
      refine ⟨(p₀.1 ||| (1 <<< a), p₀.2),
        ⟨by simp only [subsetColored, List.mem_append, List.mem_map]; left; right; exact ⟨p₀, hp₀, rfl⟩, fun b hb => ?_⟩, ?_⟩
      · rcases List.mem_cons.mp hb with rfl | hb'
        · simp [hPa, hQa, (hnot_a p₀ hp₀).2]
        · have hba : b ≠ a := fun h => hnd.1 (h ▸ hb')
          simp only [Nat.testBit_or, testBit_one_shiftLeft_ne hba, Bool.or_false]
          exact hpp₀ b hb'
      · rintro y ⟨hy, hpy⟩
        simp only [subsetColored, List.mem_append, List.mem_map] at hy
        rcases hy with (hy | ⟨z, hz, rfl⟩) | ⟨z, _, rfl⟩
        · have := (hpy a List.mem_cons_self).1
          rw [(hnot_a y hy).1, hPa] at this; exact absurd this (by decide)
        · have heq : z = p₀ := huniq z ⟨hz, fun b hb => by
            have hba : b ≠ a := fun h => hnd.1 (h ▸ hb)
            have h1 := hpy b (List.mem_cons_of_mem a hb)
            simp only [Nat.testBit_or, testBit_one_shiftLeft_ne hba, Bool.or_false] at h1
            exact h1⟩
          subst heq; rfl
        · have := (hpy a List.mem_cons_self).2; simp [hQa] at this
    · -- P a = true, Q a = true
      refine ⟨(p₀.1 ||| (1 <<< a), p₀.2 ||| (1 <<< a)),
        ⟨by simp only [subsetColored, List.mem_append, List.mem_map]; right; exact ⟨p₀, hp₀, rfl⟩, fun b hb => ?_⟩, ?_⟩
      · rcases List.mem_cons.mp hb with rfl | hb'
        · simp [hPa, hQa]
        · have hba : b ≠ a := fun h => hnd.1 (h ▸ hb')
          simp only [Nat.testBit_or, testBit_one_shiftLeft_ne hba, Bool.or_false]
          exact hpp₀ b hb'
      · rintro y ⟨hy, hpy⟩
        simp only [subsetColored, List.mem_append, List.mem_map] at hy
        rcases hy with (hy | ⟨z, _, rfl⟩) | ⟨z, hz, rfl⟩
        · have := (hpy a List.mem_cons_self).1
          rw [(hnot_a y hy).1, hPa] at this; exact absurd this (by decide)
        · have := (hpy a List.mem_cons_self).2
          rw [(hnot_a z (by assumption)).2, hQa] at this; exact absurd this (by decide)
        · have heq : z = p₀ := huniq z ⟨hz, fun b hb => by
            have hba : b ≠ a := fun h => hnd.1 (h ▸ hb)
            have h1 := hpy b (List.mem_cons_of_mem a hb)
            simp only [Nat.testBit_or, testBit_one_shiftLeft_ne hba, Bool.or_false] at h1
            exact h1⟩
          subst heq; rfl

/-! ### Colored Induced-Map Count `Y(n, g, r)` (`eq:counts`) -/

section ColoredY

variable {V : Type*}

/-- Colored induced-map predicate: `ψ : Fin n → V` preserves nonedges, blue edges, and red (`Q`) edges. -/
def IsColoredMap (G : SimpleGraph V) (Q : Finset (Sym2 V)) (n g r : ℕ) (ψ : Fin n → V) : Prop :=
  IsInducedMap G n g ψ ∧ ∀ a b : Fin n, s(ψ a, ψ b) ∈ Q ↔ hasEdge r a.1 b.1 = true

instance instDecidableIsColoredMap [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Q : Finset (Sym2 V)) (n g r : ℕ) (ψ : Fin n → V) :
    Decidable (IsColoredMap G Q n g r ψ) := by
  unfold IsColoredMap; infer_instance

/-- Unnormalized count of colored induced maps `ψ : Fin n → V`. -/
noncomputable def Ysum [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Q : Finset (Sym2 V)) (n g r : ℕ) : ℝ :=
  (((Finset.univ : Finset (Fin n → V)).filter (fun ψ => IsColoredMap G Q n g r ψ)).card : ℝ)

/-- Normalized colored count `Y(n, g, r) = Ysum(n, g, r) / (2 |Q| Δ^(n - 2))` (`eq:counts`). -/
noncomputable def Y [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ : ℕ) (Q : Finset (Sym2 V)) (n g r : ℕ) : ℝ :=
  Ysum G Q n g r / (2 * (Q.card : ℝ) * (Δ : ℝ) ^ (n - 2))

lemma Ysum_eq_sum [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Q : Finset (Sym2 V)) (n g r : ℕ) :
    Ysum G Q n g r = ∑ ψ : Fin n → V, if IsColoredMap G Q n g r ψ then (1 : ℝ) else 0 := by
  unfold Ysum
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro ψ _; split_ifs <;> simp

lemma Ysum_nonneg [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Q : Finset (Sym2 V)) (n g r : ℕ) :
    0 ≤ Ysum G Q n g r := by
  unfold Ysum; exact Nat.cast_nonneg _

lemma Y_nonneg [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ : ℕ) (Q : Finset (Sym2 V)) (n g r : ℕ) :
    0 ≤ Y G Δ Q n g r := by
  unfold Y
  exact div_nonneg (Ysum_nonneg G Q n g r) (by positivity)

/-- Relabeling invariance of `Ysum` under any valid permutation `perm`. -/
lemma Ysum_perm [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Q : Finset (Sym2 V)} {n perm g r : ℕ} (hn : n ≤ 6) (hv : isValidPerm n perm = true) :
    Ysum G Q n (relabelMask n perm g) (relabelMask n perm r) = Ysum G Q n g r := by
  rw [Ysum_eq_sum, Ysum_eq_sum]
  let σ : Fin n ≃ Fin n := permEquiv n perm hv
  refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl V)) _ _ ?_
  intro ψ
  have hcomp : Equiv.arrowCongr σ.symm (Equiv.refl V) ψ = ψ ∘ σ := rfl
  rw [hcomp]
  have him : IsColoredMap G Q n (relabelMask n perm g) (relabelMask n perm r) ψ ↔
      IsColoredMap G Q n g r (ψ ∘ σ) := by
    constructor
    · rintro ⟨hg, hr⟩
      refine ⟨fun a b => ?_, fun a b => ?_⟩
      · have h1 := hg (σ a) (σ b)
        simp only [Function.comp_apply]
        rw [h1]
        exact Eq.to_iff (congrArg (· = true) (relabelMask_hasEdge (g := g) hn hv a b))
      · have h1 := hr (σ a) (σ b)
        simp only [Function.comp_apply]
        rw [h1]
        exact Eq.to_iff (congrArg (· = true) (relabelMask_hasEdge (g := r) hn hv a b))
    · rintro ⟨hg, hr⟩
      refine ⟨fun a b => ?_, fun a b => ?_⟩
      · have h1 := hg (σ.symm a) (σ.symm b)
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1
        rw [h1]
        have h2 := relabelMask_hasEdge (g := g) hn hv (σ.symm a) (σ.symm b)
        have ha : pAt perm (σ.symm a).1 = a.1 := congrArg Fin.val (σ.apply_symm_apply a)
        have hb : pAt perm (σ.symm b).1 = b.1 := congrArg Fin.val (σ.apply_symm_apply b)
        rw [ha, hb] at h2
        exact Eq.to_iff (congrArg (· = true) h2.symm)
      · have h1 := hr (σ.symm a) (σ.symm b)
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1
        rw [h1]
        have h2 := relabelMask_hasEdge (g := r) hn hv (σ.symm a) (σ.symm b)
        have ha : pAt perm (σ.symm a).1 = a.1 := congrArg Fin.val (σ.apply_symm_apply a)
        have hb : pAt perm (σ.symm b).1 = b.1 := congrArg Fin.val (σ.apply_symm_apply b)
        rw [ha, hb] at h2
        exact Eq.to_iff (congrArg (· = true) h2.symm)
  by_cases h : IsColoredMap G Q n (relabelMask n perm g) (relabelMask n perm r) ψ
  · simp only [h, him.mp h, ↓reduceIte]
  · simp only [h, mt him.mpr h, ↓reduceIte]

/-- Relabeling invariance of `Y` under any valid permutation `perm`. -/
lemma Y_perm [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} {Q : Finset (Sym2 V)} {n perm g r : ℕ} (hn : n ≤ 6) (hv : isValidPerm n perm = true) :
    Y G Δ Q n (relabelMask n perm g) (relabelMask n perm r) = Y G Δ Q n g r := by
  unfold Y; rw [Ysum_perm hn hv]

/-- Any pattern with unlinked red edges has `Y = 0` when `Q` is a strong clique. -/
lemma Y_unlinked [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} {Q : Finset (Sym2 V)} (hQ : IsStrongClique G Q)
    {n g r : ℕ} (hn : n ≤ 6) (hg : g < 1 <<< sizeAt n) (hrg : isSubmask r g = true)
    (hun : isLinkedMask g r = false) :
    Y G Δ Q n g r = 0 := by
  unfold Y
  suffices h0 : Ysum G Q n g r = 0 by rw [h0, zero_div]
  rw [Ysum_eq_sum]
  apply Finset.sum_eq_zero
  intro ψ _
  split_ifs with hcm
  · exfalso
    rcases (isLinkedMask_eq_false_iff g r).mp hun with ⟨e, he15, f, hfe, hre, hrf, hnj⟩
    have hr_lt : r < 1 <<< sizeAt n := isSubmask_lt hrg hg
    have he_sz : e < sizeAt n := by
      by_contra hge
      have : r.testBit e = false := by
        apply testBit_false_of_lt_pow
        rw [Nat.shiftLeft_eq, one_mul] at hr_lt
        exact lt_of_lt_of_le hr_lt (Nat.pow_le_pow_right (by omega) (by omega))
      rw [this] at hre; exact absurd hre (by decide)
    have hf_sz : f < sizeAt n := by omega
    rcases pairEnd_lt_of_lt_sizeAt hn he_sz with ⟨he1, he2, heidx⟩
    rcases pairEnd_lt_of_lt_sizeAt hn hf_sz with ⟨hf1, hf2, hfidx⟩
    let a : Fin n := ⟨(pairEnd e).1, by omega⟩
    let b : Fin n := ⟨(pairEnd e).2, he2⟩
    let c : Fin n := ⟨(pairEnd f).1, by omega⟩
    let d : Fin n := ⟨(pairEnd f).2, hf2⟩
    have hre' : hasEdge r a.1 b.1 = true := by
      rw [hasEdge_iff_testBit]; exact ⟨by dsimp [a, b]; omega, by rwa [heidx]⟩
    have hrf' : hasEdge r c.1 d.1 = true := by
      rw [hasEdge_iff_testBit]; exact ⟨by dsimp [c, d]; omega, by rwa [hfidx]⟩
    have hQ1 : s(ψ a, ψ b) ∈ Q := (hcm.2 a b).mpr hre'
    have hQ2 : s(ψ c, ψ d) ∈ Q := (hcm.2 c d).mpr hrf'
    rcases hQ.2 _ hQ1 _ hQ2 with ⟨x, hx, y, hy, hxy⟩
    simp only [Sym2.mem_iff] at hx hy
    unfold isJoined at hnj
    simp only [Bool.or_eq_false_iff] at hnj
    rcases hnj with ⟨⟨⟨h_ac, h_ad⟩, h_bc⟩, h_bd⟩
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd ((hcm.1 a c).mp hxy) (by simp [a, c, h_ac])
    · exact absurd ((hcm.1 a d).mp hxy) (by simp [a, d, h_ad])
    · exact absurd ((hcm.1 b c).mp hxy) (by simp [b, c, h_bc])
    · exact absurd ((hcm.1 b d).mp hxy) (by simp [b, d, h_bd])
  · rfl

/-! ### Helper: Encoding a Subset of `Fin n` as a Bitmask `< 2^n` -/

lemma foldl_bitmask_testBit (n : ℕ) (P : Fin n → Bool) (k : ℕ) :
    ((List.finRange n).foldl (fun acc i => if P i = true then acc ||| (1 <<< i.1) else acc) 0).testBit k =
      decide (∃ hk : k < n, P ⟨k, hk⟩ = true) := by
  have hfold : ∀ (L : List (Fin n)) (acc : ℕ) (k : ℕ),
      (L.foldl (fun a i => if P i = true then a ||| (1 <<< i.1) else a) acc).testBit k = true ↔
      acc.testBit k = true ∨ ∃ i ∈ L, i.1 = k ∧ P i = true := by
    intro L
    induction L with
    | nil => intro acc k; simp
    | cons j js ih =>
      intro acc k
      simp only [List.foldl_cons, ih]
      split_ifs with hj
      · simp only [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft_eq]
        constructor
        · rintro ((hacc | hjk) | ⟨i, hi, hik, hia⟩)
          · exact Or.inl hacc
          · exact Or.inr ⟨j, List.mem_cons_self, hjk, hj⟩
          · exact Or.inr ⟨i, List.mem_cons_of_mem j hi, hik, hia⟩
        · rintro (hacc | ⟨i, hi, hik, hia⟩)
          · exact Or.inl (Or.inl hacc)
          · rcases List.mem_cons.mp hi with rfl | hi'
            · exact Or.inl (Or.inr hik)
            · exact Or.inr ⟨i, hi', hik, hia⟩
      · constructor
        · rintro (hacc | ⟨i, hi, hik, hia⟩)
          · exact Or.inl hacc
          · exact Or.inr ⟨i, List.mem_cons_of_mem j hi, hik, hia⟩
        · rintro (hacc | ⟨i, hi, hik, hia⟩)
          · exact Or.inl hacc
          · rcases List.mem_cons.mp hi with rfl | hi'
            · exact absurd hia hj
            · exact Or.inr ⟨i, hi', hik, hia⟩
  apply Bool.eq_iff_iff.mpr
  rw [hfold (List.finRange n) 0 k]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, decide_eq_true_eq, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, rfl, hi⟩; exact ⟨i.2, hi⟩
  · rintro ⟨hk, hi⟩; exact ⟨⟨k, hk⟩, rfl, hi⟩

lemma foldl_bitmask_lt (n : ℕ) (P : Fin n → Bool) :
    (List.finRange n).foldl (fun acc i => if P i = true then acc ||| (1 <<< i.1) else acc) 0 < 1 <<< n := by
  rw [Nat.shiftLeft_eq, one_mul]
  apply Nat.lt_pow_two_of_testBit
  intro k hk
  rw [foldl_bitmask_testBit]
  simp [show ¬ (k < n) by omega]

/-! ### Degree-Extension Identity (`eq:degree`, `D` records) -/

section WithFintypeDecEq

variable [Fintype V] [DecidableEq V]

/-- Exact colored degree-extension identity (`eq:degree`). -/
lemma Y_degree {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hreg : ∀ z : V, G.degree z = Δ) {Q : Finset (Sym2 V)} (hQ : Q ⊆ G.edgeFinset)
    {n g r v : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5)
    (hg : g < 1 <<< sizeAt n) (hrg : isSubmask r g = true) (hv : v < n) :
    Y G Δ Q n g r =
      ∑ a ∈ (Finset.range (1 <<< n)).filter (fun a => ((a >>> v) &&& 1) == 1),
        ∑ b ∈ (Finset.range (1 <<< n)).filter (fun b => isSubmask b a),
          Y G Δ Q (n + 1) (g ||| (a <<< sizeAt n)) (r ||| (b <<< sizeAt n)) := by
  unfold Y
  have hpow : (Δ : ℝ) ^ (n + 1 - 2) = (Δ : ℝ) ^ (n - 2) * (Δ : ℝ) := by
    have : n + 1 - 2 = (n - 2) + 1 := by omega
    rw [this, pow_succ]
  simp_rw [← Finset.sum_div]
  rw [hpow]
  have hden : 2 * (Q.card : ℝ) * ((Δ : ℝ) ^ (n - 2) * (Δ : ℝ)) =
      (2 * (Q.card : ℝ) * (Δ : ℝ) ^ (n - 2)) * (Δ : ℝ) := by ring
  rw [hden]
  conv_rhs => rw [← div_div]
  have hΔne : (Δ : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hΔne]
  rw [div_mul_eq_mul_div, mul_comm (Ysum G Q n g r)]
  congr 1
  -- Prove `Δ * Ysum G Q n g r = ∑ a, ∑ b, Ysum G Q (n + 1) (g ||| (a <<< sizeAt n)) (r ||| (b <<< sizeAt n))`
  simp_rw [Ysum_eq_sum]
  have hg_tb : ∀ k ≥ sizeAt n, g.testBit k = false := by
    intro k hk
    apply testBit_false_of_lt_pow
    rw [Nat.shiftLeft_eq, one_mul] at hg
    exact lt_of_lt_of_le hg (Nat.pow_le_pow_right (by omega) hk)
  have hr_lt : r < 1 <<< sizeAt n := isSubmask_lt hrg hg
  have hr_tb : ∀ k ≥ sizeAt n, r.testBit k = false := by
    intro k hk
    apply testBit_false_of_lt_pow
    rw [Nat.shiftLeft_eq, one_mul] at hr_lt
    exact lt_of_lt_of_le hr_lt (Nat.pow_le_pow_right (by omega) hk)
  let splitEquiv : (Fin (n + 1) → V) ≃ (Fin n → V) × V :=
    { toFun := fun ψ => (fun i => ψ ⟨i.1, by omega⟩, ψ ⟨n, by omega⟩)
      invFun := fun ⟨ψ', x⟩ i => if h : i.1 < n then ψ' ⟨i.1, h⟩ else x
      left_inv := fun ψ => by
        ext i; dsimp only; split_ifs with h
        · rfl
        · congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun ⟨ψ', x⟩ => by
        apply Prod.ext
        · ext i; simp [i.2]
        · simp }
  -- Swap sum over `(a, b)` inside sum over `ψ : Fin (n+1) → V` and split via `splitEquiv`
  trans ∑ ψ : Fin (n + 1) → V,
        ∑ a ∈ (Finset.range (1 <<< n)).filter (fun a => ((a >>> v) &&& 1) == 1),
          ∑ b ∈ (Finset.range (1 <<< n)).filter (fun b => isSubmask b a),
            if IsColoredMap G Q (n + 1) (g ||| (a <<< sizeAt n)) (r ||| (b <<< sizeAt n)) ψ
            then (1 : ℝ) else 0
  swap
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    exact Finset.sum_comm
  rw [Finset.mul_sum]
  symm
  rw [show (∑ ψ : Fin (n + 1) → V, _) =
      ∑ p : (Fin n → V) × V,
        ∑ a ∈ (Finset.range (1 <<< n)).filter (fun a => ((a >>> v) &&& 1) == 1),
          ∑ b ∈ (Finset.range (1 <<< n)).filter (fun b => isSubmask b a),
            if IsColoredMap G Q (n + 1) (g ||| (a <<< sizeAt n)) (r ||| (b <<< sizeAt n)) (splitEquiv.symm p)
            then (1 : ℝ) else 0 from
    Fintype.sum_equiv splitEquiv _ _ fun ψ => by rw [splitEquiv.symm_apply_apply]]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ψ' _
  -- Rewrite inner `IsColoredMap` in terms of `ψ'` and `x`
  have hcm_iff : ∀ (x : V) (a b : ℕ),
      a.testBit v = true →
      (IsColoredMap G Q (n + 1) (g ||| (a <<< sizeAt n)) (r ||| (b <<< sizeAt n)) (splitEquiv.symm (ψ', x)) ↔
       IsColoredMap G Q n g r ψ' ∧ G.Adj (ψ' ⟨v, hv⟩) x ∧
       (∀ i : Fin n, G.Adj (ψ' i) x ↔ a.testBit i.1 = true) ∧
       (∀ i : Fin n, s(ψ' i, x) ∈ Q ↔ b.testBit i.1 = true)) := by
    intro x a b hav
    set φ := splitEquiv.symm (ψ', x)
    have hφ_lt : ∀ i : Fin n, φ ⟨i.1, by omega⟩ = ψ' i := fun i => by
      dsimp only [φ, splitEquiv, Equiv.coe_fn_symm_mk]; simp [i.2]
    have hφ_n : φ ⟨n, by omega⟩ = x := by
      dsimp only [φ, splitEquiv, Equiv.coe_fn_symm_mk]; simp
    constructor
    · rintro ⟨hg1, hr1⟩
      have hg' : IsInducedMap G n g ψ' := fun p q => by
        have h := hg1 ⟨p.1, by omega⟩ ⟨q.1, by omega⟩
        rw [hφ_lt p, hφ_lt q] at h
        rw [h, hasEdge_iff_testBit, hasEdge_iff_testBit]
        by_cases hpq : p.1 = q.1
        · simp [hpq]
        · have hlt : pairIdx p.1 q.1 < sizeAt n := pairIdx_lt_sizeAt p.2 q.2 hpq
          simp [hpq, Nat.testBit_or, Nat.testBit_shiftLeft, show ¬ (sizeAt n ≤ pairIdx p.1 q.1) by omega]
      have hr' : ∀ p q : Fin n, s(ψ' p, ψ' q) ∈ Q ↔ hasEdge r p.1 q.1 = true := fun p q => by
        have h := hr1 ⟨p.1, by omega⟩ ⟨q.1, by omega⟩
        rw [hφ_lt p, hφ_lt q] at h
        rw [h, hasEdge_iff_testBit, hasEdge_iff_testBit]
        by_cases hpq : p.1 = q.1
        · simp [hpq]
        · have hlt : pairIdx p.1 q.1 < sizeAt n := pairIdx_lt_sizeAt p.2 q.2 hpq
          simp [hpq, Nat.testBit_or, Nat.testBit_shiftLeft, show ¬ (sizeAt n ≤ pairIdx p.1 q.1) by omega]
      have hna : ∀ i : Fin n, G.Adj (ψ' i) x ↔ a.testBit i.1 = true := fun i => by
        have h := hg1 ⟨i.1, by omega⟩ ⟨n, by omega⟩
        rw [hφ_lt i, hφ_n] at h
        rw [h, hasEdge_iff_testBit, pairIdx_ge_sizeAt_of_right i.2,
          Nat.testBit_or, Nat.testBit_shiftLeft, hg_tb _ (by omega)]
        simp [show i.1 ≠ n by omega]
      have hnb : ∀ i : Fin n, s(ψ' i, x) ∈ Q ↔ b.testBit i.1 = true := fun i => by
        have h := hr1 ⟨i.1, by omega⟩ ⟨n, by omega⟩
        rw [hφ_lt i, hφ_n] at h
        rw [h, hasEdge_iff_testBit, pairIdx_ge_sizeAt_of_right i.2,
          Nat.testBit_or, Nat.testBit_shiftLeft, hr_tb _ (by omega)]
        simp [show i.1 ≠ n by omega]
      exact ⟨⟨hg', hr'⟩, (hna ⟨v, hv⟩).mpr hav, hna, hnb⟩
    · rintro ⟨⟨hg', hr'⟩, _, hna, hnb⟩
      refine ⟨fun p q => ?_, fun p q => ?_⟩
      · by_cases hp : p.1 < n <;> by_cases hq : q.1 < n
        · have hp' : φ p = ψ' ⟨p.1, hp⟩ := hφ_lt ⟨p.1, hp⟩
          have hq' : φ q = ψ' ⟨q.1, hq⟩ := hφ_lt ⟨q.1, hq⟩
          rw [hp', hq', hg' ⟨p.1, hp⟩ ⟨q.1, hq⟩, hasEdge_iff_testBit, hasEdge_iff_testBit]
          by_cases hpq : p.1 = q.1
          · simp [hpq]
          · have hlt : pairIdx p.1 q.1 < sizeAt n := pairIdx_lt_sizeAt hp hq hpq
            simp [hpq, Nat.testBit_or, Nat.testBit_shiftLeft, show ¬ (sizeAt n ≤ pairIdx p.1 q.1) by omega]
        · have hqn : q = ⟨n, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hqn, hφ_lt ⟨p.1, hp⟩, hφ_n, hna ⟨p.1, hp⟩, hasEdge_iff_testBit,
            pairIdx_ge_sizeAt_of_right hp, Nat.testBit_or, Nat.testBit_shiftLeft, hg_tb _ (by omega)]
          simp [show p.1 ≠ n by omega]
        · have hpn : p = ⟨n, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hpn, hφ_n, hφ_lt ⟨q.1, hq⟩, SimpleGraph.adj_comm, hna ⟨q.1, hq⟩, hasEdge_symm,
            hasEdge_iff_testBit, pairIdx_ge_sizeAt_of_right hq, Nat.testBit_or, Nat.testBit_shiftLeft,
            hg_tb _ (by omega)]
          simp [show q.1 ≠ n by omega]
        · have hpn : p = ⟨n, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hqn : q = ⟨n, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hpn, hqn]; simp [hasEdge_irrefl]
      · by_cases hp : p.1 < n <;> by_cases hq : q.1 < n
        · have hp' : φ p = ψ' ⟨p.1, hp⟩ := hφ_lt ⟨p.1, hp⟩
          have hq' : φ q = ψ' ⟨q.1, hq⟩ := hφ_lt ⟨q.1, hq⟩
          rw [hp', hq', hr' ⟨p.1, hp⟩ ⟨q.1, hq⟩, hasEdge_iff_testBit, hasEdge_iff_testBit]
          by_cases hpq : p.1 = q.1
          · simp [hpq]
          · have hlt : pairIdx p.1 q.1 < sizeAt n := pairIdx_lt_sizeAt hp hq hpq
            simp [hpq, Nat.testBit_or, Nat.testBit_shiftLeft, show ¬ (sizeAt n ≤ pairIdx p.1 q.1) by omega]
        · have hqn : q = ⟨n, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hqn, hφ_lt ⟨p.1, hp⟩, hφ_n, hnb ⟨p.1, hp⟩, hasEdge_iff_testBit,
            pairIdx_ge_sizeAt_of_right hp, Nat.testBit_or, Nat.testBit_shiftLeft, hr_tb _ (by omega)]
          simp [show p.1 ≠ n by omega]
        · have hpn : p = ⟨n, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hpn, hφ_n, hφ_lt ⟨q.1, hq⟩, Sym2.eq_swap, hnb ⟨q.1, hq⟩, hasEdge_symm,
            hasEdge_iff_testBit, pairIdx_ge_sizeAt_of_right hq, Nat.testBit_or, Nat.testBit_shiftLeft,
            hr_tb _ (by omega)]
          simp [show q.1 ≠ n by omega]
        · have hpn : p = ⟨n, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hqn : q = ⟨n, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hpn, hqn, hasEdge_irrefl]
          simp only [Bool.false_eq_true, iff_false]
          intro hmem
          exact G.loopless.irrefl _ (SimpleGraph.mem_edgeFinset.mp (hQ hmem))
  by_cases him : IsColoredMap G Q n g r ψ'
  · simp only [him, ↓reduceIte, mul_one]
    have hinner : ∀ x : V,
        (∑ a ∈ (Finset.range (1 <<< n)).filter (fun a => ((a >>> v) &&& 1) == 1),
          ∑ b ∈ (Finset.range (1 <<< n)).filter (fun b => isSubmask b a),
            if IsColoredMap G Q (n + 1) (g ||| (a <<< sizeAt n)) (r ||| (b <<< sizeAt n))
              (splitEquiv.symm (ψ', x))
            then (1 : ℝ) else 0) =
        if G.Adj (ψ' ⟨v, hv⟩) x then 1 else 0 := by
      intro x
      by_cases hadj : G.Adj (ψ' ⟨v, hv⟩) x
      · simp only [hadj, ↓reduceIte]
        let a₀ : ℕ := (List.finRange n).foldl
          (fun acc i => if decide (G.Adj (ψ' i) x) = true then acc ||| (1 <<< i.1) else acc) 0
        let b₀ : ℕ := (List.finRange n).foldl
          (fun acc i => if decide (s(ψ' i, x) ∈ Q) = true then acc ||| (1 <<< i.1) else acc) 0
        have ha₀_tb : ∀ k, a₀.testBit k = decide (∃ hk : k < n, G.Adj (ψ' ⟨k, hk⟩) x) := by
          intro k; dsimp only [a₀]; simpa using foldl_bitmask_testBit n (fun i => decide (G.Adj (ψ' i) x)) k
        have hb₀_tb : ∀ k, b₀.testBit k = decide (∃ hk : k < n, s(ψ' ⟨k, hk⟩, x) ∈ Q) := by
          intro k; dsimp only [b₀]; simpa using foldl_bitmask_testBit n (fun i => decide (s(ψ' i, x) ∈ Q)) k
        have ha₀_lt : a₀ < 1 <<< n := foldl_bitmask_lt n (fun i => decide (G.Adj (ψ' i) x))
        have hb₀_lt : b₀ < 1 <<< n := foldl_bitmask_lt n (fun i => decide (s(ψ' i, x) ∈ Q))
        have hba₀ : isSubmask b₀ a₀ = true := by
          rw [isSubmask_iff_testBit]
          intro k hk
          rw [hb₀_tb, decide_eq_true_eq] at hk
          rcases hk with ⟨hk, hq⟩
          rw [ha₀_tb, decide_eq_true_eq]
          exact ⟨hk, SimpleGraph.mem_edgeFinset.mp (hQ hq)⟩
        have ha₀_mem : a₀ ∈ (Finset.range (1 <<< n)).filter (fun a => ((a >>> v) &&& 1) == 1) := by
          rw [Finset.mem_filter, Finset.mem_range, ← nat_testBit_eq_shr_and, ha₀_tb]
          exact ⟨ha₀_lt, by simp [hv, hadj]⟩
        have hb₀_mem : b₀ ∈ (Finset.range (1 <<< n)).filter (fun b => isSubmask b a₀) := by
          rw [Finset.mem_filter, Finset.mem_range]; exact ⟨hb₀_lt, hba₀⟩
        rw [Finset.sum_eq_single a₀]
        · rw [Finset.sum_eq_single b₀]
          · have hav : a₀.testBit v = true := by rw [ha₀_tb]; simp [hv, hadj]
            have hmatch := (hcm_iff x a₀ b₀ hav).mpr ⟨him, hadj,
              fun i => by rw [ha₀_tb]; simp [i.2],
              fun i => by rw [hb₀_tb]; simp [i.2]⟩
            simp only [hmatch, ↓reduceIte]
          · intro b hb hne
            have hav : a₀.testBit v = true := by rw [ha₀_tb]; simp [hv, hadj]
            rw [ite_eq_right_iff]; intro hcm; exfalso
            have hnb := ((hcm_iff x a₀ b hav).mp hcm).2.2.2
            apply hne
            rw [Finset.mem_filter, Finset.mem_range] at hb
            apply Nat.eq_of_testBit_eq
            intro k
            by_cases hk : k < n
            · rw [hb₀_tb]; apply Bool.eq_iff_iff.mpr; rw [← hnb ⟨k, hk⟩]; simp [hk]
            · rw [hb₀_tb]
              have h1 : b.testBit k = false := by
                apply testBit_false_of_lt_pow
                rw [Nat.shiftLeft_eq, one_mul] at hb
                exact lt_of_lt_of_le hb.1 (Nat.pow_le_pow_right (by omega) (by omega))
              simp [h1, hk]
          · intro hnot; exact absurd hb₀_mem hnot
        · intro a ha hne
          apply Finset.sum_eq_zero
          intro b _
          rw [Finset.mem_filter, Finset.mem_range] at ha
          have hav : a.testBit v = true := by rw [nat_testBit_eq_shr_and]; exact ha.2
          rw [ite_eq_right_iff]; intro hcm; exfalso
          have hna := ((hcm_iff x a b hav).mp hcm).2.2.1
          apply hne
          apply Nat.eq_of_testBit_eq
          intro k
          by_cases hk : k < n
          · rw [ha₀_tb]; apply Bool.eq_iff_iff.mpr; rw [← hna ⟨k, hk⟩]; simp [hk]
          · rw [ha₀_tb]
            have h1 : a.testBit k = false := by
              apply testBit_false_of_lt_pow
              rw [Nat.shiftLeft_eq, one_mul] at ha
              exact lt_of_lt_of_le ha.1 (Nat.pow_le_pow_right (by omega) (by omega))
            simp [h1, hk]
        · intro hnot; exact absurd ha₀_mem hnot
      · simp only [hadj, ↓reduceIte]
        apply Finset.sum_eq_zero; intro a ha
        apply Finset.sum_eq_zero; intro b _
        rw [Finset.mem_filter] at ha
        have hav : a.testBit v = true := by rw [nat_testBit_eq_shr_and]; exact ha.2
        rw [ite_eq_right_iff]; intro hcm; exfalso
        exact hadj ((hcm_iff x a b hav).mp hcm).2.1
    simp_rw [hinner]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter (fun x : V => G.Adj (ψ' ⟨v, hv⟩) x)).card = Δ := by
      rw [← hreg (ψ' ⟨v, hv⟩), ← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext x; simp [SimpleGraph.mem_neighborFinset]
    rw [hcard]
  · simp only [him, ↓reduceIte, mul_zero]
    apply Finset.sum_eq_zero; intro x _
    apply Finset.sum_eq_zero; intro a ha
    apply Finset.sum_eq_zero; intro b _
    rw [Finset.mem_filter] at ha
    have hav : a.testBit v = true := by rw [nat_testBit_eq_shr_and]; exact ha.2
    rw [ite_eq_right_iff]; intro hcm; exfalso
    exact him ((hcm_iff x a b hav).mp hcm).1

/-! ### Red-Edge Attachment Identity (`eq:multiply`, `L`/`U` records) -/

/-- The `2n` pair indices between `{0, ..., n-1}` and `{n, n+1}`. -/
def attachPairs (n : ℕ) : List ℕ :=
  (List.range n).map (fun i => pairIdx i n) ++ (List.range n).map (fun i => pairIdx i (n + 1))

lemma attachPairs_nodup {n : ℕ} (hn : n ≤ 4) : (attachPairs n).Nodup := by
  unfold attachPairs
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj heq
    rw [List.mem_range] at hi hj
    rw [pairIdx_ge_sizeAt_of_right hi, pairIdx_ge_sizeAt_of_right hj] at heq
    omega
  · rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj heq
    rw [List.mem_range] at hi hj
    rw [pairIdx_ge_sizeAt_of_right (by omega : i < n + 1),
        pairIdx_ge_sizeAt_of_right (by omega : j < n + 1)] at heq
    omega
  · intro x hx y hy heq
    rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    rcases List.mem_map.mp hy with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hi hj
    rw [pairIdx_ge_sizeAt_of_right hi, pairIdx_ge_sizeAt_of_right (by omega : j < n + 1)] at heq
    have hsz : sizeAt n + n = sizeAt (n + 1) := by
      unfold sizeAt; interval_cases n <;> decide
    omega

lemma mem_attachPairs_iff {n p : ℕ} :
    p ∈ attachPairs n ↔ (∃ i < n, pairIdx i n = p) ∨ (∃ i < n, pairIdx i (n + 1) = p) := by
  simp [attachPairs]

/-- Count of ordered pairs `(x, y)` with `s(x, y) ∈ Q` equals `2 * Q.card`. -/
lemma card_ordered_red {G : SimpleGraph V} [DecidableRel G.Adj]
    {Q : Finset (Sym2 V)} (hQ : Q ⊆ G.edgeFinset) :
    (Finset.univ.filter (fun p : V × V => s(p.1, p.2) ∈ Q)).card = 2 * Q.card := by
  have h1 : (Finset.univ.filter (fun p : V × V => s(p.1, p.2) ∈ Q)).card =
      ∑ v : V, (Finset.univ.filter (fun u : V => s(v, u) ∈ Q)).card := by
    simp only [Finset.card_filter, Fintype.sum_prod_type]
  rw [h1]
  have h2 : ∀ v : V, (Finset.univ.filter (fun u : V => s(v, u) ∈ Q)).card = redDeg Q v :=
    fun v => (redDeg_eq_card_neighbors hQ v).symm
  simp_rw [h2]
  exact sum_redDeg hQ

/-- Exact red-edge attachment identity (`eq:multiply`): `σ * Y(n, g, r) = (1/2) ∑ Y(n+2, ...)`. -/
lemma Y_attach {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    {Q : Finset (Sym2 V)} (hQ : IsStrongClique G Q) (hpos : 0 < Q.card)
    {n g r : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4)
    (hg : g < 1 <<< sizeAt n) (hr0 : 0 < r) (hrg : isSubmask r g = true) :
    ((Q.card : ℝ) / (Δ : ℝ) ^ 2) * Y G Δ Q n g r =
      (1 / 2 : ℝ) * (((subsetColored (attachPairs n)).filter (fun p => p.1 != 0)).map (fun p =>
        let nw := 1 <<< pairIdx n (n + 1)
        Y G Δ Q (n + 2) (g ||| p.1 ||| nw) (r ||| p.2 ||| nw))).sum := by
  have hnd_ap : (attachPairs n).Nodup := attachPairs_nodup hn4
  have hnd_sc : (subsetColored (attachPairs n)).Nodup := (subsetColored_nodup hnd_ap).1
  have hnd_filt : ((subsetColored (attachPairs n)).filter (fun p => p.1 != 0)).Nodup :=
    hnd_sc.filter _
  rw [← List.sum_toFinset _ hnd_filt]
  -- Clear denominators: reduce to `2 * Q.card * Ysum(n, g, r) = ∑ p, Ysum(n+2, ...)`
  have hden_n : (0 : ℝ) < 2 * (Q.card : ℝ) * (Δ : ℝ) ^ (n - 2) := by positivity
  have hpow : (Δ : ℝ) ^ (n + 2 - 2) = (Δ : ℝ) ^ (n - 2) * (Δ : ℝ) ^ 2 := by
    have : n + 2 - 2 = (n - 2) + 2 := by omega
    rw [this, pow_add]
  have hΔ2 : (Δ : ℝ) ^ 2 ≠ 0 := by positivity
  have hqne : (Q.card : ℝ) ≠ 0 := by positivity
  unfold Y
  rw [← Finset.sum_div, hpow]
  suffices hsum_eq : ((2 : ℝ) * (Q.card : ℝ)) * Ysum G Q n g r =
      ∑ p ∈ ((subsetColored (attachPairs n)).filter (fun p => p.1 != 0)).toFinset,
        Ysum G Q (n + 2) (g ||| p.1 ||| (1 <<< pairIdx n (n + 1)))
          (r ||| p.2 ||| (1 <<< pairIdx n (n + 1))) by
    rw [← hsum_eq]; field_simp
  -- Prove the unnormalized identity by splitting `Fin (n+2) → V` into `(Fin n → V) × (V × V)`
  simp_rw [Ysum_eq_sum]
  let nw : ℕ := 1 <<< pairIdx n (n + 1)
  have hnw_idx : pairIdx n (n + 1) = sizeAt (n + 1) + n := pairIdx_ge_sizeAt_of_right (by omega)
  have hsz_lt : sizeAt n < sizeAt (n + 1) + n := by
    unfold sizeAt; interval_cases n <;> decide
  have hsz_ap : ∀ b ∈ attachPairs n, sizeAt n ≤ b ∧ b < pairIdx n (n + 1) := by
    intro b hb
    rcases mem_attachPairs_iff.mp hb with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · rw [pairIdx_ge_sizeAt_of_right hi, hnw_idx]
      have : sizeAt n + n = sizeAt (n + 1) := by unfold sizeAt; interval_cases n <;> decide
      omega
    · rw [pairIdx_ge_sizeAt_of_right (by omega : i < n + 1), hnw_idx]
      have : sizeAt n ≤ sizeAt (n + 1) := sizeAt_mono (by omega)
      omega
  have hg_hi : ∀ k ≥ sizeAt n, g.testBit k = false := by
    intro k hk
    apply testBit_false_of_lt_pow
    rw [Nat.shiftLeft_eq, one_mul] at hg
    exact lt_of_lt_of_le hg (Nat.pow_le_pow_right (by omega) hk)
  have hr_lt : r < 1 <<< sizeAt n := isSubmask_lt hrg hg
  have hr_hi : ∀ k ≥ sizeAt n, r.testBit k = false := by
    intro k hk
    apply testBit_false_of_lt_pow
    rw [Nat.shiftLeft_eq, one_mul] at hr_lt
    exact lt_of_lt_of_le hr_lt (Nat.pow_le_pow_right (by omega) hk)
  let split2 : (Fin (n + 2) → V) ≃ (Fin n → V) × (V × V) :=
    { toFun := fun ψ => (fun i => ψ ⟨i.1, by omega⟩, (ψ ⟨n, by omega⟩, ψ ⟨n + 1, by omega⟩))
      invFun := fun ⟨ψ', x, y⟩ i =>
        if h1 : i.1 < n then ψ' ⟨i.1, h1⟩
        else if i.1 = n then x else y
      left_inv := fun ψ => by
        ext i; dsimp only; split_ifs with h1 h2
        · rfl
        · congr 1; apply Fin.ext; exact h2.symm
        · congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun ⟨ψ', x, y⟩ => by
        apply Prod.ext
        · ext i; simp [i.2]
        · apply Prod.ext <;> simp }
  rw [Finset.sum_comm]
  symm
  rw [show (∑ ψ : Fin (n + 2) → V, _) =
      ∑ t : (Fin n → V) × (V × V),
        ∑ p ∈ ((subsetColored (attachPairs n)).filter (fun p => p.1 != 0)).toFinset,
          if IsColoredMap G Q (n + 2) (g ||| p.1 ||| nw) (r ||| p.2 ||| nw) (split2.symm t)
          then (1 : ℝ) else 0 from
    Fintype.sum_equiv split2 _ _ fun ψ => by rw [split2.symm_apply_apply]]
  rw [Fintype.sum_prod_type]
  -- Rewrite RHS `(2 * Q.card) * ∑ ψ', [IsColoredMap ψ']` as `∑ ψ', ∑ xy, [IsColoredMap ψ' ∧ s(xy.1, xy.2) ∈ Q]`
  have hrhs_eq : (2 * (Q.card : ℝ)) * (∑ ψ' : Fin n → V, if IsColoredMap G Q n g r ψ' then (1 : ℝ) else 0) =
      ∑ ψ' : Fin n → V, ∑ xy : V × V, if IsColoredMap G Q n g r ψ' ∧ s(xy.1, xy.2) ∈ Q then (1 : ℝ) else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ψ' _
    by_cases him : IsColoredMap G Q n g r ψ'
    · simp only [him, true_and, ↓reduceIte, mul_one]
      have hc := card_ordered_red hQ.1
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hc]
      push_cast; rfl
    · simp [him]
  rw [hrhs_eq]
  apply Finset.sum_congr rfl; intro ψ' _
  apply Finset.sum_congr rfl; intro ⟨x, y⟩ _
  -- Characterize `IsColoredMap` of `split2.symm (ψ', x, y)` for any `p ∈ subsetColored (attachPairs n)`
  have hsupp_ap := (subsetColored_nodup hnd_ap).2
  have hcm_iff : ∀ p ∈ subsetColored (attachPairs n),
      (IsColoredMap G Q (n + 2) (g ||| p.1 ||| nw) (r ||| p.2 ||| nw) (split2.symm (ψ', x, y)) ↔
       IsColoredMap G Q n g r ψ' ∧ s(x, y) ∈ Q ∧
       (∀ i : Fin n, G.Adj (ψ' i) x ↔ p.1.testBit (pairIdx i.1 n) = true) ∧
       (∀ i : Fin n, G.Adj (ψ' i) y ↔ p.1.testBit (pairIdx i.1 (n + 1)) = true) ∧
       (∀ i : Fin n, s(ψ' i, x) ∈ Q ↔ p.2.testBit (pairIdx i.1 n) = true) ∧
       (∀ i : Fin n, s(ψ' i, y) ∈ Q ↔ p.2.testBit (pairIdx i.1 (n + 1)) = true)) := by
    intro p hp
    have hsp := hsupp_ap p hp
    have hp1_lt : ∀ b < sizeAt n, p.1.testBit b = false := fun b hb => by
      by_contra h; simp only [Bool.not_eq_false] at h
      have := (hsz_ap b (hsp.2.1 b h)).1; omega
    have hp2_lt : ∀ b < sizeAt n, p.2.testBit b = false := fun b hb => by
      by_contra h; simp only [Bool.not_eq_false] at h
      have := (hsz_ap b (hsp.2.2 b h)).1; omega
    have hp1_nw : p.1.testBit (pairIdx n (n + 1)) = false := by
      by_contra h; simp only [Bool.not_eq_false] at h
      have := (hsz_ap _ (hsp.2.1 _ h)).2; omega
    have hp2_nw : p.2.testBit (pairIdx n (n + 1)) = false := by
      by_contra h; simp only [Bool.not_eq_false] at h
      have := (hsz_ap _ (hsp.2.2 _ h)).2; omega
    set φ := split2.symm (ψ', x, y) with hφ_def
    have hφ_lt : ∀ i : Fin n, φ ⟨i.1, by omega⟩ = ψ' i := fun i => by
      dsimp only [φ, split2, Equiv.coe_fn_symm_mk]; simp [i.2]
    have hφ_n : φ ⟨n, by omega⟩ = x := by
      dsimp only [φ, split2, Equiv.coe_fn_symm_mk]; simp
    have hφ_n1 : φ ⟨n + 1, by omega⟩ = y := by
      dsimp only [φ, split2, Equiv.coe_fn_symm_mk]; simp
    constructor
    · rintro ⟨hg1, hr1⟩
      have hg' : IsInducedMap G n g ψ' := fun a b => by
        have h := hg1 ⟨a.1, by omega⟩ ⟨b.1, by omega⟩
        rw [hφ_lt a, hφ_lt b, hasEdge_iff_testBit] at h
        rw [hasEdge_iff_testBit]
        by_cases hab : a.1 = b.1
        · simp [hab] at h ⊢; exact h
        · have hlt : pairIdx a.1 b.1 < sizeAt n := pairIdx_lt_sizeAt a.2 b.2 hab
          have hne_nw : pairIdx a.1 b.1 ≠ pairIdx n (n + 1) := by rw [hnw_idx]; have := hsz_lt; omega
          simp only [hab, ne_eq, not_false_eq_true, true_and, Nat.testBit_or, hp1_lt _ hlt,
            nw, testBit_one_shiftLeft_ne hne_nw, Bool.or_false] at h ⊢
          exact h
      have hr' : ∀ a b : Fin n, s(ψ' a, ψ' b) ∈ Q ↔ hasEdge r a.1 b.1 = true := fun a b => by
        have h := hr1 ⟨a.1, by omega⟩ ⟨b.1, by omega⟩
        rw [hφ_lt a, hφ_lt b, hasEdge_iff_testBit] at h
        rw [hasEdge_iff_testBit]
        by_cases hab : a.1 = b.1
        · simp [hab] at h ⊢; exact h
        · have hlt : pairIdx a.1 b.1 < sizeAt n := pairIdx_lt_sizeAt a.2 b.2 hab
          have hne_nw : pairIdx a.1 b.1 ≠ pairIdx n (n + 1) := by rw [hnw_idx]; have := hsz_lt; omega
          simp only [hab, ne_eq, not_false_eq_true, true_and, Nat.testBit_or, hp2_lt _ hlt,
            nw, testBit_one_shiftLeft_ne hne_nw, Bool.or_false] at h ⊢
          exact h
      have hxyQ : s(x, y) ∈ Q := by
        have h := hr1 ⟨n, by omega⟩ ⟨n + 1, by omega⟩
        rw [hφ_n, hφ_n1, hasEdge_iff_testBit] at h
        exact h.mpr ⟨by dsimp only; omega, by simp [nw]⟩
      have hax : ∀ i : Fin n, G.Adj (ψ' i) x ↔ p.1.testBit (pairIdx i.1 n) = true := fun i => by
        have h := hg1 ⟨i.1, by omega⟩ ⟨n, by omega⟩
        rw [hφ_lt i, hφ_n, hasEdge_iff_testBit] at h
        have hbd := hsz_ap (pairIdx i.1 n) (mem_attachPairs_iff.mpr (Or.inl ⟨i.1, i.2, rfl⟩))
        simp only [show i.1 ≠ n by omega, ne_eq, not_false_eq_true, true_and, Nat.testBit_or,
          hg_hi _ hbd.1, Bool.false_or, nw, testBit_one_shiftLeft_ne (by omega : pairIdx i.1 n ≠ pairIdx n (n + 1)),
          Bool.or_false] at h
        exact h
      have hay : ∀ i : Fin n, G.Adj (ψ' i) y ↔ p.1.testBit (pairIdx i.1 (n + 1)) = true := fun i => by
        have h := hg1 ⟨i.1, by omega⟩ ⟨n + 1, by omega⟩
        rw [hφ_lt i, hφ_n1, hasEdge_iff_testBit] at h
        have hbd := hsz_ap (pairIdx i.1 (n + 1)) (mem_attachPairs_iff.mpr (Or.inr ⟨i.1, i.2, rfl⟩))
        simp only [show i.1 ≠ n + 1 by omega, ne_eq, not_false_eq_true, true_and, Nat.testBit_or,
          hg_hi _ hbd.1, Bool.false_or, nw, testBit_one_shiftLeft_ne (by omega : pairIdx i.1 (n + 1) ≠ pairIdx n (n + 1)),
          Bool.or_false] at h
        exact h
      have hrx : ∀ i : Fin n, s(ψ' i, x) ∈ Q ↔ p.2.testBit (pairIdx i.1 n) = true := fun i => by
        have h := hr1 ⟨i.1, by omega⟩ ⟨n, by omega⟩
        rw [hφ_lt i, hφ_n, hasEdge_iff_testBit] at h
        have hbd := hsz_ap (pairIdx i.1 n) (mem_attachPairs_iff.mpr (Or.inl ⟨i.1, i.2, rfl⟩))
        simp only [show i.1 ≠ n by omega, ne_eq, not_false_eq_true, true_and, Nat.testBit_or,
          hr_hi _ hbd.1, Bool.false_or, nw, testBit_one_shiftLeft_ne (by omega : pairIdx i.1 n ≠ pairIdx n (n + 1)),
          Bool.or_false] at h
        exact h
      have hry : ∀ i : Fin n, s(ψ' i, y) ∈ Q ↔ p.2.testBit (pairIdx i.1 (n + 1)) = true := fun i => by
        have h := hr1 ⟨i.1, by omega⟩ ⟨n + 1, by omega⟩
        rw [hφ_lt i, hφ_n1, hasEdge_iff_testBit] at h
        have hbd := hsz_ap (pairIdx i.1 (n + 1)) (mem_attachPairs_iff.mpr (Or.inr ⟨i.1, i.2, rfl⟩))
        simp only [show i.1 ≠ n + 1 by omega, ne_eq, not_false_eq_true, true_and, Nat.testBit_or,
          hr_hi _ hbd.1, Bool.false_or, nw, testBit_one_shiftLeft_ne (by omega : pairIdx i.1 (n + 1) ≠ pairIdx n (n + 1)),
          Bool.or_false] at h
        exact h
      exact ⟨⟨hg', hr'⟩, hxyQ, hax, hay, hrx, hry⟩
    · rintro ⟨⟨hg', hr'⟩, hxyQ, hax, hay, hrx, hry⟩
      have hxyAdj : G.Adj x y := SimpleGraph.mem_edgeFinset.mp (hQ.1 hxyQ)
      refine ⟨fun a b => ?_, fun a b => ?_⟩
      · by_cases ha : a.1 < n <;> by_cases hb : b.1 < n
        · rw [hφ_lt ⟨a.1, ha⟩, hφ_lt ⟨b.1, hb⟩, hg' ⟨a.1, ha⟩ ⟨b.1, hb⟩,
            hasEdge_iff_testBit, hasEdge_iff_testBit]
          by_cases hab : a.1 = b.1
          · simp [hab]
          · have hlt : pairIdx a.1 b.1 < sizeAt n := pairIdx_lt_sizeAt ha hb hab
            simp [hab, Nat.testBit_or, hp1_lt _ hlt, nw,
              testBit_one_shiftLeft_ne (by omega : pairIdx a.1 b.1 ≠ pairIdx n (n + 1))]
        · by_cases hbn : b.1 = n
          · have hbe : b = ⟨n, by omega⟩ := Fin.ext hbn
            rw [hbe, hφ_lt ⟨a.1, ha⟩, hφ_n, hax ⟨a.1, ha⟩, hasEdge_iff_testBit]
            have hbd := hsz_ap (pairIdx a.1 n) (mem_attachPairs_iff.mpr (Or.inl ⟨a.1, ha, rfl⟩))
            simp [show a.1 ≠ n by omega, Nat.testBit_or, hg_hi _ hbd.1, nw,
              testBit_one_shiftLeft_ne (by omega : pairIdx a.1 n ≠ pairIdx n (n + 1))]
          · have hbe : b = ⟨n + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hbe, hφ_lt ⟨a.1, ha⟩, hφ_n1, hay ⟨a.1, ha⟩, hasEdge_iff_testBit]
            have hbd := hsz_ap (pairIdx a.1 (n + 1)) (mem_attachPairs_iff.mpr (Or.inr ⟨a.1, ha, rfl⟩))
            simp [show a.1 ≠ n + 1 by omega, Nat.testBit_or, hg_hi _ hbd.1, nw,
              testBit_one_shiftLeft_ne (by omega : pairIdx a.1 (n + 1) ≠ pairIdx n (n + 1))]
        · by_cases han : a.1 = n
          · have hae : a = ⟨n, by omega⟩ := Fin.ext han
            rw [hae, hφ_n, hφ_lt ⟨b.1, hb⟩, SimpleGraph.adj_comm, hax ⟨b.1, hb⟩, hasEdge_symm,
              hasEdge_iff_testBit]
            have hbd := hsz_ap (pairIdx b.1 n) (mem_attachPairs_iff.mpr (Or.inl ⟨b.1, hb, rfl⟩))
            simp [show b.1 ≠ n by omega, Nat.testBit_or, hg_hi _ hbd.1, nw,
              testBit_one_shiftLeft_ne (by omega : pairIdx b.1 n ≠ pairIdx n (n + 1))]
          · have hae : a = ⟨n + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hae, hφ_n1, hφ_lt ⟨b.1, hb⟩, SimpleGraph.adj_comm, hay ⟨b.1, hb⟩, hasEdge_symm,
              hasEdge_iff_testBit]
            have hbd := hsz_ap (pairIdx b.1 (n + 1)) (mem_attachPairs_iff.mpr (Or.inr ⟨b.1, hb, rfl⟩))
            simp [show b.1 ≠ n + 1 by omega, Nat.testBit_or, hg_hi _ hbd.1, nw,
              testBit_one_shiftLeft_ne (by omega : pairIdx b.1 (n + 1) ≠ pairIdx n (n + 1))]
        · by_cases han : a.1 = n <;> by_cases hbn : b.1 = n
          · have hae : a = ⟨n, by omega⟩ := Fin.ext han
            have hbe : b = ⟨n, by omega⟩ := Fin.ext hbn
            rw [hae, hbe]; simp [hasEdge_irrefl]
          · have hae : a = ⟨n, by omega⟩ := Fin.ext han
            have hbe : b = ⟨n + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hae, hbe, hφ_n, hφ_n1, hasEdge_iff_testBit]
            simp [hxyAdj, nw]
          · have hae : a = ⟨n + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            have hbe : b = ⟨n, by omega⟩ := Fin.ext hbn
            rw [hae, hbe, hφ_n1, hφ_n, SimpleGraph.adj_comm, hasEdge_symm, hasEdge_iff_testBit]
            simp [hxyAdj, nw]
          · have hae : a = ⟨n + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            have hbe : b = ⟨n + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hae, hbe]; simp [hasEdge_irrefl]
      · by_cases ha : a.1 < n <;> by_cases hb : b.1 < n
        · rw [hφ_lt ⟨a.1, ha⟩, hφ_lt ⟨b.1, hb⟩, hr' ⟨a.1, ha⟩ ⟨b.1, hb⟩,
            hasEdge_iff_testBit, hasEdge_iff_testBit]
          by_cases hab : a.1 = b.1
          · simp [hab]
          · have hlt : pairIdx a.1 b.1 < sizeAt n := pairIdx_lt_sizeAt ha hb hab
            simp [hab, Nat.testBit_or, hp2_lt _ hlt, nw,
              testBit_one_shiftLeft_ne (by omega : pairIdx a.1 b.1 ≠ pairIdx n (n + 1))]
        · by_cases hbn : b.1 = n
          · have hbe : b = ⟨n, by omega⟩ := Fin.ext hbn
            rw [hbe, hφ_lt ⟨a.1, ha⟩, hφ_n, hrx ⟨a.1, ha⟩, hasEdge_iff_testBit]
            have hbd := hsz_ap (pairIdx a.1 n) (mem_attachPairs_iff.mpr (Or.inl ⟨a.1, ha, rfl⟩))
            simp [show a.1 ≠ n by omega, Nat.testBit_or, hr_hi _ hbd.1, nw,
              testBit_one_shiftLeft_ne (by omega : pairIdx a.1 n ≠ pairIdx n (n + 1))]
          · have hbe : b = ⟨n + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hbe, hφ_lt ⟨a.1, ha⟩, hφ_n1, hry ⟨a.1, ha⟩, hasEdge_iff_testBit]
            have hbd := hsz_ap (pairIdx a.1 (n + 1)) (mem_attachPairs_iff.mpr (Or.inr ⟨a.1, ha, rfl⟩))
            simp [show a.1 ≠ n + 1 by omega, Nat.testBit_or, hr_hi _ hbd.1, nw,
              testBit_one_shiftLeft_ne (by omega : pairIdx a.1 (n + 1) ≠ pairIdx n (n + 1))]
        · by_cases han : a.1 = n
          · have hae : a = ⟨n, by omega⟩ := Fin.ext han
            rw [hae, hφ_n, hφ_lt ⟨b.1, hb⟩, Sym2.eq_swap, hrx ⟨b.1, hb⟩, hasEdge_symm,
              hasEdge_iff_testBit]
            have hbd := hsz_ap (pairIdx b.1 n) (mem_attachPairs_iff.mpr (Or.inl ⟨b.1, hb, rfl⟩))
            simp [show b.1 ≠ n by omega, Nat.testBit_or, hr_hi _ hbd.1, nw,
              testBit_one_shiftLeft_ne (by omega : pairIdx b.1 n ≠ pairIdx n (n + 1))]
          · have hae : a = ⟨n + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hae, hφ_n1, hφ_lt ⟨b.1, hb⟩, Sym2.eq_swap, hry ⟨b.1, hb⟩, hasEdge_symm,
              hasEdge_iff_testBit]
            have hbd := hsz_ap (pairIdx b.1 (n + 1)) (mem_attachPairs_iff.mpr (Or.inr ⟨b.1, hb, rfl⟩))
            simp [show b.1 ≠ n + 1 by omega, Nat.testBit_or, hr_hi _ hbd.1, nw,
              testBit_one_shiftLeft_ne (by omega : pairIdx b.1 (n + 1) ≠ pairIdx n (n + 1))]
        · by_cases han : a.1 = n <;> by_cases hbn : b.1 = n
          · have hae : a = ⟨n, by omega⟩ := Fin.ext han
            have hbe : b = ⟨n, by omega⟩ := Fin.ext hbn
            rw [hae, hbe, hasEdge_irrefl]
            simp only [Bool.false_eq_true, iff_false]
            intro hm; exact G.loopless.irrefl _ (SimpleGraph.mem_edgeFinset.mp (hQ.1 hm))
          · have hae : a = ⟨n, by omega⟩ := Fin.ext han
            have hbe : b = ⟨n + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hae, hbe, hφ_n, hφ_n1, hasEdge_iff_testBit]
            simp [hxyQ, nw]
          · have hae : a = ⟨n + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            have hbe : b = ⟨n, by omega⟩ := Fin.ext hbn
            rw [hae, hbe, hφ_n1, hφ_n, Sym2.eq_swap, hasEdge_symm, hasEdge_iff_testBit]
            simp [hxyQ, nw]
          · have hae : a = ⟨n + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            have hbe : b = ⟨n + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hae, hbe, hasEdge_irrefl]
            simp only [Bool.false_eq_true, iff_false]
            intro hm; exact G.loopless.irrefl _ (SimpleGraph.mem_edgeFinset.mp (hQ.1 hm))
  by_cases hcond : IsColoredMap G Q n g r ψ' ∧ s(x, y) ∈ Q
  · simp only [hcond]
    -- Build the unique `(p₁, p₂) ∈ subsetColored (attachPairs n)` matching cross adjacencies
    let P_fn : ℕ → Bool := fun b =>
      let (u, w) := pairEnd b
      if hu : u < n then
        if w = n then decide (G.Adj (ψ' ⟨u, hu⟩) x)
        else decide (G.Adj (ψ' ⟨u, hu⟩) y)
      else false
    let Q_fn : ℕ → Bool := fun b =>
      let (u, w) := pairEnd b
      if hu : u < n then
        if w = n then decide (s(ψ' ⟨u, hu⟩, x) ∈ Q)
        else decide (s(ψ' ⟨u, hu⟩, y) ∈ Q)
      else false
    have hQP : ∀ b ∈ attachPairs n, Q_fn b = true → P_fn b = true := by
      intro b _ hq
      dsimp only [P_fn, Q_fn] at hq ⊢
      split_ifs at hq ⊢ with hu hw
      · exact decide_eq_true (SimpleGraph.mem_edgeFinset.mp (hQ.1 (of_decide_eq_true hq)))
      · exact decide_eq_true (SimpleGraph.mem_edgeFinset.mp (hQ.1 (of_decide_eq_true hq)))
    obtain ⟨p₀, ⟨hp₀_mem, hp₀_tb⟩, hp₀_uniq⟩ := subsetColored_exists_unique hnd_ap P_fn Q_fn hQP
    have hpe_n : ∀ i : Fin n, pairEnd (pairIdx i.1 n) = (i.1, n) := fun i => by
      have h := pairEnd_pairIdx (by omega : i.1 < 6) (by omega : n < 6) (by omega)
      simp only [i.2, ↓reduceIte] at h; exact h
    have hpe_n1 : ∀ i : Fin n, pairEnd (pairIdx i.1 (n + 1)) = (i.1, n + 1) := fun i => by
      have h := pairEnd_pairIdx (by omega : i.1 < 6) (by omega : n + 1 < 6) (by omega)
      simp only [show i.1 < n + 1 by omega, ↓reduceIte] at h; exact h
    have hp₀_match : IsColoredMap G Q (n + 2) (g ||| p₀.1 ||| nw) (r ||| p₀.2 ||| nw) (split2.symm (ψ', x, y)) := by
      rw [hcm_iff p₀ hp₀_mem]
      refine ⟨hcond.1, hcond.2, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
      · have h := (hp₀_tb _ (mem_attachPairs_iff.mpr (Or.inl ⟨i.1, i.2, rfl⟩))).1
        rw [h]; dsimp only [P_fn]; rw [hpe_n i]; simp [i.2]
      · have h := (hp₀_tb _ (mem_attachPairs_iff.mpr (Or.inr ⟨i.1, i.2, rfl⟩))).1
        rw [h]; dsimp only [P_fn]; rw [hpe_n1 i]; simp [i.2]
      · have h := (hp₀_tb _ (mem_attachPairs_iff.mpr (Or.inl ⟨i.1, i.2, rfl⟩))).2
        rw [h]; dsimp only [Q_fn]; rw [hpe_n i]; simp [i.2]
      · have h := (hp₀_tb _ (mem_attachPairs_iff.mpr (Or.inr ⟨i.1, i.2, rfl⟩))).2
        rw [h]; dsimp only [Q_fn]; rw [hpe_n1 i]; simp [i.2]
    -- Show `p₀.1 ≠ 0` using `0 < r` and strong-clique linkage!
    have hp₀_nz : p₀.1 != 0 := by
      rw [bne_iff_ne]
      intro hz
      have hbit_r : ∃ e < sizeAt n, r.testBit e = true := by
        by_contra hnone
        push Not at hnone
        have hrzero : r = 0 := by
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.zero_testBit]
          by_cases hk : k < sizeAt n
          · exact Bool.eq_false_iff.mpr (hnone k hk)
          · exact hr_hi k (by omega)
        omega
      rcases hbit_r with ⟨e, he, hre⟩
      rcases pairEnd_lt_of_lt_sizeAt (by omega : n ≤ 6) he with ⟨he1, he2, heidx⟩
      let a : Fin n := ⟨(pairEnd e).1, by omega⟩
      let b : Fin n := ⟨(pairEnd e).2, he2⟩
      have habQ : s(ψ' a, ψ' b) ∈ Q := (hcond.1.2 a b).mpr (by
        rw [hasEdge_iff_testBit]; exact ⟨by dsimp [a, b]; omega, by rwa [heidx]⟩)
      rcases hQ.2 _ habQ _ hcond.2 with ⟨u, hu, w, hw, huw⟩
      simp only [Sym2.mem_iff] at hu hw
      have hmt := (hcm_iff p₀ hp₀_mem).mp hp₀_match
      rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
      · have := (hmt.2.2.1 a).mp huw; rw [hz] at this; simp at this
      · have := (hmt.2.2.2.1 a).mp huw; rw [hz] at this; simp at this
      · have := (hmt.2.2.1 b).mp huw; rw [hz] at this; simp at this
      · have := (hmt.2.2.2.1 b).mp huw; rw [hz] at this; simp at this
    have hp₀_in : p₀ ∈ ((subsetColored (attachPairs n)).filter (fun p => p.1 != 0)).toFinset := by
      rw [List.mem_toFinset, List.mem_filter]; exact ⟨hp₀_mem, hp₀_nz⟩
    rw [Finset.sum_eq_single p₀]
    · change (if IsColoredMap G Q (n + 2) (g ||| p₀.1 ||| nw) (r ||| p₀.2 ||| nw) (split2.symm (ψ', x, y)) then (1 : ℝ) else 0) = 1
      simp only [hp₀_match, ↓reduceIte]
    · intro p hp hne
      rw [List.mem_toFinset, List.mem_filter] at hp
      rw [ite_eq_right_iff]; intro hcm; exfalso
      apply hne
      have hmt := (hcm_iff p hp.1).mp hcm
      apply hp₀_uniq p ⟨hp.1, fun b hb => ?_⟩
      rcases mem_attachPairs_iff.mp hb with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · constructor
        · dsimp only [P_fn]; rw [hpe_n ⟨i, hi⟩]; simp only [hi, ↓reduceDIte, ↓reduceIte]
          exact Bool.eq_iff_iff.mpr (by simpa using (hmt.2.2.1 ⟨i, hi⟩).symm)
        · dsimp only [Q_fn]; rw [hpe_n ⟨i, hi⟩]; simp only [hi, ↓reduceDIte, ↓reduceIte]
          exact Bool.eq_iff_iff.mpr (by simpa using (hmt.2.2.2.2.1 ⟨i, hi⟩).symm)
      · constructor
        · dsimp only [P_fn]; rw [hpe_n1 ⟨i, hi⟩]; simp only [hi, ↓reduceDIte, show ¬ (n + 1 = n) by omega, ↓reduceIte]
          exact Bool.eq_iff_iff.mpr (by simpa using (hmt.2.2.2.1 ⟨i, hi⟩).symm)
        · dsimp only [Q_fn]; rw [hpe_n1 ⟨i, hi⟩]; simp only [hi, ↓reduceDIte, show ¬ (n + 1 = n) by omega, ↓reduceIte]
          exact Bool.eq_iff_iff.mpr (by simpa using (hmt.2.2.2.2.2 ⟨i, hi⟩).symm)
    · intro hnot; exact absurd hp₀_in hnot
  · simp only [hcond, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro p hp
    rw [List.mem_toFinset, List.mem_filter] at hp
    rw [ite_eq_right_iff]; intro hcm; exfalso
    have hmt := (hcm_iff p hp.1).mp hcm
    exact hcond ⟨hmt.1, hmt.2.1⟩

/-! ### Colored Flag-Product Gluing Identity (`eq:square`, `S` records) -/

/-- Exact colored gluing identity for two flags sharing the same colored root on `k` vertices (`eq:square`). -/
lemma Ysum_glue_eq_dot {G : SimpleGraph V} [DecidableRel G.Adj] (Q : Finset (Sym2 V))
    (hQ : Q ⊆ G.edgeFinset)
    {k m g₁ r₁ g₂ r₂ : ℕ} (hk1 : 1 ≤ k) (hkm6 : k + 2 * m ≤ 6)
    (hg₁ : g₁ < 1 <<< sizeAt (k + m)) (hrg₁ : isSubmask r₁ g₁ = true)
    (_hg₂ : g₂ < 1 <<< sizeAt (k + m)) (_hrg₂ : isSubmask r₂ g₂ = true)
    (hcoreG : (g₁ &&& ((1 <<< sizeAt k) - 1)) = (g₂ &&& ((1 <<< sizeAt k) - 1)))
    (hcoreR : (r₁ &&& ((1 <<< sizeAt k) - 1)) = (r₂ &&& ((1 <<< sizeAt k) - 1))) :
    let f : ℕ → ℕ → (Fin k → V) → ℝ := fun g r u =>
      ∑ a : Fin m → V, if IsColoredMap G Q (k + m) g r (extendRoot u a) then (1 : ℝ) else 0
    ((crossColored k m).map (fun p =>
        Ysum G Q (k + 2 * m) (g₁ ||| liftMask k m g₂ ||| p.1) (r₁ ||| liftMask k m r₂ ||| p.2))).sum =
      ∑ u : Fin k → V, f g₁ r₁ u * f g₂ r₂ u := by
  intro f
  have hnd_cp : (crossPairs k m).Nodup := crossPairs_nodup hkm6
  have hnd_cc : (crossColored k m).Nodup := (subsetColored_nodup hnd_cp).1
  have hsupp_cc := (subsetColored_nodup hnd_cp).2
  rw [← List.sum_toFinset _ hnd_cc]
  have hcoreG_tb : ∀ b < sizeAt k, g₁.testBit b = g₂.testBit b := fun b hb => by
    have h := congrArg (fun x => x.testBit b) hcoreG
    simp only [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
      decide_eq_true hb, Bool.and_true] at h
    exact h
  have hcoreR_tb : ∀ b < sizeAt k, r₁.testBit b = r₂.testBit b := fun b hb => by
    have h := congrArg (fun x => x.testBit b) hcoreR
    simp only [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
      decide_eq_true hb, Bool.and_true] at h
    exact h
  have hg₁_hi : ∀ b ≥ sizeAt (k + m), g₁.testBit b = false := fun b hb => by
    apply testBit_false_of_lt_pow
    rw [Nat.shiftLeft_eq, one_mul] at hg₁
    exact lt_of_lt_of_le hg₁ (Nat.pow_le_pow_right (by omega) hb)
  have hr₁_lt : r₁ < 1 <<< sizeAt (k + m) := isSubmask_lt hrg₁ hg₁
  have hr₁_hi : ∀ b ≥ sizeAt (k + m), r₁.testBit b = false := fun b hb => by
    apply testBit_false_of_lt_pow
    rw [Nat.shiftLeft_eq, one_mul] at hr₁_lt
    exact lt_of_lt_of_le hr₁_lt (Nat.pow_le_pow_right (by omega) hb)
  have hcp_not_left : ∀ p ∈ crossPairs k m, ∀ a b, a < k + m → b < k + m → a ≠ b → pairIdx a b ≠ p := by
    intro p hp a b ha hb hne heq
    rcases mem_crossPairs_iff.mp hp with ⟨di, hdi, dj, hdj, rfl⟩
    rcases pairIdx_injective_unordered (by omega) (by omega) (by omega) (by omega)
      hne (by omega) heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hcp_not_right : ∀ p ∈ crossPairs k m, ∀ a b, a < k + m → b < k + m → a ≠ b →
      pairIdx (liftVert k m a) (liftVert k m b) ≠ p := by
    intro p hp a b ha hb hne heq
    rcases mem_crossPairs_iff.mp hp with ⟨di, hdi, dj, hdj, rfl⟩
    have hla : liftVert k m a < 6 := by unfold liftVert; split_ifs <;> omega
    have hlb : liftVert k m b < 6 := by unfold liftVert; split_ifs <;> omega
    have hlne : liftVert k m a ≠ liftVert k m b := fun h => hne (liftVert_inj ha hb h)
    rcases pairIdx_injective_unordered hla hlb (by omega) (by omega) hlne (by omega) heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      (unfold liftVert at h1 h2; split_ifs at h1 h2 <;> omega)
  let decomp : (Fin (k + 2 * m) → V) ≃ (Fin k → V) × (Fin m → V) × (Fin m → V) :=
    { toFun := fun ψ =>
        (fun t => ψ ⟨t.1, by omega⟩,
         fun i => ψ ⟨k + i.1, by omega⟩,
         fun i => ψ ⟨k + m + i.1, by omega⟩)
      invFun := fun ⟨u, a, b⟩ => glueRoot u a b
      left_inv := fun ψ => by
        ext x; dsimp only; unfold glueRoot
        split_ifs with h1 h2
        · rfl
        · dsimp only; congr 1; apply Fin.ext; dsimp only; omega
        · dsimp only; congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun ⟨u, a, b⟩ => by
        apply Prod.ext
        · ext i; dsimp only; unfold glueRoot; simp only [i.2, ↓reduceDIte]
        · apply Prod.ext
          · ext i; dsimp only; unfold glueRoot
            simp only [show ¬ (k + i.1 < k) by omega, show k + i.1 < k + m by omega, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only; omega
          · ext i; dsimp only; unfold glueRoot
            simp only [show ¬ (k + m + i.1 < k) by omega, show ¬ (k + m + i.1 < k + m) by omega, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only; omega }
  simp_rw [Ysum_eq_sum]
  rw [Finset.sum_comm]
  have hreidx : (∑ ψ : Fin (k + 2 * m) → V,
        ∑ p ∈ (crossColored k m).toFinset,
          if IsColoredMap G Q (k + 2 * m) (g₁ ||| liftMask k m g₂ ||| p.1) (r₁ ||| liftMask k m r₂ ||| p.2) ψ
          then (1 : ℝ) else 0) =
      ∑ u : Fin k → V, ∑ a : Fin m → V, ∑ b : Fin m → V,
        ∑ p ∈ (crossColored k m).toFinset,
          if IsColoredMap G Q (k + 2 * m) (g₁ ||| liftMask k m g₂ ||| p.1) (r₁ ||| liftMask k m r₂ ||| p.2) (glueRoot u a b)
          then (1 : ℝ) else 0 := by
    simp_rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv decomp _ _ ?_
    intro ψ
    have hψ : glueRoot (decomp ψ).1 (decomp ψ).2.1 (decomp ψ).2.2 = ψ := decomp.left_inv ψ
    simp only [hψ]
  rw [hreidx]
  have hrhs : (∑ u : Fin k → V, f g₁ r₁ u * f g₂ r₂ u) =
      ∑ u : Fin k → V, ∑ a : Fin m → V, ∑ b : Fin m → V,
        if IsColoredMap G Q (k + m) g₁ r₁ (extendRoot u a) ∧ IsColoredMap G Q (k + m) g₂ r₂ (extendRoot u b)
        then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl; intro u _
    dsimp only [f]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    split_ifs <;> simp_all
  rw [hrhs]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  -- Helper: testBit of `(m₁ ||| liftMask k m m₂ ||| e)` on left, right, and cross pairs
  have hmask_tb : ∀ (m₁ m₂ e : ℕ),
      (∀ x < sizeAt k, m₁.testBit x = m₂.testBit x) →
      (∀ x ≥ sizeAt (k + m), m₁.testBit x = false) →
      (∀ x, e.testBit x = true → x ∈ crossPairs k m) →
      (∀ x y : Fin (k + m), hasEdge (m₁ ||| liftMask k m m₂ ||| e) x.1 y.1 = hasEdge m₁ x.1 y.1) ∧
      (∀ x y : Fin (k + m), hasEdge (m₁ ||| liftMask k m m₂ ||| e) (liftVert k m x.1) (liftVert k m y.1) = hasEdge m₂ x.1 y.1) ∧
      (∀ (di dj : Fin m), hasEdge (m₁ ||| liftMask k m m₂ ||| e) (k + di.1) (k + m + dj.1) = e.testBit (pairIdx (k + di.1) (k + m + dj.1))) := by
    intro m₁ m₂ e hc hhi hse
    refine ⟨fun x y => ?_, fun x y => ?_, fun di dj => ?_⟩
    · by_cases hxy : x.1 = y.1
      · simp [hxy, hasEdge_irrefl]
      · apply Bool.eq_iff_iff.mpr
        rw [hasEdge_iff_testBit, hasEdge_iff_testBit]
        have he_f : e.testBit (pairIdx x.1 y.1) = false := by
          by_contra h; simp only [Bool.not_eq_false] at h
          exact hcp_not_left _ (hse _ h) x.1 y.1 x.2 y.2 hxy rfl
        simp only [hxy, ne_eq, not_false_eq_true, true_and, Nat.testBit_or, he_f, Bool.or_false]
        by_cases hbig : k ≤ x.1 ∨ k ≤ y.1
        · rw [liftMask_testBit_false_left hkm6 x.2 y.2 hxy hbig, Bool.or_false]
        · have hx : x.1 < k := by omega
          have hy : y.1 < k := by omega
          have hl : liftVert k m x.1 = x.1 ∧ liftVert k m y.1 = y.1 := by unfold liftVert; simp [hx, hy]
          have := liftMask_testBit_eq (g := m₂) hkm6 x.2 y.2 hxy
          rw [hl.1, hl.2] at this
          rw [this, ← hc _ (pairIdx_lt_sizeAt hx hy hxy), Bool.or_self]
    · by_cases hxy : x.1 = y.1
      · simp [hxy, hasEdge_irrefl]
      · apply Bool.eq_iff_iff.mpr
        rw [hasEdge_iff_testBit, hasEdge_iff_testBit]
        have hlne : liftVert k m x.1 ≠ liftVert k m y.1 := fun h => hxy (liftVert_inj x.2 y.2 h)
        have he_f : e.testBit (pairIdx (liftVert k m x.1) (liftVert k m y.1)) = false := by
          by_contra h; simp only [Bool.not_eq_false] at h
          exact hcp_not_right _ (hse _ h) x.1 y.1 x.2 y.2 hxy rfl
        simp only [hlne, hxy, ne_eq, not_false_eq_true, true_and, Nat.testBit_or, he_f, Bool.or_false,
          liftMask_testBit_eq hkm6 x.2 y.2 hxy]
        by_cases hbig : k ≤ x.1 ∨ k ≤ y.1
        · have hge : sizeAt (k + m) ≤ pairIdx (liftVert k m x.1) (liftVert k m y.1) := by
            have h1 : k + m ≤ liftVert k m x.1 ∨ k + m ≤ liftVert k m y.1 := by
              unfold liftVert; rcases hbig with hx | hy <;> [left; right] <;> split_ifs <;> omega
            unfold pairIdx sizeAt
            rcases h1 with hx | hy
            · split_ifs with hlt
              · have : (k + m) * (k + m - 1) ≤ liftVert k m y.1 * (liftVert k m y.1 - 1) :=
                  Nat.mul_le_mul (by omega) (by omega)
                exact le_trans (Nat.div_le_div_right this) (Nat.le_add_right _ _)
              · have : (k + m) * (k + m - 1) ≤ liftVert k m x.1 * (liftVert k m x.1 - 1) :=
                  Nat.mul_le_mul (by omega) (by omega)
                exact le_trans (Nat.div_le_div_right this) (Nat.le_add_right _ _)
            · split_ifs with hlt
              · have : (k + m) * (k + m - 1) ≤ liftVert k m y.1 * (liftVert k m y.1 - 1) :=
                  Nat.mul_le_mul (by omega) (by omega)
                exact le_trans (Nat.div_le_div_right this) (Nat.le_add_right _ _)
              · have : (k + m) * (k + m - 1) ≤ liftVert k m x.1 * (liftVert k m x.1 - 1) :=
                  Nat.mul_le_mul (by omega) (by omega)
                exact le_trans (Nat.div_le_div_right this) (Nat.le_add_right _ _)
          rw [hhi _ hge, Bool.false_or]
        · have hx : x.1 < k := by omega
          have hy : y.1 < k := by omega
          have hl : liftVert k m x.1 = x.1 ∧ liftVert k m y.1 = y.1 := by unfold liftVert; simp [hx, hy]
          rw [hl.1, hl.2, hc _ (pairIdx_lt_sizeAt hx hy hxy), Bool.or_self]
    · apply Bool.eq_iff_iff.mpr
      rw [hasEdge_iff_testBit]
      have hge : sizeAt (k + m) ≤ pairIdx (k + di.1) (k + m + dj.1) := by
        unfold pairIdx sizeAt
        have hlt : k + di.1 < k + m + dj.1 := by omega
        simp only [hlt, ↓reduceIte]
        have : (k + m) * (k + m - 1) ≤ (k + m + dj.1) * (k + m + dj.1 - 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        exact le_trans (Nat.div_le_div_right this) (Nat.le_add_right _ _)
      have hdi := di.2
      have hdj := dj.2
      simp [show k + di.1 ≠ k + m + dj.1 by omega, Nat.testBit_or, hhi _ hge,
        liftMask_testBit_false_cross (a := k + di.1) (b := k + m + dj.1) hkm6 (by omega) (by omega) (by omega) (by omega)]
  have hglue_left : ∀ x : Fin (k + m), glueRoot u a b ⟨x.1, by omega⟩ = extendRoot u a x := fun x => by
    unfold glueRoot extendRoot; dsimp only; by_cases hx : x.1 < k <;> simp [hx, x.2]
  have hglue_right : ∀ x : Fin (k + m),
      glueRoot u a b ⟨liftVert k m x.1, by unfold liftVert; split_ifs <;> omega⟩ = extendRoot u b x := fun x => by
    unfold glueRoot extendRoot liftVert; dsimp only
    split_ifs <;> (try omega) <;> first | rfl | (congr 1; apply Fin.ext; dsimp only; omega)
  have hglue_iff : ∀ p ∈ crossColored k m,
      (IsColoredMap G Q (k + 2 * m) (g₁ ||| liftMask k m g₂ ||| p.1) (r₁ ||| liftMask k m r₂ ||| p.2) (glueRoot u a b) ↔
       IsColoredMap G Q (k + m) g₁ r₁ (extendRoot u a) ∧
       IsColoredMap G Q (k + m) g₂ r₂ (extendRoot u b) ∧
       (∀ di dj : Fin m, G.Adj (a di) (b dj) ↔ p.1.testBit (pairIdx (k + di.1) (k + m + dj.1)) = true) ∧
       (∀ di dj : Fin m, s(a di, b dj) ∈ Q ↔ p.2.testBit (pairIdx (k + di.1) (k + m + dj.1)) = true)) := by
    intro p hp
    have hs := hsupp_cc p hp
    obtain ⟨hGL, hGR, hGC⟩ := hmask_tb g₁ g₂ p.1 hcoreG_tb hg₁_hi hs.2.1
    obtain ⟨hRL, hRR, hRC⟩ := hmask_tb r₁ r₂ p.2 hcoreR_tb hr₁_hi hs.2.2
    have hga : ∀ di : Fin m, glueRoot u a b ⟨k + di.1, by omega⟩ = a di := fun di => by
      unfold glueRoot; simp [show ¬ (k + di.1 < k) by omega, show k + di.1 < k + m by omega]
    have hgb : ∀ dj : Fin m, glueRoot u a b ⟨k + m + dj.1, by omega⟩ = b dj := fun dj => by
      unfold glueRoot; simp [show ¬ (k + m + dj.1 < k) by omega, show ¬ (k + m + dj.1 < k + m) by omega]
    constructor
    · rintro ⟨hg, hr⟩
      refine ⟨⟨fun x y => ?_, fun x y => ?_⟩, ⟨fun x y => ?_, fun x y => ?_⟩, fun di dj => ?_, fun di dj => ?_⟩
      · have h := hg ⟨x.1, by omega⟩ ⟨y.1, by omega⟩; rw [hglue_left x, hglue_left y, hGL x y] at h; exact h
      · have h := hr ⟨x.1, by omega⟩ ⟨y.1, by omega⟩; rw [hglue_left x, hglue_left y, hRL x y] at h; exact h
      · have h := hg ⟨liftVert k m x.1, by unfold liftVert; split_ifs <;> omega⟩
                     ⟨liftVert k m y.1, by unfold liftVert; split_ifs <;> omega⟩
        rw [hglue_right x, hglue_right y, hGR x y] at h; exact h
      · have h := hr ⟨liftVert k m x.1, by unfold liftVert; split_ifs <;> omega⟩
                     ⟨liftVert k m y.1, by unfold liftVert; split_ifs <;> omega⟩
        rw [hglue_right x, hglue_right y, hRR x y] at h; exact h
      · have h := hg ⟨k + di.1, by omega⟩ ⟨k + m + dj.1, by omega⟩
        rw [hga di, hgb dj, hGC di dj] at h; exact h
      · have h := hr ⟨k + di.1, by omega⟩ ⟨k + m + dj.1, by omega⟩
        rw [hga di, hgb dj, hRC di dj] at h; exact h
    · rintro ⟨⟨hg1, hr1⟩, ⟨hg2, hr2⟩, hca, hcr⟩
      refine ⟨fun x y => ?_, fun x y => ?_⟩
      · by_cases hx : x.1 < k + m <;> by_cases hy : y.1 < k + m
        · have h := hg1 ⟨x.1, hx⟩ ⟨y.1, hy⟩
          rw [← hglue_left ⟨x.1, hx⟩, ← hglue_left ⟨y.1, hy⟩, ← hGL ⟨x.1, hx⟩ ⟨y.1, hy⟩] at h; exact h
        · by_cases hxk : x.1 < k
          · have h := hg2 ⟨x.1, by omega⟩ ⟨y.1 - m, by omega⟩
            have hlx : liftVert k m x.1 = x.1 := by unfold liftVert; simp [hxk]
            have hly : liftVert k m (y.1 - m) = y.1 := by unfold liftVert; simp [show ¬ (y.1 - m < k) by omega]; omega
            rw [← hglue_right ⟨x.1, by omega⟩, ← hglue_right ⟨y.1 - m, by omega⟩, ← hGR ⟨x.1, by omega⟩ ⟨y.1 - m, by omega⟩] at h
            simpa only [hlx, hly] using h
          · let di : Fin m := ⟨x.1 - k, by omega⟩
            let dj : Fin m := ⟨y.1 - (k + m), by omega⟩
            have hx_eq : x = ⟨k + di.1, by omega⟩ := Fin.ext (by dsimp [di]; omega)
            have hy_eq : y = ⟨k + m + dj.1, by omega⟩ := Fin.ext (by dsimp [dj]; omega)
            rw [hx_eq, hy_eq, hga di, hgb dj, hca di dj, hGC di dj]
        · by_cases hyk : y.1 < k
          · have h := hg2 ⟨x.1 - m, by omega⟩ ⟨y.1, by omega⟩
            have hlx : liftVert k m (x.1 - m) = x.1 := by unfold liftVert; simp [show ¬ (x.1 - m < k) by omega]; omega
            have hly : liftVert k m y.1 = y.1 := by unfold liftVert; simp [hyk]
            rw [← hglue_right ⟨x.1 - m, by omega⟩, ← hglue_right ⟨y.1, by omega⟩, ← hGR ⟨x.1 - m, by omega⟩ ⟨y.1, by omega⟩] at h
            simpa only [hlx, hly] using h
          · let di : Fin m := ⟨y.1 - k, by omega⟩
            let dj : Fin m := ⟨x.1 - (k + m), by omega⟩
            have hgx : glueRoot u a b x = b dj := by
              have hx_eq : x = ⟨k + m + dj.1, by omega⟩ := Fin.ext (by dsimp [dj]; omega)
              rw [hx_eq, hgb dj]
            have hgy : glueRoot u a b y = a di := by
              have hy_eq : y = ⟨k + di.1, by omega⟩ := Fin.ext (by dsimp [di]; omega)
              rw [hy_eq, hga di]
            have hx1 : x.1 = k + m + dj.1 := by dsimp [dj]; omega
            have hy1 : y.1 = k + di.1 := by dsimp [di]; omega
            rw [hgx, hgy, hx1, hy1, SimpleGraph.adj_comm, hca di dj, hasEdge_symm, hGC di dj]
        · have h := hg2 ⟨x.1 - m, by omega⟩ ⟨y.1 - m, by omega⟩
          have hlx : liftVert k m (x.1 - m) = x.1 := by unfold liftVert; simp [show ¬ (x.1 - m < k) by omega]; omega
          have hly : liftVert k m (y.1 - m) = y.1 := by unfold liftVert; simp [show ¬ (y.1 - m < k) by omega]; omega
          rw [← hglue_right ⟨x.1 - m, by omega⟩, ← hglue_right ⟨y.1 - m, by omega⟩, ← hGR ⟨x.1 - m, by omega⟩ ⟨y.1 - m, by omega⟩] at h
          simpa only [hlx, hly] using h
      · by_cases hx : x.1 < k + m <;> by_cases hy : y.1 < k + m
        · have h := hr1 ⟨x.1, hx⟩ ⟨y.1, hy⟩
          rw [← hglue_left ⟨x.1, hx⟩, ← hglue_left ⟨y.1, hy⟩, ← hRL ⟨x.1, hx⟩ ⟨y.1, hy⟩] at h; exact h
        · by_cases hxk : x.1 < k
          · have h := hr2 ⟨x.1, by omega⟩ ⟨y.1 - m, by omega⟩
            have hlx : liftVert k m x.1 = x.1 := by unfold liftVert; simp [hxk]
            have hly : liftVert k m (y.1 - m) = y.1 := by unfold liftVert; simp [show ¬ (y.1 - m < k) by omega]; omega
            rw [← hglue_right ⟨x.1, by omega⟩, ← hglue_right ⟨y.1 - m, by omega⟩, ← hRR ⟨x.1, by omega⟩ ⟨y.1 - m, by omega⟩] at h
            simpa only [hlx, hly] using h
          · let di : Fin m := ⟨x.1 - k, by omega⟩
            let dj : Fin m := ⟨y.1 - (k + m), by omega⟩
            have hx_eq : x = ⟨k + di.1, by omega⟩ := Fin.ext (by dsimp [di]; omega)
            have hy_eq : y = ⟨k + m + dj.1, by omega⟩ := Fin.ext (by dsimp [dj]; omega)
            rw [hx_eq, hy_eq, hga di, hgb dj, hcr di dj, hRC di dj]
        · by_cases hyk : y.1 < k
          · have h := hr2 ⟨x.1 - m, by omega⟩ ⟨y.1, by omega⟩
            have hlx : liftVert k m (x.1 - m) = x.1 := by unfold liftVert; simp [show ¬ (x.1 - m < k) by omega]; omega
            have hly : liftVert k m y.1 = y.1 := by unfold liftVert; simp [hyk]
            rw [← hglue_right ⟨x.1 - m, by omega⟩, ← hglue_right ⟨y.1, by omega⟩, ← hRR ⟨x.1 - m, by omega⟩ ⟨y.1, by omega⟩] at h
            simpa only [hlx, hly] using h
          · let di : Fin m := ⟨y.1 - k, by omega⟩
            let dj : Fin m := ⟨x.1 - (k + m), by omega⟩
            have hgx : glueRoot u a b x = b dj := by
              have hx_eq : x = ⟨k + m + dj.1, by omega⟩ := Fin.ext (by dsimp [dj]; omega)
              rw [hx_eq, hgb dj]
            have hgy : glueRoot u a b y = a di := by
              have hy_eq : y = ⟨k + di.1, by omega⟩ := Fin.ext (by dsimp [di]; omega)
              rw [hy_eq, hga di]
            have hx1 : x.1 = k + m + dj.1 := by dsimp [dj]; omega
            have hy1 : y.1 = k + di.1 := by dsimp [di]; omega
            rw [hgx, hgy, hx1, hy1, Sym2.eq_swap, hcr di dj, hasEdge_symm, hRC di dj]
        · have h := hr2 ⟨x.1 - m, by omega⟩ ⟨y.1 - m, by omega⟩
          have hlx : liftVert k m (x.1 - m) = x.1 := by unfold liftVert; simp [show ¬ (x.1 - m < k) by omega]; omega
          have hly : liftVert k m (y.1 - m) = y.1 := by unfold liftVert; simp [show ¬ (y.1 - m < k) by omega]; omega
          rw [← hglue_right ⟨x.1 - m, by omega⟩, ← hglue_right ⟨y.1 - m, by omega⟩, ← hRR ⟨x.1 - m, by omega⟩ ⟨y.1 - m, by omega⟩] at h
          simpa only [hlx, hly] using h
  by_cases hboth : IsColoredMap G Q (k + m) g₁ r₁ (extendRoot u a) ∧ IsColoredMap G Q (k + m) g₂ r₂ (extendRoot u b)
  · simp only [hboth]
    let P_fn : ℕ → Bool := fun p =>
      let (x, y) := pairEnd p
      if hx : k ≤ x ∧ x < k + m then
        if hy : k + m ≤ y ∧ y < k + 2 * m then
          decide (G.Adj (a ⟨x - k, by omega⟩) (b ⟨y - (k + m), by omega⟩))
        else false
      else false
    let Q_fn : ℕ → Bool := fun p =>
      let (x, y) := pairEnd p
      if hx : k ≤ x ∧ x < k + m then
        if hy : k + m ≤ y ∧ y < k + 2 * m then
          decide (s(a ⟨x - k, by omega⟩, b ⟨y - (k + m), by omega⟩) ∈ Q)
        else false
      else false
    have hQP : ∀ p ∈ crossPairs k m, Q_fn p = true → P_fn p = true := by
      intro p _ hq
      dsimp only [P_fn, Q_fn] at hq ⊢
      split_ifs at hq ⊢ with hx hy
      exact decide_eq_true (SimpleGraph.mem_edgeFinset.mp (hQ (of_decide_eq_true hq)))
    obtain ⟨p₀, ⟨hp₀_mem, hp₀_tb⟩, hp₀_uniq⟩ := subsetColored_exists_unique hnd_cp P_fn Q_fn hQP
    have hpe_cp : ∀ di dj : Fin m, pairEnd (pairIdx (k + di.1) (k + m + dj.1)) = (k + di.1, k + m + dj.1) := by
      intro di dj
      have h := pairEnd_pairIdx (by omega : k + di.1 < 6) (by omega : k + m + dj.1 < 6) (by omega)
      simp only [show k + di.1 < k + m + dj.1 by omega, ↓reduceIte] at h; exact h
    have hp₀_match : IsColoredMap G Q (k + 2 * m) (g₁ ||| liftMask k m g₂ ||| p₀.1)
        (r₁ ||| liftMask k m r₂ ||| p₀.2) (glueRoot u a b) := by
      rw [hglue_iff p₀ hp₀_mem]
      refine ⟨hboth.1, hboth.2, fun di dj => ?_, fun di dj => ?_⟩
      · have h := (hp₀_tb _ (mem_crossPairs_iff.mpr ⟨di.1, di.2, dj.1, dj.2, rfl⟩)).1
        rw [h]; dsimp only [P_fn]; rw [hpe_cp di dj]
        simp [show k ≤ k + di.1 ∧ k + di.1 < k + m by omega,
              show k + m ≤ k + m + dj.1 ∧ k + m + dj.1 < k + 2 * m by omega]
      · have h := (hp₀_tb _ (mem_crossPairs_iff.mpr ⟨di.1, di.2, dj.1, dj.2, rfl⟩)).2
        rw [h]; dsimp only [Q_fn]; rw [hpe_cp di dj]
        simp [show k ≤ k + di.1 ∧ k + di.1 < k + m by omega,
              show k + m ≤ k + m + dj.1 ∧ k + m + dj.1 < k + 2 * m by omega]
    rw [Finset.sum_eq_single p₀]
    · simp [hp₀_match]
    · intro p hp hne
      rw [List.mem_toFinset] at hp
      rw [ite_eq_right_iff]; intro hcm; exfalso
      apply hne
      have hmt := (hglue_iff p hp).mp hcm
      apply hp₀_uniq p ⟨hp, fun q hq => ?_⟩
      rcases mem_crossPairs_iff.mp hq with ⟨di, hdi, dj, hdj, rfl⟩
      constructor
      · dsimp only [P_fn]; rw [hpe_cp ⟨di, hdi⟩ ⟨dj, hdj⟩]
        simp only [show k ≤ k + di ∧ k + di < k + m by omega,
              show k + m ≤ k + m + dj ∧ k + m + dj < k + 2 * m by omega]
        apply Bool.eq_iff_iff.mpr
        simpa [Nat.add_sub_cancel_left] using (hmt.2.2.1 ⟨di, hdi⟩ ⟨dj, hdj⟩).symm
      · dsimp only [Q_fn]; rw [hpe_cp ⟨di, hdi⟩ ⟨dj, hdj⟩]
        simp only [show k ≤ k + di ∧ k + di < k + m by omega,
              show k + m ≤ k + m + dj ∧ k + m + dj < k + 2 * m by omega]
        apply Bool.eq_iff_iff.mpr
        simpa [Nat.add_sub_cancel_left] using (hmt.2.2.2 ⟨di, hdi⟩ ⟨dj, hdj⟩).symm
    · intro hnot; exact absurd (List.mem_toFinset.mpr hp₀_mem) hnot
  · simp only [hboth, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro p hp
    rw [List.mem_toFinset] at hp
    rw [ite_eq_right_iff]; intro hcm; exfalso
    have hmt := (hglue_iff p hp).mp hcm
    exact hboth ⟨hmt.1, hmt.2.1⟩

/-! ### Defect Identity (`eq:defect`) -/

/-- Exact defect identity (`eq:defect`): `δ_Q = Y(3, 3, 1) + Y(3, 7, 1) + Y(3, 7, 3) + Y(3, 7, 7)`. -/
lemma Y_defect {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hreg : ∀ z : V, G.degree z = Δ) {Q : Finset (Sym2 V)} (hQ : Q ⊆ G.edgeFinset) :
    deltaQ Δ Q = Y G Δ Q 3 3 1 + Y G Δ Q 3 7 1 + Y G Δ Q 3 7 3 + Y G Δ Q 3 7 7 := by
  unfold deltaQ Y
  have hpow1 : (Δ : ℝ) ^ (3 - 2) = (Δ : ℝ) := by norm_num
  simp_rw [hpow1]
  have hcomb : Ysum G Q 3 3 1 / (2 * (Q.card : ℝ) * (Δ : ℝ)) +
      Ysum G Q 3 7 1 / (2 * (Q.card : ℝ) * (Δ : ℝ)) +
      Ysum G Q 3 7 3 / (2 * (Q.card : ℝ) * (Δ : ℝ)) +
      Ysum G Q 3 7 7 / (2 * (Q.card : ℝ) * (Δ : ℝ)) =
      (Ysum G Q 3 3 1 + Ysum G Q 3 7 1 + Ysum G Q 3 7 3 + Ysum G Q 3 7 7) /
        (2 * (Q.card : ℝ) * (Δ : ℝ)) := by ring
  rw [hcomb]
  congr 1
  -- Swap `0` and `1` (perm = 1 + 0*8 + 2*64 = 129) to turn `(3, 7, 3)` into `(3, 7, 5)`
  have h35 : Ysum G Q 3 7 3 = Ysum G Q 3 7 5 := by
    have h := Ysum_perm (G := G) (Q := Q) (n := 3) (perm := 129) (g := 7) (r := 5)
      (by decide) (by decide)
    have hg7 : relabelMask 3 129 7 = 7 := by decide
    have hr5 : relabelMask 3 129 5 = 3 := by decide
    rw [hg7, hr5] at h; exact h
  rw [h35]
  -- Equivalence `Fin 3 → V ≃ V × V × V`
  let e3 : (Fin 3 → V) ≃ V × V × V :=
    { toFun := fun ψ => (ψ 0, ψ 1, ψ 2)
      invFun := fun ⟨x, y, z⟩ i => match i with | ⟨0, _⟩ => x | ⟨1, _⟩ => y | ⟨2, _⟩ => z
      left_inv := fun ψ => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  -- Helper characterizing `IsColoredMap` on `Fin 3` in terms of `(x, y, z)`
  have hcm3 : ∀ (g r : ℕ) (x y z : V),
      IsColoredMap G Q 3 g r (e3.symm (x, y, z)) ↔
      (G.Adj x y ↔ g.testBit 0 = true) ∧
      (G.Adj x z ↔ g.testBit 1 = true) ∧
      (G.Adj y z ↔ g.testBit 2 = true) ∧
      (s(x, y) ∈ Q ↔ r.testBit 0 = true) ∧
      (s(x, z) ∈ Q ↔ r.testBit 1 = true) ∧
      (s(y, z) ∈ Q ↔ r.testBit 2 = true) := by
    intro g r x y z
    constructor
    · rintro ⟨hg, hr⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [e3, hasEdge_iff_testBit, pairIdx] using hg 0 1
      · simpa [e3, hasEdge_iff_testBit, pairIdx] using hg 0 2
      · simpa [e3, hasEdge_iff_testBit, pairIdx] using hg 1 2
      · simpa [e3, hasEdge_iff_testBit, pairIdx] using hr 0 1
      · simpa [e3, hasEdge_iff_testBit, pairIdx] using hr 0 2
      · simpa [e3, hasEdge_iff_testBit, pairIdx] using hr 1 2
    · rintro ⟨h0, h1, h2, r0, r1, r2⟩
      refine ⟨fun a b => ?_, fun a b => ?_⟩
      · fin_cases a <;> fin_cases b <;>
          simp only [e3, Equiv.coe_fn_symm_mk, hasEdge_iff_testBit, pairIdx, ne_eq,
            SimpleGraph.irrefl, not_true_eq_false, false_and]
        · simpa using h0
        · simpa using h1
        · rw [SimpleGraph.adj_comm]; simpa using h0
        · simpa using h2
        · rw [SimpleGraph.adj_comm]; simpa using h1
        · rw [SimpleGraph.adj_comm]; simpa using h2
      · fin_cases a <;> fin_cases b <;>
          simp only [e3, Equiv.coe_fn_symm_mk, hasEdge_iff_testBit, pairIdx, ne_eq]
        · simp only [not_true_eq_false, false_and, iff_false]
          intro hm; exact G.loopless.irrefl _ (SimpleGraph.mem_edgeFinset.mp (hQ hm))
        · simpa using r0
        · simpa using r1
        · rw [Sym2.eq_swap]; simpa using r0
        · simp only [not_true_eq_false, false_and, iff_false]
          intro hm; exact G.loopless.irrefl _ (SimpleGraph.mem_edgeFinset.mp (hQ hm))
        · simpa using r2
        · rw [Sym2.eq_swap]; simpa using r1
        · rw [Sym2.eq_swap]; simpa using r2
        · simp only [not_true_eq_false, false_and, iff_false]
          intro hm; exact G.loopless.irrefl _ (SimpleGraph.mem_edgeFinset.mp (hQ hm))
  -- First prove `Ysum G Q 3 7 7 = 6 * T_3 Q`
  have hT3 : Ysum G Q 3 7 7 = 6 * (T_3 Q : ℝ) := by
    have h6 := six_mul_T3_eq_ordered hQ
    rw [show (6 * (T_3 Q : ℝ)) = ((6 * T_3 Q : ℕ) : ℝ) by push_cast; rfl, h6]
    rw [Ysum_eq_sum, Finset.card_filter, Nat.cast_sum]
    refine Fintype.sum_equiv e3 _ _ fun ψ => ?_
    have hψ : e3.symm (e3 ψ) = ψ := e3.symm_apply_apply ψ
    have hcm := hcm3 7 7 (e3 ψ).1 (e3 ψ).2.1 (e3 ψ).2.2
    rw [hψ] at hcm
    simp only [hcm]
    have h7 : (7 : ℕ).testBit 0 = true ∧ (7 : ℕ).testBit 1 = true ∧ (7 : ℕ).testBit 2 = true := by decide
    simp only [h7, iff_true]
    by_cases h : s((e3 ψ).1, (e3 ψ).2.1) ∈ Q ∧ s((e3 ψ).1, (e3 ψ).2.2) ∈ Q ∧ s((e3 ψ).2.1, (e3 ψ).2.2) ∈ Q
    · have ha1 : G.Adj (e3 ψ).1 (e3 ψ).2.1 := SimpleGraph.mem_edgeFinset.mp (hQ h.1)
      have ha2 : G.Adj (e3 ψ).1 (e3 ψ).2.2 := SimpleGraph.mem_edgeFinset.mp (hQ h.2.1)
      have ha3 : G.Adj (e3 ψ).2.1 (e3 ψ).2.2 := SimpleGraph.mem_edgeFinset.mp (hQ h.2.2)
      simp [h, ha1, ha2, ha3]
    · have hnot : ¬ (G.Adj (e3 ψ).1 (e3 ψ).2.1 ∧ G.Adj (e3 ψ).1 (e3 ψ).2.2 ∧
          G.Adj (e3 ψ).2.1 (e3 ψ).2.2 ∧ s((e3 ψ).1, (e3 ψ).2.1) ∈ Q ∧
          s((e3 ψ).1, (e3 ψ).2.2) ∈ Q ∧ s((e3 ψ).2.1, (e3 ψ).2.2) ∈ Q) :=
        fun hh => h ⟨hh.2.2.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2⟩
      simp only [hnot, ↓reduceIte]
      simp only [h, ↓reduceIte, Nat.cast_zero]
  -- Next prove `Ysum 3 3 1 + Ysum 3 7 1 + Ysum 3 7 5 = B_Q Δ Q`
  have hBQ : Ysum G Q 3 3 1 + Ysum G Q 3 7 1 + Ysum G Q 3 7 5 = (B_Q Δ Q : ℝ) := by
    simp_rw [Ysum_eq_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hsum_tri : (∑ ψ : Fin 3 → V,
          ((if IsColoredMap G Q 3 3 1 ψ then (1 : ℝ) else 0) +
           (if IsColoredMap G Q 3 7 1 ψ then (1 : ℝ) else 0) +
           (if IsColoredMap G Q 3 7 5 ψ then (1 : ℝ) else 0))) =
        ∑ p : V × V × V, if s(p.1, p.2.1) ∈ Q ∧ G.Adj p.1 p.2.2 ∧ s(p.1, p.2.2) ∉ Q then (1 : ℝ) else 0 := by
      refine Fintype.sum_equiv e3 _ _ fun ψ => ?_
      have hψ : e3.symm (e3 ψ) = ψ := e3.symm_apply_apply ψ
      have hc1 := hcm3 3 1 (e3 ψ).1 (e3 ψ).2.1 (e3 ψ).2.2
      have hc2 := hcm3 7 1 (e3 ψ).1 (e3 ψ).2.1 (e3 ψ).2.2
      have hc3 := hcm3 7 5 (e3 ψ).1 (e3 ψ).2.1 (e3 ψ).2.2
      rw [hψ] at hc1 hc2 hc3
      simp only [hc1, hc2, hc3]
      have hb3 : (3 : ℕ).testBit 0 = true ∧ (3 : ℕ).testBit 1 = true ∧ (3 : ℕ).testBit 2 = false := by decide
      have hb7 : (7 : ℕ).testBit 0 = true ∧ (7 : ℕ).testBit 1 = true ∧ (7 : ℕ).testBit 2 = true := by decide
      have hb1 : (1 : ℕ).testBit 0 = true ∧ (1 : ℕ).testBit 1 = false ∧ (1 : ℕ).testBit 2 = false := by decide
      have hb5 : (5 : ℕ).testBit 0 = true ∧ (5 : ℕ).testBit 1 = false ∧ (5 : ℕ).testBit 2 = true := by decide
      simp only [hb3, hb7, hb1, hb5, iff_true, Bool.false_eq_true, iff_false]
      by_cases hbase : s((e3 ψ).1, (e3 ψ).2.1) ∈ Q ∧ G.Adj (e3 ψ).1 (e3 ψ).2.2 ∧ s((e3 ψ).1, (e3 ψ).2.2) ∉ Q
      · have hxyA : G.Adj (e3 ψ).1 (e3 ψ).2.1 := SimpleGraph.mem_edgeFinset.mp (hQ hbase.1)
        by_cases hyzA : G.Adj (e3 ψ).2.1 (e3 ψ).2.2
        · by_cases hyzQ : s((e3 ψ).2.1, (e3 ψ).2.2) ∈ Q
          · simp [hbase, hxyA, hyzA, hyzQ]
          · simp [hbase, hxyA, hyzA, hyzQ]
        · have hyzQ : s((e3 ψ).2.1, (e3 ψ).2.2) ∉ Q :=
            fun hm => hyzA (SimpleGraph.mem_edgeFinset.mp (hQ hm))
          simp [hbase, hxyA, hyzA, hyzQ]
      · have hn1 : ¬ (G.Adj (e3 ψ).1 (e3 ψ).2.1 ∧ G.Adj (e3 ψ).1 (e3 ψ).2.2 ∧ ¬ G.Adj (e3 ψ).2.1 (e3 ψ).2.2 ∧
            s((e3 ψ).1, (e3 ψ).2.1) ∈ Q ∧ s((e3 ψ).1, (e3 ψ).2.2) ∉ Q ∧ s((e3 ψ).2.1, (e3 ψ).2.2) ∉ Q) :=
          fun hh => hbase ⟨hh.2.2.2.1, hh.2.1, hh.2.2.2.2.1⟩
        have hn2 : ¬ (G.Adj (e3 ψ).1 (e3 ψ).2.1 ∧ G.Adj (e3 ψ).1 (e3 ψ).2.2 ∧ G.Adj (e3 ψ).2.1 (e3 ψ).2.2 ∧
            s((e3 ψ).1, (e3 ψ).2.1) ∈ Q ∧ s((e3 ψ).1, (e3 ψ).2.2) ∉ Q ∧ s((e3 ψ).2.1, (e3 ψ).2.2) ∉ Q) :=
          fun hh => hbase ⟨hh.2.2.2.1, hh.2.1, hh.2.2.2.2.1⟩
        have hn3 : ¬ (G.Adj (e3 ψ).1 (e3 ψ).2.1 ∧ G.Adj (e3 ψ).1 (e3 ψ).2.2 ∧ G.Adj (e3 ψ).2.1 (e3 ψ).2.2 ∧
            s((e3 ψ).1, (e3 ψ).2.1) ∈ Q ∧ s((e3 ψ).1, (e3 ψ).2.2) ∉ Q ∧ s((e3 ψ).2.1, (e3 ψ).2.2) ∈ Q) :=
          fun hh => hbase ⟨hh.2.2.2.1, hh.2.1, hh.2.2.2.2.1⟩
        simp [hbase, hn1, hn2, hn3]
    rw [hsum_tri]
    unfold B_Q
    rw [Nat.cast_sum]
    simp_rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro x _
    have hsplit : (∑ y : V, ∑ z : V, if s(x, y) ∈ Q ∧ G.Adj x z ∧ s(x, z) ∉ Q then (1 : ℝ) else 0) =
        (∑ y : V, if s(x, y) ∈ Q then (1 : ℝ) else 0) *
        (∑ z : V, if G.Adj x z ∧ s(x, z) ∉ Q then (1 : ℝ) else 0) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro y _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro z _
      split_ifs <;> simp_all
    rw [hsplit]
    have hred : (∑ y : V, if s(x, y) ∈ Q then (1 : ℝ) else 0) = (redDeg Q x : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, redDeg_eq_card_neighbors hQ x]
    have hblue : (∑ z : V, if G.Adj x z ∧ s(x, z) ∉ Q then (1 : ℝ) else 0) = ((Δ - redDeg Q x : ℕ) : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      have hsub : Finset.univ.filter (fun z : V => s(x, z) ∈ Q) ⊆ G.neighborFinset x := by
        intro z hz
        rw [Finset.mem_filter] at hz
        rw [SimpleGraph.mem_neighborFinset]
        exact SimpleGraph.mem_edgeFinset.mp (hQ hz.2)
      have hsdiff : Finset.univ.filter (fun z : V => G.Adj x z ∧ s(x, z) ∉ Q) =
          G.neighborFinset x \ Finset.univ.filter (fun z : V => s(x, z) ∈ Q) := by
        ext z; simp [SimpleGraph.mem_neighborFinset]
      rw [hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
        SimpleGraph.card_neighborFinset_eq_degree, hreg x, redDeg_eq_card_neighbors hQ x]
    rw [hred, hblue, Nat.cast_mul]
  linarith

/-! ### The Ten Moment Identities (Section 3.3) -/

/-- The ten monomials `1, t, m, s, t², mt, st, m², ms, s²`. -/
inductive MomentWord where
  | w1 | wt | wm | ws | wtt | wmt | wst | wmm | wms | wss
  deriving DecidableEq, Repr

/-- Number of positions `n ∈ {2..6}` for each moment word. -/
def MomentWord.order : MomentWord → ℕ
  | .w1  => 2
  | .wt  => 3
  | .wm  => 4
  | .ws  => 4
  | .wtt => 4
  | .wmt => 5
  | .wst => 5
  | .wmm => 6
  | .wms => 6
  | .wss => 6

/-- Symmetry denominator `2^(#m + #s)` for each moment word. -/
def MomentWord.denom : MomentWord → ℕ
  | .w1  => 1
  | .wt  => 1
  | .wm  => 2
  | .ws  => 2
  | .wtt => 1
  | .wmt => 2
  | .wst => 2
  | .wmm => 4
  | .wms => 4
  | .wss => 4

/-- Required labeled-pattern predicate matching `scripts/exact_5over4/verify.py` `moments()`. -/
def MomentWord.matchPat (w : MomentWord) (g r : ℕ) : Bool :=
  match w with
  | .w1  => hasEdge r 0 1
  | .wt  => hasEdge r 0 1 && hasEdge g 0 2 && hasEdge g 1 2
  | .wm  => hasEdge r 0 1 && hasEdge g 2 3 &&
              (hasEdge g 0 2 || hasEdge g 1 2) && (hasEdge g 0 3 || hasEdge g 1 3)
  | .ws  => hasEdge r 0 1 && hasEdge r 2 3
  | .wtt => hasEdge r 0 1 && hasEdge g 0 2 && hasEdge g 1 2 && hasEdge g 0 3 && hasEdge g 1 3
  | .wmt => hasEdge r 0 1 && hasEdge g 2 3 &&
              (hasEdge g 0 2 || hasEdge g 1 2) && (hasEdge g 0 3 || hasEdge g 1 3) &&
              hasEdge g 0 4 && hasEdge g 1 4
  | .wst => hasEdge r 0 1 && hasEdge r 2 3 && hasEdge g 0 4 && hasEdge g 1 4
  | .wmm => hasEdge r 0 1 && hasEdge g 2 3 &&
              (hasEdge g 0 2 || hasEdge g 1 2) && (hasEdge g 0 3 || hasEdge g 1 3) &&
              hasEdge g 4 5 &&
              (hasEdge g 0 4 || hasEdge g 1 4) && (hasEdge g 0 5 || hasEdge g 1 5)
  | .wms => hasEdge r 0 1 && hasEdge g 2 3 &&
              (hasEdge g 0 2 || hasEdge g 1 2) && (hasEdge g 0 3 || hasEdge g 1 3) &&
              hasEdge r 4 5
  | .wss => hasEdge r 0 1 && hasEdge r 2 3 && hasEdge r 4 5

/-- Pointwise evaluation of a moment monomial at an edge `e ∈ Q`. -/
noncomputable def MomentWord.evalEdge (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ : ℕ) (Q : Finset (Sym2 V)) (w : MomentWord) (e : Sym2 V) : ℝ :=
  let t := t_edge G Δ e
  let m := m_edge G Δ e
  let s := (Q.card : ℝ) / (Δ : ℝ) ^ 2
  match w with
  | .w1  => 1
  | .wt  => t
  | .wm  => m
  | .ws  => s
  | .wtt => t * t
  | .wmt => m * t
  | .wst => s * t
  | .wmm => m * m
  | .wms => m * s
  | .wss => s * s

/-- Number of ordered internal edges `(x, y)` in `S_uv G u v` equals `2 * Δ² * m_uv G Δ u v`. -/
lemma card_ordered_internal {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (u v : V) :
    (((Finset.univ : Finset (V × V)).filter (fun p =>
      G.Adj p.1 p.2 ∧ (G.Adj u p.1 ∨ G.Adj v p.1) ∧ (G.Adj u p.2 ∨ G.Adj v p.2))).card : ℝ) =
    2 * (Δ : ℝ) ^ 2 * m_uv G Δ u v := by
  unfold m_uv
  have hΔ2 : (Δ : ℝ) ^ 2 ≠ 0 := by positivity
  rw [mul_assoc, mul_div_cancel₀ _ hΔ2]
  norm_cast
  let E := G.edgeFinset.filter (fun f => ∀ x ∈ f, x ∈ S_uv G u v)
  let O := (Finset.univ : Finset (V × V)).filter (fun p =>
    G.Adj p.1 p.2 ∧ (G.Adj u p.1 ∨ G.Adj v p.1) ∧ (G.Adj u p.2 ∨ G.Adj v p.2))
  change O.card = 2 * E.card
  have hfiber : ∀ f ∈ E, (O.filter (fun p => s(p.1, p.2) = f)).card = 2 := by
    intro f hf
    rw [Finset.mem_filter] at hf
    rcases hf with ⟨hfG, hfS⟩
    induction f using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp hfG
      have hne : a ≠ b := G.ne_of_adj hab
      have haS : a ∈ S_uv G u v := hfS a (by simp)
      have hbS : b ∈ S_uv G u v := hfS b (by simp)
      simp only [S_uv, Finset.mem_union, SimpleGraph.mem_neighborFinset] at haS hbS
      have hset : O.filter (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, O, Sym2.eq_iff,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨hab, haS, hbS⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨hab.symm, hbS, haS⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.card_pair (by intro h; simp only [Prod.mk.injEq] at h; exact hne h.1)]
  have hmaps : ∀ p ∈ O, s(p.1, p.2) ∈ E := by
    intro ⟨x, y⟩ hp
    rw [Finset.mem_filter] at hp
    rcases hp.2 with ⟨hxy, hx, hy⟩
    rw [Finset.mem_filter]
    refine ⟨SimpleGraph.mem_edgeFinset.mpr hxy, fun z hz => ?_⟩
    simp only [Sym2.mem_iff] at hz
    simp only [S_uv, Finset.mem_union, SimpleGraph.mem_neighborFinset]
    rcases hz with rfl | rfl <;> assumption
  have hunion : E.biUnion (fun f => O.filter (fun p => s(p.1, p.2) = f)) = O := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hp, _⟩ => hp, fun hp => ⟨s(p.1, p.2), hmaps p hp, hp, rfl⟩⟩
  rw [← hunion, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro f1 _ f2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)

/-- Helper: every map `ψ : Fin n → V` induces a unique pair `(g, r)` with `IsColoredMap G Q n g r ψ`. -/
lemma sum_all_colored_eq_card {G : SimpleGraph V} [DecidableRel G.Adj]
    {Q : Finset (Sym2 V)} (hQ : Q ⊆ G.edgeFinset)
    {n : ℕ} (hn : n ≤ 6) (P : ℕ → ℕ → Bool)
    (Pred : (Fin n → V) → Prop) [DecidablePred Pred]
    (hcompat : ∀ (ψ : Fin n → V) (g r : ℕ),
      g < 1 <<< sizeAt n → isSubmask r g = true →
      IsColoredMap G Q n g r ψ → (P g r = true ↔ Pred ψ)) :
    (∑ g ∈ Finset.range (1 <<< sizeAt n),
      ∑ r ∈ (Finset.range (1 <<< sizeAt n)).filter (fun r => isSubmask r g),
        if P g r = true then Ysum G Q n g r else 0) =
    ∑ ψ : Fin n → V, if Pred ψ then (1 : ℝ) else 0 := by
  -- Swap sums on LHS
  trans ∑ ψ : Fin n → V,
      ∑ g ∈ Finset.range (1 <<< sizeAt n),
        ∑ r ∈ (Finset.range (1 <<< sizeAt n)).filter (fun r => isSubmask r g),
          if P g r = true ∧ IsColoredMap G Q n g r ψ then (1 : ℝ) else 0
  · symm
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro g _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    rw [Ysum_eq_sum]
    by_cases hp : P g r = true
    · simp only [hp, true_and, ↓reduceIte]
    · simp [hp]
  apply Finset.sum_congr rfl; intro ψ _
  -- Build the unique `(g₀, r₀)` realizing `ψ`
  let m := sizeAt n
  let G_fn : Fin m → Bool := fun e =>
    if h : (pairEnd e.1).1 < n ∧ (pairEnd e.1).2 < n then
      decide (G.Adj (ψ ⟨(pairEnd e.1).1, h.1⟩) (ψ ⟨(pairEnd e.1).2, h.2⟩))
    else false
  let R_fn : Fin m → Bool := fun e =>
    if h : (pairEnd e.1).1 < n ∧ (pairEnd e.1).2 < n then
      decide (s(ψ ⟨(pairEnd e.1).1, h.1⟩, ψ ⟨(pairEnd e.1).2, h.2⟩) ∈ Q)
    else false
  let g₀ := (List.finRange m).foldl (fun acc e => if G_fn e = true then acc ||| (1 <<< e.1) else acc) 0
  let r₀ := (List.finRange m).foldl (fun acc e => if R_fn e = true then acc ||| (1 <<< e.1) else acc) 0
  have hg₀_lt : g₀ < 1 <<< m := foldl_bitmask_lt m G_fn
  have hr₀_lt : r₀ < 1 <<< m := foldl_bitmask_lt m R_fn
  have hg₀_tb : ∀ k, g₀.testBit k = decide (∃ hk : k < m, G_fn ⟨k, hk⟩ = true) :=
    fun k => foldl_bitmask_testBit m G_fn k
  have hr₀_tb : ∀ k, r₀.testBit k = decide (∃ hk : k < m, R_fn ⟨k, hk⟩ = true) :=
    fun k => foldl_bitmask_testBit m R_fn k
  have hr₀g₀ : isSubmask r₀ g₀ = true := by
    rw [isSubmask_iff_testBit]; intro k hk
    rw [hr₀_tb, decide_eq_true_eq] at hk
    rcases hk with ⟨hk, hrf⟩
    rw [hg₀_tb, decide_eq_true_eq]
    refine ⟨hk, ?_⟩
    dsimp only [G_fn, R_fn] at hrf ⊢
    split_ifs at hrf ⊢ with h
    exact decide_eq_true (SimpleGraph.mem_edgeFinset.mp (hQ (of_decide_eq_true hrf)))
  have hcm₀ : IsColoredMap G Q n g₀ r₀ ψ := by
    refine ⟨fun a b => ?_, fun a b => ?_⟩
    · by_cases hab : a.1 = b.1
      · have : a = b := Fin.ext hab
        subst this; simp [hasEdge_irrefl]
      · rw [hasEdge_iff_testBit, hg₀_tb]
        have hlt : pairIdx a.1 b.1 < m := pairIdx_lt_sizeAt a.2 b.2 hab
        have hpe := pairEnd_pairIdx (lt_of_lt_of_le a.2 hn) (lt_of_lt_of_le b.2 hn) hab
        simp only [hab, ne_eq, not_false_eq_true, true_and, decide_eq_true_eq]
        by_cases hltab : a.1 < b.1
        · simp only [hltab, ↓reduceIte] at hpe
          have hgf : G_fn ⟨pairIdx a.1 b.1, hlt⟩ = decide (G.Adj (ψ a) (ψ b)) := by
            dsimp only [G_fn]; rw [hpe]; simp [a.2, b.2]
          constructor
          · intro hadj; exact ⟨hlt, by rw [hgf]; exact decide_eq_true hadj⟩
          · rintro ⟨_, h⟩; rw [hgf, decide_eq_true_eq] at h; exact h
        · simp only [hltab, ↓reduceIte] at hpe
          have hgf : G_fn ⟨pairIdx a.1 b.1, hlt⟩ = decide (G.Adj (ψ b) (ψ a)) := by
            dsimp only [G_fn]; rw [hpe]; simp [a.2, b.2]
          constructor
          · intro hadj; exact ⟨hlt, by rw [hgf]; exact decide_eq_true hadj.symm⟩
          · rintro ⟨_, h⟩; rw [hgf, decide_eq_true_eq] at h; exact h.symm
    · by_cases hab : a.1 = b.1
      · have : a = b := Fin.ext hab
        subst this; simp only [hasEdge_irrefl, Bool.false_eq_true, iff_false]
        intro hm; exact G.loopless.irrefl _ (SimpleGraph.mem_edgeFinset.mp (hQ hm))
      · rw [hasEdge_iff_testBit, hr₀_tb]
        have hlt : pairIdx a.1 b.1 < m := pairIdx_lt_sizeAt a.2 b.2 hab
        have hpe := pairEnd_pairIdx (lt_of_lt_of_le a.2 hn) (lt_of_lt_of_le b.2 hn) hab
        simp only [hab, ne_eq, not_false_eq_true, true_and, decide_eq_true_eq]
        by_cases hltab : a.1 < b.1
        · simp only [hltab, ↓reduceIte] at hpe
          have hrf : R_fn ⟨pairIdx a.1 b.1, hlt⟩ = decide (s(ψ a, ψ b) ∈ Q) := by
            dsimp only [R_fn]; rw [hpe]; simp [a.2, b.2]
          constructor
          · intro hm; exact ⟨hlt, by rw [hrf]; exact decide_eq_true hm⟩
          · rintro ⟨_, h⟩; rw [hrf, decide_eq_true_eq] at h; exact h
        · simp only [hltab, ↓reduceIte] at hpe
          have hrf : R_fn ⟨pairIdx a.1 b.1, hlt⟩ = decide (s(ψ b, ψ a) ∈ Q) := by
            dsimp only [R_fn]; rw [hpe]; simp [a.2, b.2]
          constructor
          · intro hm; exact ⟨hlt, by rw [hrf, Sym2.eq_swap]; exact decide_eq_true hm⟩
          · rintro ⟨_, h⟩; rw [hrf, decide_eq_true_eq, Sym2.eq_swap] at h; exact h
  have huniq : ∀ g < 1 <<< m, ∀ r < 1 <<< m, IsColoredMap G Q n g r ψ → g = g₀ ∧ r = r₀ := by
    intro g hg r hr hcm
    constructor <;> (apply Nat.eq_of_testBit_eq; intro k)
    · by_cases hk : k < m
      · rcases pairEnd_lt_of_lt_sizeAt hn hk with ⟨h1, h2, hidx⟩
        have h := (hcm.1 ⟨(pairEnd k).1, by omega⟩ ⟨(pairEnd k).2, h2⟩).symm.trans
          (hcm₀.1 ⟨(pairEnd k).1, by omega⟩ ⟨(pairEnd k).2, h2⟩)
        rw [hasEdge_iff_testBit, hasEdge_iff_testBit] at h
        simp only [show (pairEnd k).1 ≠ (pairEnd k).2 by omega, ne_eq, not_false_eq_true, true_and, hidx] at h
        exact Bool.eq_iff_iff.mpr h
      · have h1 : g.testBit k = false := by
          apply testBit_false_of_lt_pow
          rw [Nat.shiftLeft_eq, one_mul] at hg
          exact lt_of_lt_of_le hg (Nat.pow_le_pow_right (by omega) (by omega))
        have h2 : g₀.testBit k = false := by
          apply testBit_false_of_lt_pow
          rw [Nat.shiftLeft_eq, one_mul] at hg₀_lt
          exact lt_of_lt_of_le hg₀_lt (Nat.pow_le_pow_right (by omega) (by omega))
        rw [h1, h2]
    · by_cases hk : k < m
      · rcases pairEnd_lt_of_lt_sizeAt hn hk with ⟨h1, h2, hidx⟩
        have h := (hcm.2 ⟨(pairEnd k).1, by omega⟩ ⟨(pairEnd k).2, h2⟩).symm.trans
          (hcm₀.2 ⟨(pairEnd k).1, by omega⟩ ⟨(pairEnd k).2, h2⟩)
        rw [hasEdge_iff_testBit, hasEdge_iff_testBit] at h
        simp only [show (pairEnd k).1 ≠ (pairEnd k).2 by omega, ne_eq, not_false_eq_true, true_and, hidx] at h
        exact Bool.eq_iff_iff.mpr h
      · have h1 : r.testBit k = false := by
          apply testBit_false_of_lt_pow
          rw [Nat.shiftLeft_eq, one_mul] at hr
          exact lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) (by omega))
        have h2 : r₀.testBit k = false := by
          apply testBit_false_of_lt_pow
          rw [Nat.shiftLeft_eq, one_mul] at hr₀_lt
          exact lt_of_lt_of_le hr₀_lt (Nat.pow_le_pow_right (by omega) (by omega))
        rw [h1, h2]
  rw [Finset.sum_eq_single g₀]
  · rw [Finset.sum_eq_single r₀]
    · have hc := hcompat ψ g₀ r₀ hg₀_lt hr₀g₀ hcm₀
      by_cases hp : Pred ψ
      · simp [hp, hc.mpr hp, hcm₀]
      · simp [hp, mt hc.mp hp]
    · intro r hr hne
      rw [Finset.mem_filter, Finset.mem_range] at hr
      rw [ite_eq_right_iff]; intro ⟨_, hcm⟩; exfalso
      exact hne (huniq g₀ hg₀_lt r hr.1 hcm).2
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr₀_lt, hr₀g₀⟩) hnot
  · intro g hg hne
    apply Finset.sum_eq_zero; intro r hr
    rw [Finset.mem_range] at hg
    rw [Finset.mem_filter, Finset.mem_range] at hr
    rw [ite_eq_right_iff]; intro ⟨_, hcm⟩; exfalso
    exact hne (huniq g hg r hr.1 hcm).1
  · intro hnot; exact absurd (Finset.mem_range.mpr hg₀_lt) hnot

/-- Helper: sum over oriented red edges `(u, v)` of a symmetric function `F s(u, v)` equals `2 ∑_{e ∈ Q} F e`. -/
lemma sum_oriented_red_eq_two_mul {G : SimpleGraph V} [DecidableRel G.Adj]
    {Q : Finset (Sym2 V)} (hQ : Q ⊆ G.edgeFinset) (F : Sym2 V → ℝ) :
    (∑ u : V, ∑ v : V, if s(u, v) ∈ Q then F s(u, v) else 0) =
    2 * ∑ e ∈ Q, F e := by
  have h1 : (∑ u : V, ∑ v : V, if s(u, v) ∈ Q then F s(u, v) else 0) =
      ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p => s(p.1, p.2) ∈ Q), F s(p.1, p.2) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
  rw [h1]
  let O := (Finset.univ : Finset (V × V)).filter (fun p => s(p.1, p.2) ∈ Q)
  have hunion : Q.biUnion (fun e => O.filter (fun p => s(p.1, p.2) = e)) = O := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, O]
    exact ⟨fun ⟨_, _, hp, _⟩ => hp, fun hp => ⟨s(p.1, p.2), hp, hp, rfl⟩⟩
  change ∑ p ∈ O, F s(p.1, p.2) = 2 * ∑ e ∈ Q, F e
  rw [← hunion, Finset.sum_biUnion]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hne : a ≠ b := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (hQ he))
      have hset : O.filter (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, O, Sym2.eq_iff,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨he, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨by rwa [Sym2.eq_swap], Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.sum_pair (by intro h; simp only [Prod.mk.injEq] at h; exact hne h.1), Sym2.eq_swap]
      ring
  · intro e1 _ e2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro p h1 h2
    rw [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)

/-- **Section 3.3**: All 10 exact moment identities relating `E_{e ∈ Q}[monomial(e)]` to `Y(n, g, r)`. -/
theorem Y_moment {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    {Q : Finset (Sym2 V)} (hQ : Q ⊆ G.edgeFinset) (hpos : 0 < Q.card)
    (w : MomentWord) :
    (∑ e ∈ Q, w.evalEdge G Δ Q e) / (Q.card : ℝ) =
      (1 / (w.denom : ℝ)) *
        ∑ g ∈ Finset.range (1 <<< sizeAt w.order),
          ∑ r ∈ (Finset.range (1 <<< sizeAt w.order)).filter (fun r => isSubmask r g),
            if w.matchPat g r = true then Y G Δ Q w.order g r else 0 := by
  -- Reduce to unnormalized sum equality:
  -- `2 * Q.card * Δ^(w.order - 2) * w.denom * ((∑ e ∈ Q, evalEdge e) / Q.card) = ∑ g, ∑ r, [matchPat] Ysum`
  have hqpos : (0 : ℝ) < (Q.card : ℝ) := by positivity
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by positivity
  have hden_pos : (0 : ℝ) < (w.denom : ℝ) := by cases w <;> norm_num [MomentWord.denom]
  have hnorm_pos : (0 : ℝ) < 2 * (Q.card : ℝ) * (Δ : ℝ) ^ (w.order - 2) := by positivity
  unfold Y
  have hpull : (∑ g ∈ Finset.range (1 <<< sizeAt w.order),
        ∑ r ∈ (Finset.range (1 <<< sizeAt w.order)).filter (fun r => isSubmask r g),
          if w.matchPat g r = true then Ysum G Q w.order g r / (2 * (Q.card : ℝ) * (Δ : ℝ) ^ (w.order - 2)) else 0) =
      (∑ g ∈ Finset.range (1 <<< sizeAt w.order),
        ∑ r ∈ (Finset.range (1 <<< sizeAt w.order)).filter (fun r => isSubmask r g),
          if w.matchPat g r = true then Ysum G Q w.order g r else 0) /
      (2 * (Q.card : ℝ) * (Δ : ℝ) ^ (w.order - 2)) := by
    have hite : ∀ (b : Bool) (x d : ℝ), (if b = true then x / d else 0) = (if b = true then x else 0) / d :=
      fun b x d => by cases b <;> simp
    simp_rw [hite, ← Finset.sum_div]
  rw [hpull]
  suffices hraw : (2 : ℝ) * (w.denom : ℝ) * (Δ : ℝ) ^ (w.order - 2) * (∑ e ∈ Q, w.evalEdge G Δ Q e) =
      ∑ g ∈ Finset.range (1 <<< sizeAt w.order),
        ∑ r ∈ (Finset.range (1 <<< sizeAt w.order)).filter (fun r => isSubmask r g),
          if w.matchPat g r = true then Ysum G Q w.order g r else 0 by
    rw [← hraw]; field_simp; ring
  -- Factor count helpers for `t`, `m`, `s` given an oriented edge `(u, v)`
  have hcnt_t : ∀ u v : V,
      (∑ x : V, if G.Adj u x ∧ G.Adj v x then (1 : ℝ) else 0) = (Δ : ℝ) * t_uv G Δ u v := by
    intro u v
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    unfold t_uv
    have hΔne : (Δ : ℝ) ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ hΔne]
    norm_cast; congr 1; ext x; simp [SimpleGraph.mem_neighborFinset]
  have hcnt_m : ∀ u v : V,
      (∑ p : V × V, if G.Adj p.1 p.2 ∧ (G.Adj u p.1 ∨ G.Adj v p.1) ∧ (G.Adj u p.2 ∨ G.Adj v p.2) then (1 : ℝ) else 0) =
      2 * (Δ : ℝ) ^ 2 * m_uv G Δ u v := by
    intro u v
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact card_ordered_internal hΔ u v
  have hcnt_s : (∑ p : V × V, if s(p.1, p.2) ∈ Q then (1 : ℝ) else 0) = 2 * (Q.card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, card_ordered_red hQ]
    push_cast; rfl
  -- Dispatch each of the 10 words cleanly using `sum_all_colored_eq_card` + `sum_oriented_red_eq_two_mul`
  cases w <;> dsimp only [MomentWord.order]
  · -- w1 (order 2, denom 1)
    rw [sum_all_colored_eq_card hQ (n := 2) (by decide) MomentWord.w1.matchPat
      (fun ψ => s(ψ 0, ψ 1) ∈ Q)]
    · let eqv : (Fin 2 → V) ≃ V × V :=
        { toFun := fun ψ => (ψ 0, ψ 1)
          invFun := fun ⟨a, b⟩ i => match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b
          left_inv := fun ψ => by ext i; fin_cases i <;> rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      trans ∑ p : V × V, if s(p.1, p.2) ∈ Q then (1 : ℝ) else 0
      · rw [Fintype.sum_prod_type, sum_oriented_red_eq_two_mul hQ (fun _ => (1 : ℝ))]
        simp [MomentWord.denom, MomentWord.evalEdge]
      · exact (Fintype.sum_equiv eqv _ _ fun _ => rfl).symm
    · intro ψ g r _ _ hcm
      exact (hcm.2 0 1).symm
  · -- wt (order 3, denom 1)
    rw [sum_all_colored_eq_card hQ (n := 3) (by decide) MomentWord.wt.matchPat
      (fun ψ => s(ψ 0, ψ 1) ∈ Q ∧ G.Adj (ψ 0) (ψ 2) ∧ G.Adj (ψ 1) (ψ 2))]
    · let eqv : (Fin 3 → V) ≃ (V × V) × V :=
        { toFun := fun ψ => ((ψ 0, ψ 1), ψ 2)
          invFun := fun ⟨⟨a, b⟩, c⟩ i => match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c
          left_inv := fun ψ => by ext i; fin_cases i <;> rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      trans ∑ p : (V × V) × V, if s(p.1.1, p.1.2) ∈ Q ∧ G.Adj p.1.1 p.2 ∧ G.Adj p.1.2 p.2 then (1 : ℝ) else 0
      · simp_rw [Fintype.sum_prod_type]
        have hfactor : ∀ u v : V,
            (∑ c : V, if s(u, v) ∈ Q ∧ G.Adj u c ∧ G.Adj v c then (1 : ℝ) else 0) =
            if s(u, v) ∈ Q then (Δ : ℝ) * t_edge G Δ s(u, v) else 0 := by
          intro u v; by_cases h : s(u, v) ∈ Q
          · simp only [h, true_and, ↓reduceIte, t_edge_mk]; exact hcnt_t u v
          · simp [h]
        simp_rw [hfactor]
        rw [sum_oriented_red_eq_two_mul hQ (fun e => (Δ : ℝ) * t_edge G Δ e), ← Finset.mul_sum]
        simp only [MomentWord.denom, MomentWord.evalEdge]; ring
      · exact (Fintype.sum_equiv eqv _ _ fun _ => rfl).symm
    · intro ψ g r _ _ hcm
      have h01 := hcm.2 0 1; have h02 := hcm.1 0 2; have h12 := hcm.1 1 2
      dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h01 h02 h12
      simp only [MomentWord.matchPat, Bool.and_eq_true, ← h01, ← h02, ← h12, and_assoc]
  · -- wm (order 4, denom 2)
    rw [sum_all_colored_eq_card hQ (n := 4) (by decide) MomentWord.wm.matchPat
      (fun ψ => s(ψ 0, ψ 1) ∈ Q ∧ G.Adj (ψ 2) (ψ 3) ∧
        (G.Adj (ψ 0) (ψ 2) ∨ G.Adj (ψ 1) (ψ 2)) ∧ (G.Adj (ψ 0) (ψ 3) ∨ G.Adj (ψ 1) (ψ 3)))]
    · let eqv : (Fin 4 → V) ≃ (V × V) × (V × V) :=
        { toFun := fun ψ => ((ψ 0, ψ 1), (ψ 2, ψ 3))
          invFun := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ i => match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d
          left_inv := fun ψ => by ext i; fin_cases i <;> rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
      trans ∑ t : (V × V) × (V × V),
            if s(t.1.1, t.1.2) ∈ Q ∧ G.Adj t.2.1 t.2.2 ∧
              (G.Adj t.1.1 t.2.1 ∨ G.Adj t.1.2 t.2.1) ∧ (G.Adj t.1.1 t.2.2 ∨ G.Adj t.1.2 t.2.2)
            then (1 : ℝ) else 0
      · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        have hfactor : ∀ u v : V,
            (∑ p : V × V, if s(u, v) ∈ Q ∧ G.Adj p.1 p.2 ∧ (G.Adj u p.1 ∨ G.Adj v p.1) ∧ (G.Adj u p.2 ∨ G.Adj v p.2) then (1 : ℝ) else 0) =
            if s(u, v) ∈ Q then 2 * (Δ : ℝ) ^ 2 * m_edge G Δ s(u, v) else 0 := by
          intro u v; by_cases h : s(u, v) ∈ Q
          · simp only [h, true_and, ↓reduceIte, m_edge_mk]; exact hcnt_m u v
          · simp [h]
        simp_rw [hfactor]
        rw [sum_oriented_red_eq_two_mul hQ (fun e => 2 * (Δ : ℝ) ^ 2 * m_edge G Δ e), ← Finset.mul_sum]
        simp only [MomentWord.denom, MomentWord.evalEdge]; push_cast; ring
      · exact (Fintype.sum_equiv eqv _ _ fun _ => rfl).symm
    · intro ψ g r _ _ hcm
      have h01 := hcm.2 0 1; have h23 := hcm.1 2 3
      have h02 := hcm.1 0 2; have h12 := hcm.1 1 2; have h03 := hcm.1 0 3; have h13 := hcm.1 1 3
      change s(ψ 0, ψ 1) ∈ Q ↔ hasEdge r 0 1 = true at h01
      change G.Adj (ψ 2) (ψ 3) ↔ hasEdge g 2 3 = true at h23
      change G.Adj (ψ 0) (ψ 2) ↔ hasEdge g 0 2 = true at h02
      change G.Adj (ψ 1) (ψ 2) ↔ hasEdge g 1 2 = true at h12
      change G.Adj (ψ 0) (ψ 3) ↔ hasEdge g 0 3 = true at h03
      change G.Adj (ψ 1) (ψ 3) ↔ hasEdge g 1 3 = true at h13
      simp only [MomentWord.matchPat, Bool.and_eq_true, Bool.or_eq_true,
        ← h01, ← h23, ← h02, ← h12, ← h03, ← h13, and_assoc]
  · -- ws (order 4, denom 2)
    rw [sum_all_colored_eq_card hQ (n := 4) (by decide) MomentWord.ws.matchPat
      (fun ψ => s(ψ 0, ψ 1) ∈ Q ∧ s(ψ 2, ψ 3) ∈ Q)]
    · let eqv : (Fin 4 → V) ≃ (V × V) × (V × V) :=
        { toFun := fun ψ => ((ψ 0, ψ 1), (ψ 2, ψ 3))
          invFun := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ i => match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d
          left_inv := fun ψ => by ext i; fin_cases i <;> rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
      trans ∑ t : (V × V) × (V × V), if s(t.1.1, t.1.2) ∈ Q ∧ s(t.2.1, t.2.2) ∈ Q then (1 : ℝ) else 0
      · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        have hfactor : ∀ u v : V,
            (∑ p : V × V, if s(u, v) ∈ Q ∧ s(p.1, p.2) ∈ Q then (1 : ℝ) else 0) =
            if s(u, v) ∈ Q then 2 * (Q.card : ℝ) else 0 := by
          intro u v; by_cases h : s(u, v) ∈ Q
          · simp only [h, true_and, ↓reduceIte]; exact hcnt_s
          · simp [h]
        simp_rw [hfactor]
        rw [sum_oriented_red_eq_two_mul hQ (fun _ => 2 * (Q.card : ℝ))]
        simp only [MomentWord.denom, MomentWord.evalEdge, Finset.sum_const, nsmul_eq_mul]
        push_cast; field_simp
      · exact (Fintype.sum_equiv eqv _ _ fun _ => rfl).symm
    · intro ψ g r _ _ hcm
      have h01 := hcm.2 0 1; have h23 := hcm.2 2 3
      change s(ψ 0, ψ 1) ∈ Q ↔ hasEdge r 0 1 = true at h01
      change s(ψ 2, ψ 3) ∈ Q ↔ hasEdge r 2 3 = true at h23
      simp only [MomentWord.matchPat, Bool.and_eq_true, ← h01, ← h23]
  · -- wtt (order 4, denom 1)
    rw [sum_all_colored_eq_card hQ (n := 4) (by decide) MomentWord.wtt.matchPat
      (fun ψ => s(ψ 0, ψ 1) ∈ Q ∧ (G.Adj (ψ 0) (ψ 2) ∧ G.Adj (ψ 1) (ψ 2)) ∧ (G.Adj (ψ 0) (ψ 3) ∧ G.Adj (ψ 1) (ψ 3)))]
    · let eqv : (Fin 4 → V) ≃ (V × V) × V × V :=
        { toFun := fun ψ => ((ψ 0, ψ 1), ψ 2, ψ 3)
          invFun := fun ⟨⟨a, b⟩, c, d⟩ i => match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d
          left_inv := fun ψ => by ext i; fin_cases i <;> rfl
          right_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl }
      trans ∑ t : (V × V) × V × V,
            if s(t.1.1, t.1.2) ∈ Q ∧ (G.Adj t.1.1 t.2.1 ∧ G.Adj t.1.2 t.2.1) ∧ (G.Adj t.1.1 t.2.2 ∧ G.Adj t.1.2 t.2.2)
            then (1 : ℝ) else 0
      · simp_rw [Fintype.sum_prod_type]
        have hfactor : ∀ u v : V,
            (∑ c : V, ∑ d : V, if s(u, v) ∈ Q ∧ (G.Adj u c ∧ G.Adj v c) ∧ (G.Adj u d ∧ G.Adj v d) then (1 : ℝ) else 0) =
            if s(u, v) ∈ Q then ((Δ : ℝ) * t_edge G Δ s(u, v)) * ((Δ : ℝ) * t_edge G Δ s(u, v)) else 0 := by
          intro u v; by_cases h : s(u, v) ∈ Q
          · simp only [h, true_and, ↓reduceIte, t_edge_mk, ← hcnt_t u v]
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro c _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro d _
            split_ifs <;> simp_all
          · simp [h]
        simp_rw [hfactor]
        rw [sum_oriented_red_eq_two_mul hQ (fun e => ((Δ : ℝ) * t_edge G Δ e) * ((Δ : ℝ) * t_edge G Δ e))]
        simp only [MomentWord.denom, MomentWord.evalEdge]
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro e _; push_cast; ring
      · exact (Fintype.sum_equiv eqv _ _ fun _ => rfl).symm
    · intro ψ g r _ _ hcm
      have h01 := hcm.2 0 1; have h02 := hcm.1 0 2; have h12 := hcm.1 1 2
      have h03 := hcm.1 0 3; have h13 := hcm.1 1 3
      change s(ψ 0, ψ 1) ∈ Q ↔ hasEdge r 0 1 = true at h01
      change G.Adj (ψ 0) (ψ 2) ↔ hasEdge g 0 2 = true at h02
      change G.Adj (ψ 1) (ψ 2) ↔ hasEdge g 1 2 = true at h12
      change G.Adj (ψ 0) (ψ 3) ↔ hasEdge g 0 3 = true at h03
      change G.Adj (ψ 1) (ψ 3) ↔ hasEdge g 1 3 = true at h13
      simp only [MomentWord.matchPat, Bool.and_eq_true, ← h01, ← h02, ← h12, ← h03, ← h13, and_assoc]
  · -- wmt (order 5, denom 2)
    rw [sum_all_colored_eq_card hQ (n := 5) (by decide) MomentWord.wmt.matchPat
      (fun ψ => s(ψ 0, ψ 1) ∈ Q ∧
        (G.Adj (ψ 2) (ψ 3) ∧ (G.Adj (ψ 0) (ψ 2) ∨ G.Adj (ψ 1) (ψ 2)) ∧ (G.Adj (ψ 0) (ψ 3) ∨ G.Adj (ψ 1) (ψ 3))) ∧
        (G.Adj (ψ 0) (ψ 4) ∧ G.Adj (ψ 1) (ψ 4)))]
    · let eqv : (Fin 5 → V) ≃ (V × V) × (V × V) × V :=
        { toFun := fun ψ => ((ψ 0, ψ 1), (ψ 2, ψ 3), ψ 4)
          invFun := fun ⟨⟨a, b⟩, ⟨c, d⟩, e⟩ i =>
            match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d | ⟨4, _⟩ => e
          left_inv := fun ψ => by ext i; fin_cases i <;> rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, _⟩ => rfl }
      trans ∑ t : (V × V) × (V × V) × V,
            if s(t.1.1, t.1.2) ∈ Q ∧
              (G.Adj t.2.1.1 t.2.1.2 ∧ (G.Adj t.1.1 t.2.1.1 ∨ G.Adj t.1.2 t.2.1.1) ∧ (G.Adj t.1.1 t.2.1.2 ∨ G.Adj t.1.2 t.2.1.2)) ∧
              (G.Adj t.1.1 t.2.2 ∧ G.Adj t.1.2 t.2.2)
            then (1 : ℝ) else 0
      · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type (f := fun (q : (V × V) × V) => _)]
        have hfactor : ∀ u v : V,
            (∑ p : V × V, ∑ e : V,
              if s(u, v) ∈ Q ∧
                (G.Adj p.1 p.2 ∧ (G.Adj u p.1 ∨ G.Adj v p.1) ∧ (G.Adj u p.2 ∨ G.Adj v p.2)) ∧
                (G.Adj u e ∧ G.Adj v e)
              then (1 : ℝ) else 0) =
            if s(u, v) ∈ Q then (2 * (Δ : ℝ) ^ 2 * m_edge G Δ s(u, v)) * ((Δ : ℝ) * t_edge G Δ s(u, v)) else 0 := by
          intro u v; by_cases h : s(u, v) ∈ Q
          · simp only [h, true_and, ↓reduceIte, m_edge_mk, t_edge_mk, ← hcnt_m u v, ← hcnt_t u v]
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro p _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro e _
            split_ifs <;> simp_all
          · simp [h]
        simp_rw [hfactor]
        rw [sum_oriented_red_eq_two_mul hQ (fun e => (2 * (Δ : ℝ) ^ 2 * m_edge G Δ e) * ((Δ : ℝ) * t_edge G Δ e))]
        simp only [MomentWord.denom, MomentWord.evalEdge]
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro e _; push_cast; ring
      · exact (Fintype.sum_equiv eqv _ _ fun _ => rfl).symm
    · intro ψ g r _ _ hcm
      have h01 := hcm.2 0 1; have h23 := hcm.1 2 3; have h02 := hcm.1 0 2; have h12 := hcm.1 1 2
      have h03 := hcm.1 0 3; have h13 := hcm.1 1 3; have h04 := hcm.1 0 4; have h14 := hcm.1 1 4
      change s(ψ 0, ψ 1) ∈ Q ↔ hasEdge r 0 1 = true at h01
      change G.Adj (ψ 2) (ψ 3) ↔ hasEdge g 2 3 = true at h23
      change G.Adj (ψ 0) (ψ 2) ↔ hasEdge g 0 2 = true at h02
      change G.Adj (ψ 1) (ψ 2) ↔ hasEdge g 1 2 = true at h12
      change G.Adj (ψ 0) (ψ 3) ↔ hasEdge g 0 3 = true at h03
      change G.Adj (ψ 1) (ψ 3) ↔ hasEdge g 1 3 = true at h13
      change G.Adj (ψ 0) (ψ 4) ↔ hasEdge g 0 4 = true at h04
      change G.Adj (ψ 1) (ψ 4) ↔ hasEdge g 1 4 = true at h14
      simp only [MomentWord.matchPat, Bool.and_eq_true, Bool.or_eq_true,
        ← h01, ← h23, ← h02, ← h12, ← h03, ← h13, ← h04, ← h14, and_assoc]
  · -- wst (order 5, denom 2)
    rw [sum_all_colored_eq_card hQ (n := 5) (by decide) MomentWord.wst.matchPat
      (fun ψ => s(ψ 0, ψ 1) ∈ Q ∧ s(ψ 2, ψ 3) ∈ Q ∧ (G.Adj (ψ 0) (ψ 4) ∧ G.Adj (ψ 1) (ψ 4)))]
    · let eqv : (Fin 5 → V) ≃ (V × V) × (V × V) × V :=
        { toFun := fun ψ => ((ψ 0, ψ 1), (ψ 2, ψ 3), ψ 4)
          invFun := fun ⟨⟨a, b⟩, ⟨c, d⟩, e⟩ i =>
            match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d | ⟨4, _⟩ => e
          left_inv := fun ψ => by ext i; fin_cases i <;> rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, _⟩ => rfl }
      trans ∑ t : (V × V) × (V × V) × V,
            if s(t.1.1, t.1.2) ∈ Q ∧ s(t.2.1.1, t.2.1.2) ∈ Q ∧ (G.Adj t.1.1 t.2.2 ∧ G.Adj t.1.2 t.2.2)
            then (1 : ℝ) else 0
      · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type (f := fun (q : (V × V) × V) => _)]
        have hfactor : ∀ u v : V,
            (∑ p : V × V, ∑ e : V,
              if s(u, v) ∈ Q ∧ s(p.1, p.2) ∈ Q ∧ (G.Adj u e ∧ G.Adj v e) then (1 : ℝ) else 0) =
            if s(u, v) ∈ Q then (2 * (Q.card : ℝ)) * ((Δ : ℝ) * t_edge G Δ s(u, v)) else 0 := by
          intro u v; by_cases h : s(u, v) ∈ Q
          · simp only [h, true_and, ↓reduceIte, t_edge_mk, ← hcnt_s, ← hcnt_t u v]
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro p _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro e _
            split_ifs <;> simp_all
          · simp [h]
        simp_rw [hfactor]
        rw [sum_oriented_red_eq_two_mul hQ (fun e => (2 * (Q.card : ℝ)) * ((Δ : ℝ) * t_edge G Δ e))]
        simp only [MomentWord.denom, MomentWord.evalEdge]
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro e _; push_cast; field_simp
      · exact (Fintype.sum_equiv eqv _ _ fun _ => rfl).symm
    · intro ψ g r _ _ hcm
      have h01 := hcm.2 0 1; have h23 := hcm.2 2 3; have h04 := hcm.1 0 4; have h14 := hcm.1 1 4
      change s(ψ 0, ψ 1) ∈ Q ↔ hasEdge r 0 1 = true at h01
      change s(ψ 2, ψ 3) ∈ Q ↔ hasEdge r 2 3 = true at h23
      change G.Adj (ψ 0) (ψ 4) ↔ hasEdge g 0 4 = true at h04
      change G.Adj (ψ 1) (ψ 4) ↔ hasEdge g 1 4 = true at h14
      simp only [MomentWord.matchPat, Bool.and_eq_true, ← h01, ← h23, ← h04, ← h14, and_assoc]
  · -- wmm (order 6, denom 4)
    rw [sum_all_colored_eq_card hQ (n := 6) (by decide) MomentWord.wmm.matchPat
      (fun ψ => s(ψ 0, ψ 1) ∈ Q ∧
        (G.Adj (ψ 2) (ψ 3) ∧ (G.Adj (ψ 0) (ψ 2) ∨ G.Adj (ψ 1) (ψ 2)) ∧ (G.Adj (ψ 0) (ψ 3) ∨ G.Adj (ψ 1) (ψ 3))) ∧
        (G.Adj (ψ 4) (ψ 5) ∧ (G.Adj (ψ 0) (ψ 4) ∨ G.Adj (ψ 1) (ψ 4)) ∧ (G.Adj (ψ 0) (ψ 5) ∨ G.Adj (ψ 1) (ψ 5))))]
    · let eqv : (Fin 6 → V) ≃ (V × V) × (V × V) × (V × V) :=
        { toFun := fun ψ => ((ψ 0, ψ 1), (ψ 2, ψ 3), (ψ 4, ψ 5))
          invFun := fun ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩ i =>
            match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d | ⟨4, _⟩ => e | ⟨5, _⟩ => f
          left_inv := fun ψ => by ext i; fin_cases i <;> rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
      trans ∑ t : (V × V) × (V × V) × (V × V),
            if s(t.1.1, t.1.2) ∈ Q ∧
              (G.Adj t.2.1.1 t.2.1.2 ∧ (G.Adj t.1.1 t.2.1.1 ∨ G.Adj t.1.2 t.2.1.1) ∧ (G.Adj t.1.1 t.2.1.2 ∨ G.Adj t.1.2 t.2.1.2)) ∧
              (G.Adj t.2.2.1 t.2.2.2 ∧ (G.Adj t.1.1 t.2.2.1 ∨ G.Adj t.1.2 t.2.2.1) ∧ (G.Adj t.1.1 t.2.2.2 ∨ G.Adj t.1.2 t.2.2.2))
            then (1 : ℝ) else 0
      · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type (f := fun (q : (V × V) × (V × V)) => _)]
        have hfactor : ∀ u v : V,
            (∑ p : V × V, ∑ q : V × V,
              if s(u, v) ∈ Q ∧
                (G.Adj p.1 p.2 ∧ (G.Adj u p.1 ∨ G.Adj v p.1) ∧ (G.Adj u p.2 ∨ G.Adj v p.2)) ∧
                (G.Adj q.1 q.2 ∧ (G.Adj u q.1 ∨ G.Adj v q.1) ∧ (G.Adj u q.2 ∨ G.Adj v q.2))
              then (1 : ℝ) else 0) =
            if s(u, v) ∈ Q then (2 * (Δ : ℝ) ^ 2 * m_edge G Δ s(u, v)) * (2 * (Δ : ℝ) ^ 2 * m_edge G Δ s(u, v)) else 0 := by
          intro u v; by_cases h : s(u, v) ∈ Q
          · simp only [h, true_and, ↓reduceIte, m_edge_mk, ← hcnt_m u v]
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro p _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro q _
            split_ifs <;> simp_all
          · simp [h]
        simp_rw [hfactor]
        rw [sum_oriented_red_eq_two_mul hQ (fun e => (2 * (Δ : ℝ) ^ 2 * m_edge G Δ e) * (2 * (Δ : ℝ) ^ 2 * m_edge G Δ e))]
        simp only [MomentWord.denom, MomentWord.evalEdge]
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro e _; push_cast; ring
      · exact (Fintype.sum_equiv eqv _ _ fun _ => rfl).symm
    · intro ψ g r _ _ hcm
      have h01 := hcm.2 0 1; have h23 := hcm.1 2 3; have h02 := hcm.1 0 2; have h12 := hcm.1 1 2
      have h03 := hcm.1 0 3; have h13 := hcm.1 1 3; have h45 := hcm.1 4 5
      have h04 := hcm.1 0 4; have h14 := hcm.1 1 4; have h05 := hcm.1 0 5; have h15 := hcm.1 1 5
      change s(ψ 0, ψ 1) ∈ Q ↔ hasEdge r 0 1 = true at h01
      change G.Adj (ψ 2) (ψ 3) ↔ hasEdge g 2 3 = true at h23
      change G.Adj (ψ 0) (ψ 2) ↔ hasEdge g 0 2 = true at h02
      change G.Adj (ψ 1) (ψ 2) ↔ hasEdge g 1 2 = true at h12
      change G.Adj (ψ 0) (ψ 3) ↔ hasEdge g 0 3 = true at h03
      change G.Adj (ψ 1) (ψ 3) ↔ hasEdge g 1 3 = true at h13
      change G.Adj (ψ 4) (ψ 5) ↔ hasEdge g 4 5 = true at h45
      change G.Adj (ψ 0) (ψ 4) ↔ hasEdge g 0 4 = true at h04
      change G.Adj (ψ 1) (ψ 4) ↔ hasEdge g 1 4 = true at h14
      change G.Adj (ψ 0) (ψ 5) ↔ hasEdge g 0 5 = true at h05
      change G.Adj (ψ 1) (ψ 5) ↔ hasEdge g 1 5 = true at h15
      simp only [MomentWord.matchPat, Bool.and_eq_true, Bool.or_eq_true,
        ← h01, ← h23, ← h02, ← h12, ← h03, ← h13, ← h45, ← h04, ← h14, ← h05, ← h15, and_assoc]
  · -- wms (order 6, denom 4)
    rw [sum_all_colored_eq_card hQ (n := 6) (by decide) MomentWord.wms.matchPat
      (fun ψ => s(ψ 0, ψ 1) ∈ Q ∧
        (G.Adj (ψ 2) (ψ 3) ∧ (G.Adj (ψ 0) (ψ 2) ∨ G.Adj (ψ 1) (ψ 2)) ∧ (G.Adj (ψ 0) (ψ 3) ∨ G.Adj (ψ 1) (ψ 3))) ∧
        s(ψ 4, ψ 5) ∈ Q)]
    · let eqv : (Fin 6 → V) ≃ (V × V) × (V × V) × (V × V) :=
        { toFun := fun ψ => ((ψ 0, ψ 1), (ψ 2, ψ 3), (ψ 4, ψ 5))
          invFun := fun ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩ i =>
            match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d | ⟨4, _⟩ => e | ⟨5, _⟩ => f
          left_inv := fun ψ => by ext i; fin_cases i <;> rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
      trans ∑ t : (V × V) × (V × V) × (V × V),
            if s(t.1.1, t.1.2) ∈ Q ∧
              (G.Adj t.2.1.1 t.2.1.2 ∧ (G.Adj t.1.1 t.2.1.1 ∨ G.Adj t.1.2 t.2.1.1) ∧ (G.Adj t.1.1 t.2.1.2 ∨ G.Adj t.1.2 t.2.1.2)) ∧
              s(t.2.2.1, t.2.2.2) ∈ Q
            then (1 : ℝ) else 0
      · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type (f := fun (q : (V × V) × (V × V)) => _)]
        have hfactor : ∀ u v : V,
            (∑ p : V × V, ∑ q : V × V,
              if s(u, v) ∈ Q ∧
                (G.Adj p.1 p.2 ∧ (G.Adj u p.1 ∨ G.Adj v p.1) ∧ (G.Adj u p.2 ∨ G.Adj v p.2)) ∧
                s(q.1, q.2) ∈ Q
              then (1 : ℝ) else 0) =
            if s(u, v) ∈ Q then (2 * (Δ : ℝ) ^ 2 * m_edge G Δ s(u, v)) * (2 * (Q.card : ℝ)) else 0 := by
          intro u v; by_cases h : s(u, v) ∈ Q
          · simp only [h, true_and, ↓reduceIte, m_edge_mk, ← hcnt_m u v, ← hcnt_s]
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro p _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro q _
            split_ifs <;> simp_all
          · simp [h]
        simp_rw [hfactor]
        rw [sum_oriented_red_eq_two_mul hQ (fun e => (2 * (Δ : ℝ) ^ 2 * m_edge G Δ e) * (2 * (Q.card : ℝ)))]
        simp only [MomentWord.denom, MomentWord.evalEdge]
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro e _; push_cast; field_simp; ring
      · exact (Fintype.sum_equiv eqv _ _ fun _ => rfl).symm
    · intro ψ g r _ _ hcm
      have h01 := hcm.2 0 1; have h23 := hcm.1 2 3; have h02 := hcm.1 0 2; have h12 := hcm.1 1 2
      have h03 := hcm.1 0 3; have h13 := hcm.1 1 3; have h45 := hcm.2 4 5
      change s(ψ 0, ψ 1) ∈ Q ↔ hasEdge r 0 1 = true at h01
      change G.Adj (ψ 2) (ψ 3) ↔ hasEdge g 2 3 = true at h23
      change G.Adj (ψ 0) (ψ 2) ↔ hasEdge g 0 2 = true at h02
      change G.Adj (ψ 1) (ψ 2) ↔ hasEdge g 1 2 = true at h12
      change G.Adj (ψ 0) (ψ 3) ↔ hasEdge g 0 3 = true at h03
      change G.Adj (ψ 1) (ψ 3) ↔ hasEdge g 1 3 = true at h13
      change s(ψ 4, ψ 5) ∈ Q ↔ hasEdge r 4 5 = true at h45
      simp only [MomentWord.matchPat, Bool.and_eq_true, Bool.or_eq_true,
        ← h01, ← h23, ← h02, ← h12, ← h03, ← h13, ← h45, and_assoc]
  · -- wss (order 6, denom 4)
    rw [sum_all_colored_eq_card hQ (n := 6) (by decide) MomentWord.wss.matchPat
      (fun ψ => s(ψ 0, ψ 1) ∈ Q ∧ s(ψ 2, ψ 3) ∈ Q ∧ s(ψ 4, ψ 5) ∈ Q)]
    · let eqv : (Fin 6 → V) ≃ (V × V) × (V × V) × (V × V) :=
        { toFun := fun ψ => ((ψ 0, ψ 1), (ψ 2, ψ 3), (ψ 4, ψ 5))
          invFun := fun ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩ i =>
            match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d | ⟨4, _⟩ => e | ⟨5, _⟩ => f
          left_inv := fun ψ => by ext i; fin_cases i <;> rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
      trans ∑ t : (V × V) × (V × V) × (V × V),
            if s(t.1.1, t.1.2) ∈ Q ∧ s(t.2.1.1, t.2.1.2) ∈ Q ∧ s(t.2.2.1, t.2.2.2) ∈ Q
            then (1 : ℝ) else 0
      · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type (f := fun (q : (V × V) × (V × V)) => _)]
        have hfactor : ∀ u v : V,
            (∑ p : V × V, ∑ q : V × V,
              if s(u, v) ∈ Q ∧ s(p.1, p.2) ∈ Q ∧ s(q.1, q.2) ∈ Q then (1 : ℝ) else 0) =
            if s(u, v) ∈ Q then (2 * (Q.card : ℝ)) * (2 * (Q.card : ℝ)) else 0 := by
          intro u v; by_cases h : s(u, v) ∈ Q
          · simp only [h, true_and, ↓reduceIte, ← hcnt_s]
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro p _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro q _
            split_ifs <;> simp_all
          · simp [h]
        simp_rw [hfactor]
        rw [sum_oriented_red_eq_two_mul hQ (fun _ => (2 * (Q.card : ℝ)) * (2 * (Q.card : ℝ)))]
        simp only [MomentWord.denom, MomentWord.evalEdge]
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro e _; push_cast; field_simp; ring
      · exact (Fintype.sum_equiv eqv _ _ fun _ => rfl).symm
    · intro ψ g r _ _ hcm
      have h01 := hcm.2 0 1; have h23 := hcm.2 2 3; have h45 := hcm.2 4 5
      change s(ψ 0, ψ 1) ∈ Q ↔ hasEdge r 0 1 = true at h01
      change s(ψ 2, ψ 3) ∈ Q ↔ hasEdge r 2 3 = true at h23
      change s(ψ 4, ψ 5) ∈ Q ↔ hasEdge r 4 5 = true at h45
      simp only [MomentWord.matchPat, Bool.and_eq_true, ← h01, ← h23, ← h45, and_assoc]

end WithFintypeDecEq

end ColoredY

end ErdosNesetril

module

public import ErdosNesetril.ExactSectionEngine
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

@[expose] public section

/-!
# End-to-End Exact `5/4` Identity Bridge (`ExactIdentityBridge`)

Connects Layers 1–4 (`ExactCatalogEngine`, `ExactGeomEngine`, `ExactSectionEngine`) into
the single master deduction theorem `sound_section_master`:
given the shared verified catalog/geometry/S-transpose infrastructure and any section's
verified `(pw, D, LU, PSD, key-check)` certificates, proves
`((unit : ℝ) / (marginDenom : ℝ)) * deltaQ Δ Q ≤ evalPolyWeights G Δ Q pw`.
-/

namespace ErdosNesetril

private lemma testBit_one_shl (m k : ℕ) : (1 <<< m).testBit k = decide (k = m) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]; simp [eq_comm]

private lemma list_map_sum_eq_fin_sum {α : Type*} (L : List α) (f : α → ℝ) :
    (L.map f).sum = ∑ i : Fin L.length, f (L.get i) := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ, ih]
    rfl

/-! ### Helper: Flattening `RootSpec` Upper-Triangular Blocks to Match `SBlock`s -/

def rootRowSpecs (k m : ℕ) (fg_i : ℕ × ℕ) :
    List (ℕ × ℕ) → List ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ)
  | [], _ => []
  | _, [] => []
  | fg_j :: restF, bid :: restB =>
    (bid, k, m, fg_i.1 ||| liftMask k m fg_j.1, fg_i.2 ||| liftMask k m fg_j.2) ::
      rootRowSpecs k m fg_i restF restB

def rootBlockSpecs (k m : ℕ) :
    List (ℕ × ℕ) → List (List ℕ) → List (ℕ × ℕ × ℕ × ℕ × ℕ)
  | [], _ => []
  | _, [] => []
  | fg_i :: restF, rowBids :: restB =>
    rootRowSpecs k m fg_i (fg_i :: restF) rowBids ++ rootBlockSpecs k m restF restB

lemma evalRootRowY_eq_sum_specs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (Q : Finset (Sym2 V))
    (k m : ℕ) (fg_i : ℕ × ℕ) (cBlkTree : Tree16 ℤ)
    (F : List (ℕ × ℕ)) (B : List ℕ) :
    evalRootRowY G Δ Q k m fg_i cBlkTree F B =
      ((rootRowSpecs k m fg_i F B).map (fun t =>
        ((cBlkTree.get4 (0 : ℤ) t.1 : ℤ) : ℝ) *
          ((crossColored t.2.1 t.2.2.1).map (fun p =>
            Y G Δ Q (t.2.1 + 2 * t.2.2.1) (t.2.2.2.1 ||| p.1) (t.2.2.2.2 ||| p.2))).sum)).sum := by
  induction F generalizing B with
  | nil => simp [evalRootRowY, rootRowSpecs]
  | cons fg_j restF ih =>
    cases B with
    | nil => simp [evalRootRowY, rootRowSpecs]
    | cons bid restB =>
      simp only [evalRootRowY, rootRowSpecs, List.map_cons, List.sum_cons, ih restB]

lemma evalRootMatY_eq_sum_specs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (Q : Finset (Sym2 V))
    (k m : ℕ) (cBlkTree : Tree16 ℤ)
    (F : List (ℕ × ℕ)) (B : List (List ℕ)) :
    evalRootMatY G Δ Q k m cBlkTree F B =
      ((rootBlockSpecs k m F B).map (fun t =>
        ((cBlkTree.get4 (0 : ℤ) t.1 : ℤ) : ℝ) *
          ((crossColored t.2.1 t.2.2.1).map (fun p =>
            Y G Δ Q (t.2.1 + 2 * t.2.2.1) (t.2.2.2.1 ||| p.1) (t.2.2.2.2 ||| p.2))).sum)).sum := by
  induction F generalizing B with
  | nil => simp [evalRootMatY, rootBlockSpecs]
  | cons fg_i restF ih =>
    cases B with
    | nil => simp [evalRootMatY, rootBlockSpecs]
    | cons rowBids restB =>
      simp only [evalRootMatY, rootBlockSpecs, List.map_append, List.sum_append,
        evalRootRowY_eq_sum_specs, ih restB]

/-! ### Unconditional `actMask`-Invariance of `Y` -/

/-- `Y G Δ Q n` is unconditionally `Equiv.Perm (Fin n)`-invariant under `actMask`. -/
lemma Y_actMask {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} {Q : Finset (Sym2 V)}
    {n : ℕ} (hn6 : n ≤ 6) (σ : Equiv.Perm (Fin n)) (g r : ℕ) :
    Y G Δ Q n (actMask hn6 σ g) (actMask hn6 σ r) = Y G Δ Q n g r := by
  unfold Y
  congr 1
  rw [Ysum_eq_sum, Ysum_eq_sum]
  let eqv : (Fin n → V) ≃ (Fin n → V) := Equiv.arrowCongr σ (Equiv.refl V)
  refine Fintype.sum_equiv eqv.symm _ _ fun ψ => ?_
  have hiff : IsColoredMap G Q n (actMask hn6 σ g) (actMask hn6 σ r) ψ ↔
      IsColoredMap G Q n g r (eqv.symm ψ) := by
    constructor
    · rintro ⟨hg, hr⟩
      refine ⟨fun a b => ?_, fun a b => ?_⟩
      · have h := hg (σ a) (σ b)
        rw [actMask_hasEdge hn6 σ g a b] at h
        exact h
      · have h := hr (σ a) (σ b)
        rw [actMask_hasEdge hn6 σ r a b] at h
        exact h
    · rintro ⟨hg, hr⟩
      refine ⟨fun a b => ?_, fun a b => ?_⟩
      · have h := hg (σ.symm a) (σ.symm b)
        have h1 := actMask_hasEdge hn6 σ g (σ.symm a) (σ.symm b)
        simp only [Equiv.apply_symm_apply] at h1
        change G.Adj (ψ (σ (σ.symm a))) (ψ (σ (σ.symm b))) ↔ _ at h
        simp only [Equiv.apply_symm_apply] at h
        rw [h1]; exact h
      · have h := hr (σ.symm a) (σ.symm b)
        have h1 := actMask_hasEdge hn6 σ r (σ.symm a) (σ.symm b)
        simp only [Equiv.apply_symm_apply] at h1
        change s(ψ (σ (σ.symm a)), ψ (σ (σ.symm b))) ∈ Q ↔ _ at h
        simp only [Equiv.apply_symm_apply] at h
        rw [h1]; exact h
  simp only [hiff]

/-! ### Polynomial Evaluation & Order-Level Key Identities -/

/-- Evaluate `∑ w, pw[w] * w.denom * E[w]` on a regular graph `(G, Δ, Q)`. -/
noncomputable def evalPolyWeights {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (Q : Finset (Sym2 V))
    (pw : PolyWeights) : ℝ :=
  let E (w : MomentWord) : ℝ := (w.denom : ℝ) * ((∑ e ∈ Q, w.evalEdge G Δ Q e) / (Q.card : ℝ))
  (pw.w1 : ℝ) * E .w1 + (pw.wt : ℝ) * E .wt + (pw.wm : ℝ) * E .wm + (pw.ws : ℝ) * E .ws +
  (pw.wtt : ℝ) * E .wtt + (pw.wmt : ℝ) * E .wmt + (pw.wst : ℝ) * E .wst +
  (pw.wmm : ℝ) * E .wmm + (pw.wms : ℝ) * E .wms + (pw.wss : ℝ) * E .wss

private lemma validColored_of_matchPat_linked (w : MomentWord) {g r : ℕ}
    (hg : g < 1 <<< sizeAt w.order) (hrg : isSubmask r g = true)
    (hm : w.matchPat g r = true) (hlink : isLinkedMask g r = true) :
    validColored w.order g r = true := by
  have hr01 : hasEdge r 0 1 = true := by cases w <;> simp_all [MomentWord.matchPat]
  have hr_bit0 : r.testBit 0 = true := ((hasEdge_iff_testBit r 0 1).mp hr01).2
  have hr_pos : 0 < r := by
    by_contra h0; have : r = 0 := by omega
    rw [this, Nat.zero_testBit] at hr_bit0; exact absurd hr_bit0 (by decide)
  have hg_of_r : ∀ a b, hasEdge r a b = true → hasEdge g a b = true := fun a b h => by
    rw [hasEdge_iff_testBit] at h ⊢
    exact ⟨h.1, (isSubmask_iff_testBit r g).mp hrg _ h.2⟩
  have hg01 : hasEdge g 0 1 = true := hg_of_r 0 1 hr01
  have hconn : isConnected w.order g = true := by
    let n := w.order
    have hn2 : 2 ≤ n := w.order_ge_2
    have hkeep : ∀ (s k : ℕ), s.testBit k = true → (reachStep n g s).testBit k = true := fun s k hk => by
      unfold reachStep; rw [reachStep_go_testBit]; exact Or.inl hk
    have hedge : ∀ (s x y : ℕ), x < n → y < n → s.testBit x = true → hasEdge g x y = true →
        (reachStep n g s).testBit y = true := fun s x y hx hy hsx hxy => by
      unfold reachStep; rw [reachStep_go_testBit]; right
      by_cases hlt : y < x
      · exact ⟨x, hx, y, hlt, hxy, Or.inl hsx, Or.inr rfl⟩
      · have hne : x ≠ y := fun h => by rw [h, hasEdge_irrefl] at hxy; exact absurd hxy (by decide)
        rw [hasEdge_symm] at hxy
        exact ⟨y, hy, x, by omega, hxy, Or.inr hsx, Or.inl rfl⟩
    have hstep : ∀ t s, isConnected.iter n g (t + 1) s = reachStep n g (isConnected.iter n g t s) := by
      intro t; induction t with
      | zero => intro s; rfl
      | succ t ih => intro s; simp only [isConnected.iter]; exact ih (reachStep n g s)
    have hmono : ∀ t1 t2 k, t1 ≤ t2 → (isConnected.iter n g t1 1).testBit k = true →
        (isConnected.iter n g t2 1).testBit k = true := by
      intro t1 t2 k hle h1
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      clear hle
      induction d with
      | zero => simpa using h1
      | succ d ih => rw [← Nat.add_assoc, hstep]; exact hkeep _ _ ih
    have hlt_out : ∀ t s, (∀ m ≥ n, s.testBit m = false) →
        ∀ m ≥ n, (isConnected.iter n g t s).testBit m = false := by
      intro t; induction t with
      | zero => intro s hs m hm; exact hs m hm
      | succ t ih =>
        intro s hs m hm; simp only [isConnected.iter]
        apply ih _ _ m hm; intro x hx; by_contra h; simp only [Bool.not_eq_false] at h
        unfold reachStep at h; rw [reachStep_go_testBit] at h
        rcases h with hsx | ⟨i, hi, j, hji, _, _, hxi | hxj⟩
        · rw [hs x hx] at hsx; exact absurd hsx (by decide)
        · omega
        · omega
    have h0_t0 : (isConnected.iter n g 0 1).testBit 0 = true := by simp [isConnected.iter]
    have h1_t1 : (isConnected.iter n g 1 1).testBit 1 = true := by
      rw [show (1 : ℕ) = 0 + 1 by rfl, hstep]
      exact hedge _ 0 1 (by omega) (by omega) h0_t0 hg01
    have hadj01_t2 : ∀ v < n, (hasEdge g 0 v = true ∨ hasEdge g 1 v = true) →
        (isConnected.iter n g 2 1).testBit v = true := by
      intro v hv h01
      rw [show (2 : ℕ) = 1 + 1 by rfl, hstep]
      rcases h01 with h0v | h1v
      · exact hedge _ 0 v (by omega) hv (hmono 0 1 0 (by omega) h0_t0) h0v
      · exact hedge _ 1 v (by omega) hv h1_t1 h1v
    have hred_pair_t3 : ∀ (a b : ℕ), a < b → b < n → pairIdx a b < 15 → 0 < pairIdx a b →
        pairEnd (pairIdx a b) = (a, b) → hasEdge r a b = true →
        (isConnected.iter n g 3 1).testBit a = true ∧ (isConnected.iter n g 3 1).testBit b = true := by
      intro a b hab hbn hpi15 hpi0 hpe hrab
      have hgab : hasEdge g a b = true := hg_of_r a b hrab
      have htb : r.testBit (pairIdx a b) = true := ((hasEdge_iff_testBit r a b).mp hrab).2
      have hj := (isLinkedMask_eq_true_iff g r).mp hlink (pairIdx a b) hpi15 0 hpi0 htb hr_bit0
      unfold isJoined at hj
      rw [hpe, show pairEnd 0 = (0, 1) by rfl] at hj
      simp only [Bool.or_eq_true] at hj
      rcases hj with ((ha0 | ha1) | hb0) | hb1
      · rw [hasEdge_symm] at ha0
        have ha2 := hadj01_t2 a (by omega) (Or.inl ha0)
        exact ⟨hmono 2 3 a (by omega) ha2, by rw [show (3 : ℕ) = 2 + 1 by rfl, hstep]; exact hedge _ a b (by omega) hbn ha2 hgab⟩
      · rw [hasEdge_symm] at ha1
        have ha2 := hadj01_t2 a (by omega) (Or.inr ha1)
        exact ⟨hmono 2 3 a (by omega) ha2, by rw [show (3 : ℕ) = 2 + 1 by rfl, hstep]; exact hedge _ a b (by omega) hbn ha2 hgab⟩
      · rw [hasEdge_symm] at hb0
        have hb2 := hadj01_t2 b hbn (Or.inl hb0)
        rw [hasEdge_symm] at hgab
        exact ⟨by rw [show (3 : ℕ) = 2 + 1 by rfl, hstep]; exact hedge _ b a hbn (by omega) hb2 hgab, hmono 2 3 b (by omega) hb2⟩
      · rw [hasEdge_symm] at hb1
        have hb2 := hadj01_t2 b hbn (Or.inr hb1)
        rw [hasEdge_symm] at hgab
        exact ⟨by rw [show (3 : ℕ) = 2 + 1 by rfl, hstep]; exact hedge _ b a hbn (by omega) hb2 hgab, hmono 2 3 b (by omega) hb2⟩
    have hall : ∀ k < n, (isConnected.iter n g n 1).testBit k = true := by
      cases w <;> simp only [MomentWord.matchPat, Bool.and_eq_true, Bool.or_eq_true] at hm <;>
        intro k hk
      · have hn_eq : n = 2 := rfl; rw [hn_eq] at hk ⊢
        interval_cases k
        · exact hmono 0 2 0 (by omega) h0_t0
        · exact hmono 1 2 1 (by omega) h1_t1
      · have hn_eq : n = 3 := rfl; rw [hn_eq] at hk ⊢
        interval_cases k
        · exact hmono 0 3 0 (by omega) h0_t0
        · exact hmono 1 3 1 (by omega) h1_t1
        · exact hmono 2 3 2 (by omega) (hadj01_t2 2 (by rw [hn_eq]; omega) (Or.inl hm.1.2))
      · have hn_eq : n = 4 := rfl; rw [hn_eq] at hk ⊢
        interval_cases k
        · exact hmono 0 4 0 (by omega) h0_t0
        · exact hmono 1 4 1 (by omega) h1_t1
        · exact hmono 2 4 2 (by omega) (hadj01_t2 2 (by rw [hn_eq]; omega) hm.1.2)
        · exact hmono 2 4 3 (by omega) (hadj01_t2 3 (by rw [hn_eq]; omega) hm.2)
      · have hn_eq : n = 4 := rfl; rw [hn_eq] at hk ⊢
        have h23 := hred_pair_t3 2 3 (by omega) (by rw [hn_eq]; omega) (by decide) (by decide) (by decide) hm.2
        interval_cases k
        · exact hmono 0 4 0 (by omega) h0_t0
        · exact hmono 1 4 1 (by omega) h1_t1
        · exact hmono 3 4 2 (by omega) h23.1
        · exact hmono 3 4 3 (by omega) h23.2
      · have hn_eq : n = 4 := rfl; rw [hn_eq] at hk ⊢
        interval_cases k
        · exact hmono 0 4 0 (by omega) h0_t0
        · exact hmono 1 4 1 (by omega) h1_t1
        · exact hmono 2 4 2 (by omega) (hadj01_t2 2 (by rw [hn_eq]; omega) (Or.inl hm.1.1.1.2))
        · exact hmono 2 4 3 (by omega) (hadj01_t2 3 (by rw [hn_eq]; omega) (Or.inl hm.1.2))
      · have hn_eq : n = 5 := rfl; rw [hn_eq] at hk ⊢
        interval_cases k
        · exact hmono 0 5 0 (by omega) h0_t0
        · exact hmono 1 5 1 (by omega) h1_t1
        · exact hmono 2 5 2 (by omega) (hadj01_t2 2 (by rw [hn_eq]; omega) hm.1.1.1.2)
        · exact hmono 2 5 3 (by omega) (hadj01_t2 3 (by rw [hn_eq]; omega) hm.1.1.2)
        · exact hmono 2 5 4 (by omega) (hadj01_t2 4 (by rw [hn_eq]; omega) (Or.inl hm.1.2))
      · have hn_eq : n = 5 := rfl; rw [hn_eq] at hk ⊢
        have h23 := hred_pair_t3 2 3 (by omega) (by rw [hn_eq]; omega) (by decide) (by decide) (by decide) hm.1.1.2
        interval_cases k
        · exact hmono 0 5 0 (by omega) h0_t0
        · exact hmono 1 5 1 (by omega) h1_t1
        · exact hmono 3 5 2 (by omega) h23.1
        · exact hmono 3 5 3 (by omega) h23.2
        · exact hmono 2 5 4 (by omega) (hadj01_t2 4 (by rw [hn_eq]; omega) (Or.inl hm.1.2))
      · have hn_eq : n = 6 := rfl; rw [hn_eq] at hk ⊢
        interval_cases k
        · exact hmono 0 6 0 (by omega) h0_t0
        · exact hmono 1 6 1 (by omega) h1_t1
        · exact hmono 2 6 2 (by omega) (hadj01_t2 2 (by rw [hn_eq]; omega) hm.1.1.1.1.2)
        · exact hmono 2 6 3 (by omega) (hadj01_t2 3 (by rw [hn_eq]; omega) hm.1.1.1.2)
        · exact hmono 2 6 4 (by omega) (hadj01_t2 4 (by rw [hn_eq]; omega) hm.1.2)
        · exact hmono 2 6 5 (by omega) (hadj01_t2 5 (by rw [hn_eq]; omega) hm.2)
      · have hn_eq : n = 6 := rfl; rw [hn_eq] at hk ⊢
        have h45 := hred_pair_t3 4 5 (by omega) (by rw [hn_eq]; omega) (by decide) (by decide) (by decide) hm.2
        interval_cases k
        · exact hmono 0 6 0 (by omega) h0_t0
        · exact hmono 1 6 1 (by omega) h1_t1
        · exact hmono 2 6 2 (by omega) (hadj01_t2 2 (by rw [hn_eq]; omega) hm.1.1.2)
        · exact hmono 2 6 3 (by omega) (hadj01_t2 3 (by rw [hn_eq]; omega) hm.1.2)
        · exact hmono 3 6 4 (by omega) h45.1
        · exact hmono 3 6 5 (by omega) h45.2
      · have hn_eq : n = 6 := rfl; rw [hn_eq] at hk ⊢
        have h23 := hred_pair_t3 2 3 (by omega) (by rw [hn_eq]; omega) (by decide) (by decide) (by decide) hm.1.2
        have h45 := hred_pair_t3 4 5 (by omega) (by rw [hn_eq]; omega) (by decide) (by decide) (by decide) hm.2
        interval_cases k
        · exact hmono 0 6 0 (by omega) h0_t0
        · exact hmono 1 6 1 (by omega) h1_t1
        · exact hmono 3 6 2 (by omega) h23.1
        · exact hmono 3 6 3 (by omega) h23.2
        · exact hmono 3 6 4 (by omega) h45.1
        · exact hmono 3 6 5 (by omega) h45.2
    unfold isConnected; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨by omega, ?_⟩
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    by_cases hk : k < n
    · rw [decide_eq_true hk]; exact hall k hk
    · rw [decide_eq_false hk]
      exact hlt_out n 1 (fun m hm => by
        by_contra h; simp only [Bool.not_eq_false] at h
        rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h; omega) k (by omega)
  unfold validColored
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨w.order_ge_2, w.order_le_6⟩, hg⟩, hr_pos⟩, hrg⟩, hconn⟩, hlink⟩

/-- Moment sum over canonical keys of order `w.order` via `Y_moment` + `sum_colored_eq_sum_keys`. -/
lemma moment_eq_sum_keys {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hreg : ∀ z : V, G.degree z = Δ) {Q : Finset (Sym2 V)}
    (hQ : IsStrongClique G Q) (hpos : 0 < Q.card)
    (w : MomentWord) (keys : List (ℕ × ℕ)) (hnd : keys.Nodup)
    (hpart :
      (∀ k ∈ keys, validColored w.order k.1 k.2 = true) ∧
      (∀ k1 ∈ keys, ∀ k2 ∈ keys,
        (∃ σ : Equiv.Perm (Fin w.order),
          actMask w.order_le_6 σ k1.1 = k2.1 ∧ actMask w.order_le_6 σ k1.2 = k2.2) → k1 = k2) ∧
      (∀ p ∈ validColoredSet w.order,
        ∃ k ∈ keys, ∃ σ : Equiv.Perm (Fin w.order),
          actMask w.order_le_6 σ k.1 = p.1 ∧ actMask w.order_le_6 σ k.2 = p.2)) :
    (w.denom : ℝ) * ((∑ e ∈ Q, w.evalEdge G Δ Q e) / (Q.card : ℝ)) =
      (keys.map (fun k =>
        ((((genPerms w.order).filter (fun p => matchPerm w k.1 k.2 p)).length : ℝ) /
          (autCount w.order k.1 k.2 : ℝ)) * Y G Δ Q w.order k.1 k.2)).sum := by
  have _ := hreg
  have hm := Y_moment hΔ hQ.1 hpos w
  have hden_ne : (w.denom : ℝ) ≠ 0 := by cases w <;> norm_num [MomentWord.denom]
  have hmul : (w.denom : ℝ) * ((∑ e ∈ Q, w.evalEdge G Δ Q e) / (Q.card : ℝ)) =
      ∑ p ∈ validColoredSet w.order,
        (if w.matchPat p.1 p.2 then (1 : ℝ) else 0) * Y G Δ Q w.order p.1 p.2 := by
    rw [hm]
    have hcancel : (w.denom : ℝ) * ((1 / (w.denom : ℝ)) *
        ∑ g ∈ Finset.range (1 <<< sizeAt w.order),
          ∑ r ∈ (Finset.range (1 <<< sizeAt w.order)).filter (fun r => isSubmask r g),
            if w.matchPat g r = true then Y G Δ Q w.order g r else 0) =
        ∑ g ∈ Finset.range (1 <<< sizeAt w.order),
          ∑ r ∈ (Finset.range (1 <<< sizeAt w.order)).filter (fun r => isSubmask r g),
            if w.matchPat g r = true then Y G Δ Q w.order g r else 0 := by
      field_simp; simp
    rw [hcancel]
    unfold validColoredSet
    rw [Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl; intro g hg_mem
    have hg_lt : g < 1 <<< sizeAt w.order := Finset.mem_range.mp hg_mem
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro r _
    by_cases hrg : isSubmask r g = true
    · by_cases hmp : w.matchPat g r = true
      · by_cases hlk : isLinkedMask g r = true
        · have hvc := validColored_of_matchPat_linked w hg_lt hrg hmp hlk
          simp [hrg, hmp, hvc]
        · have hlf : isLinkedMask g r = false := Bool.eq_false_iff.mpr hlk
          have hvc_f : validColored w.order g r = false := by unfold validColored; simp [hlf]
          have hY0 := Y_unlinked (Δ := Δ) hQ w.order_le_6 hg_lt hrg hlf
          simp [hrg, hmp, hvc_f, hY0]
      · simp [hrg, hmp]
    · have hrg_f : isSubmask r g = false := Bool.eq_false_iff.mpr hrg
      have hvc_f : validColored w.order g r = false := by unfold validColored; simp [hrg_f]
      simp [hrg, hvc_f]
  rw [hmul]
  rw [sum_colored_eq_sum_keys w.order_ge_2 w.order_le_6 keys hnd hpart
    (fun g r => Y G Δ Q w.order g r) (fun σ g r => Y_actMask w.order_le_6 σ g r)
    (fun g r => if w.matchPat g r then (1 : ℝ) else 0)]
  congr 1
  apply List.map_congr_left
  intro k _
  rw [sum_perm_moment_eq_filter w k.1 k.2]

/-- Single `D`-rule identity over `validColoredSet (n + 1)`:
`Y G Δ Q n g r = ∑ p ∈ validColoredSet (n + 1), (if restrictMask n p.1 = g ∧ restrictMask n p.2 = r ∧ hasEdge p.1 v n then 1 else 0) * Y G Δ Q (n + 1) p.1 p.2`. -/
lemma Y_degree_eq_validColoredSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hreg : ∀ z : V, G.degree z = Δ) {Q : Finset (Sym2 V)}
    (hQ : IsStrongClique G Q)
    {n g r v : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5)
    (hvc : validColored n g r = true) (hv : v < n) :
    Y G Δ Q n g r =
      ∑ p ∈ validColoredSet (n + 1),
        (if restrictMask n p.1 = g ∧ restrictMask n p.2 = r ∧ hasEdge p.1 v n = true then (1 : ℝ) else 0) *
          Y G Δ Q (n + 1) p.1 p.2 := by
  unfold validColored at hvc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hvc
  rcases hvc with ⟨⟨⟨⟨⟨⟨_, _⟩, hg⟩, hr0⟩, hrg⟩, hconn⟩, _⟩
  rw [Y_degree hΔ hreg hQ.1 hn2 hn5 hg hrg hv]
  -- Helper: `g ||| (a <<< sizeAt n)` splits uniquely back into `(g, a)`
  have hsz_add : sizeAt (n + 1) = sizeAt n + n := by
    unfold sizeAt; interval_cases n <;> decide
  have hmask_lt : ∀ {x a : ℕ}, x < 1 <<< sizeAt n → a < 1 <<< n →
      x ||| (a <<< sizeAt n) < 1 <<< sizeAt (n + 1) := by
    intro x a hx ha
    rw [Nat.shiftLeft_eq, one_mul] at hx ha
    rw [show (1 <<< sizeAt (n + 1)) = 2 ^ sizeAt (n + 1) by rw [Nat.shiftLeft_eq, one_mul]]
    apply Nat.lt_pow_two_of_testBit; intro k hk
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    have hxf : x.testBit k = false :=
      testBit_false_of_lt_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [hxf, Bool.false_or]
    by_cases hkn : sizeAt n ≤ k
    · simp only [hkn, decide_true, Bool.true_and]
      exact testBit_false_of_lt_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
    · simp [hkn]
  have hrest_or : ∀ {x a : ℕ}, x < 1 <<< sizeAt n → restrictMask n (x ||| (a <<< sizeAt n)) = x := by
    intro x a hx
    apply Nat.eq_of_testBit_eq; intro k
    unfold restrictMask
    rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    by_cases hk : k < sizeAt n
    · simp [hk, show ¬ (sizeAt n ≤ k) by omega]
    · simp only [hk, decide_false, Bool.and_false]
      symm; apply testBit_false_of_lt_pow
      rw [Nat.shiftLeft_eq, one_mul] at hx
      exact lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))
  have hhigh_or : ∀ {x a : ℕ}, x < 1 <<< sizeAt n → a < 1 <<< n →
      (x ||| (a <<< sizeAt n)) >>> sizeAt n = a := by
    intro x a hx ha
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
    have hxf : x.testBit (sizeAt n + k) = false := by
      apply testBit_false_of_lt_pow
      rw [Nat.shiftLeft_eq, one_mul] at hx
      exact lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))
    simp [hxf]
  have hedge_vn : ∀ {x a : ℕ}, x < 1 <<< sizeAt n →
      hasEdge (x ||| (a <<< sizeAt n)) v n = (((a >>> v) &&& 1) == 1) := by
    intro x a hx
    rw [← nat_testBit_eq_shr_and]
    apply Bool.eq_iff_iff.mpr
    rw [hasEdge_iff_testBit, pairIdx_ge_sizeAt_of_right hv, Nat.testBit_or, Nat.testBit_shiftLeft]
    have hxf : x.testBit (sizeAt n + v) = false := by
      apply testBit_false_of_lt_pow
      rw [Nat.shiftLeft_eq, one_mul] at hx
      exact lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))
    simp [show v ≠ n by omega, hxf]
  have hsub_or : ∀ {a b : ℕ}, isSubmask b a = true →
      isSubmask (r ||| (b <<< sizeAt n)) (g ||| (a <<< sizeAt n)) = true := by
    intro a b hba
    rw [isSubmask_iff_testBit]; intro k hk
    rw [Nat.testBit_or, Bool.or_eq_true] at hk ⊢
    rcases hk with hrk | hbk
    · exact Or.inl ((isSubmask_iff_testBit r g).mp hrg k hrk)
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hbk ⊢
      exact Or.inr ⟨hbk.1, (isSubmask_iff_testBit b a).mp hba _ hbk.2⟩
  have hconn_or : ∀ {a : ℕ}, (((a >>> v) &&& 1) == 1) = true →
      isConnected (n + 1) (g ||| (a <<< sizeAt n)) = true := by
    intro a hav
    -- Every vertex `0..n-1` is reachable from `0` via `g`, and `n` is adjacent to `v < n`!
    have hstep_g : ∀ r k, (reachStep n g r).testBit k = true → (reachStep (n + 1) (g ||| (a <<< sizeAt n)) r).testBit k = true := by
      intro r k hk
      unfold reachStep at hk ⊢
      rw [reachStep_go_testBit] at hk ⊢
      rcases hk with hr | ⟨i, hi, j, hji, hed, h1, h2⟩
      · exact Or.inl hr
      · right
        refine ⟨i, by omega, j, hji, ?_, h1, h2⟩
        rw [hasEdge_iff_testBit] at hed ⊢
        refine ⟨hed.1, ?_⟩
        rw [Nat.testBit_or, hed.2, Bool.true_or]
    have hreach_mono : ∀ r1 r2, (∀ k, r1.testBit k = true → r2.testBit k = true) →
        ∀ k, (reachStep (n + 1) (g ||| (a <<< sizeAt n)) r1).testBit k = true →
             (reachStep (n + 1) (g ||| (a <<< sizeAt n)) r2).testBit k = true := by
      intro r1 r2 hsub k hk
      unfold reachStep at hk ⊢
      rw [reachStep_go_testBit] at hk ⊢
      rcases hk with hr | ⟨i, hi, j, hji, hed, h1 | h1, h2⟩
      · exact Or.inl (hsub k hr)
      · exact Or.inr ⟨i, hi, j, hji, hed, Or.inl (hsub i h1), h2⟩
      · exact Or.inr ⟨i, hi, j, hji, hed, Or.inr (hsub j h1), h2⟩
    have hiter_sub : ∀ t r1 r2, (∀ k, r1.testBit k = true → r2.testBit k = true) →
        ∀ k, (isConnected.iter n g t r1).testBit k = true →
             (isConnected.iter (n + 1) (g ||| (a <<< sizeAt n)) t r2).testBit k = true := by
      intro t
      induction t with
      | zero => intro r1 r2 hsub k hk; exact hsub k hk
      | succ t ih =>
        intro r1 r2 hsub k hk
        simp only [isConnected.iter] at hk ⊢
        exact ih _ _ (fun j hj => hreach_mono r1 r2 hsub j (hstep_g r1 j hj)) k hk
    have hiter_lt : ∀ t r, (∀ m ≥ n + 1, r.testBit m = false) →
        ∀ m ≥ n + 1, (isConnected.iter (n + 1) (g ||| (a <<< sizeAt n)) t r).testBit m = false := by
      intro t
      induction t with
      | zero => intro r hr m hm; exact hr m hm
      | succ t ih =>
        intro r hr m hm
        simp only [isConnected.iter]
        apply ih _ _ m hm
        intro x hx; by_contra h; simp only [Bool.not_eq_false] at h
        unfold reachStep at h; rw [reachStep_go_testBit] at h
        rcases h with hrx | ⟨i, hi, j, hji, _, _, hxi | hxj⟩
        · rw [hr x hx] at hrx; exact absurd hrx (by decide)
        · omega
        · omega
    have hconn_eq : isConnected.iter n g n 1 = (1 <<< n) - 1 := by
      unfold isConnected at hconn; simp only [Bool.and_eq_true, beq_iff_eq] at hconn; exact hconn.2
    have h_all_n : ∀ k < n, (isConnected.iter (n + 1) (g ||| (a <<< sizeAt n)) n 1).testBit k = true := by
      intro k hk
      apply hiter_sub n 1 1 (fun _ h => h) k
      rw [hconn_eq, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]; simp [hk]
    have h_step_n : ∀ r, (∀ k < n, r.testBit k = true) →
        ∀ k < n + 1, (reachStep (n + 1) (g ||| (a <<< sizeAt n)) r).testBit k = true := by
      intro r hr k hk
      unfold reachStep; rw [reachStep_go_testBit]
      by_cases hkn : k < n
      · exact Or.inl (hr k hkn)
      · have hkeq : k = n := by omega
        rw [hkeq]; right
        refine ⟨n, by omega, v, hv, ?_, Or.inr (hr v hv), Or.inl rfl⟩
        rw [hasEdge_symm, hedge_vn hg]; exact hav
    have hiter_step : ∀ t r, isConnected.iter (n + 1) (g ||| (a <<< sizeAt n)) (t + 1) r =
        reachStep (n + 1) (g ||| (a <<< sizeAt n)) (isConnected.iter (n + 1) (g ||| (a <<< sizeAt n)) t r) := by
      intro t
      induction t with
      | zero => intro r; rfl
      | succ s ih => intro r; simp only [isConnected.iter]; exact ih (reachStep _ _ r)
    unfold isConnected
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨by omega, ?_⟩
    apply Nat.eq_of_testBit_eq; intro k
    rw [show (1 <<< (n + 1)) = 2 ^ (n + 1) by rw [Nat.shiftLeft_eq, one_mul],
      Nat.testBit_two_pow_sub_one, hiter_step]
    by_cases hk : k < n + 1
    · simp only [hk, decide_true]; exact h_step_n _ h_all_n k hk
    · simp only [hk, decide_false]
      rw [← hiter_step]
      exact hiter_lt (n + 1) 1 (fun m hm => by
        by_contra h; simp only [Bool.not_eq_false] at h
        rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h; omega) k (by omega)
  -- Now compare the two sums via exact bijection `(a, b) ↦ (g ||| a <<< sizeAt n, r ||| b <<< sizeAt n)`!
  -- Drop unlinked terms on LHS using `Y_unlinked`!
  let S_lhs := ((Finset.range (1 <<< n)).filter (fun a => ((a >>> v) &&& 1) == 1)).sigma
    (fun a => (Finset.range (1 <<< n)).filter (fun b => isSubmask b a && isLinkedMask (g ||| (a <<< sizeAt n)) (r ||| (b <<< sizeAt n))))
  have hlhs_eq : ∑ a ∈ (Finset.range (1 <<< n)).filter (fun a => ((a >>> v) &&& 1) == 1),
      ∑ b ∈ (Finset.range (1 <<< n)).filter (fun b => isSubmask b a),
        Y G Δ Q (n + 1) (g ||| (a <<< sizeAt n)) (r ||| (b <<< sizeAt n)) =
      ∑ p ∈ S_lhs, Y G Δ Q (n + 1) (g ||| (p.1 <<< sizeAt n)) (r ||| (p.2 <<< sizeAt n)) := by
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl; intro a ha
    rw [Finset.mem_filter, Finset.mem_range] at ha
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun b => isLinkedMask (g ||| (a <<< sizeAt n)) (r ||| (b <<< sizeAt n)) = true)]
    have hzero : ∑ b ∈ ((Finset.range (1 <<< n)).filter (fun b => isSubmask b a)).filter
        (fun b => ¬ isLinkedMask (g ||| (a <<< sizeAt n)) (r ||| (b <<< sizeAt n)) = true),
        Y G Δ Q (n + 1) (g ||| (a <<< sizeAt n)) (r ||| (b <<< sizeAt n)) = 0 := by
      apply Finset.sum_eq_zero; intro b hb
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hb
      exact Y_unlinked hQ (by omega) (hmask_lt hg ha.1) (hsub_or hb.1.2) (Bool.eq_false_iff.mpr hb.2)
    rw [hzero, add_zero]
    congr 1; ext b; simp [Finset.mem_filter, Bool.and_eq_true, and_assoc]
  rw [hlhs_eq]
  -- Filter RHS by the `if` condition
  let S_rhs := (validColoredSet (n + 1)).filter (fun p =>
    restrictMask n p.1 = g ∧ restrictMask n p.2 = r ∧ hasEdge p.1 v n = true)
  have hrhs_eq : ∑ p ∈ validColoredSet (n + 1),
      (if restrictMask n p.1 = g ∧ restrictMask n p.2 = r ∧ hasEdge p.1 v n = true then (1 : ℝ) else 0) *
        Y G Δ Q (n + 1) p.1 p.2 =
      ∑ p ∈ S_rhs, Y G Δ Q (n + 1) p.1 p.2 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro p _; split_ifs <;> simp
  rw [hrhs_eq]
  refine Finset.sum_bij (fun p _ => (g ||| (p.1 <<< sizeAt n), r ||| (p.2 <<< sizeAt n))) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ⟨a, b⟩ hp
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_range] at hp
    rcases hp with ⟨⟨ha, hav⟩, ⟨hb, hba_link⟩⟩
    rw [Bool.and_eq_true] at hba_link
    rw [Finset.mem_filter]
    refine ⟨?_, hrest_or hg, hrest_or (isSubmask_lt hrg hg), by rw [hedge_vn hg]; exact hav⟩
    unfold validColoredSet
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    refine ⟨⟨hmask_lt hg ha, hmask_lt (isSubmask_lt hrg hg) hb⟩, ?_⟩
    unfold validColored; simp only [Bool.and_eq_true, decide_eq_true_eq]
    have hr_pos : 0 < r ||| (b <<< sizeAt n) := by
      by_contra h0
      have hze : r ||| (b <<< sizeAt n) = 0 := by omega
      have hr0' : r = 0 := Nat.eq_of_testBit_eq fun k => by
        have ht := congrArg (·.testBit k) hze
        simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at ht
        rw [Nat.zero_testBit]; exact ht.1
      omega
    exact ⟨⟨⟨⟨⟨⟨by omega, by omega⟩, hmask_lt hg ha⟩, hr_pos⟩, hsub_or hba_link.1⟩, hconn_or hav⟩, hba_link.2⟩
  · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_range] at h1 h2
    simp only [Prod.mk.injEq] at heq
    have ha : a1 = a2 := by
      have := congrArg (· >>> sizeAt n) heq.1
      rwa [hhigh_or hg h1.1.1, hhigh_or hg h2.1.1] at this
    have hb : b1 = b2 := by
      have := congrArg (· >>> sizeAt n) heq.2
      rwa [hhigh_or (isSubmask_lt hrg hg) h1.2.1, hhigh_or (isSubmask_lt hrg hg) h2.2.1] at this
    exact Sigma.ext ha (by subst ha; exact heq_of_eq hb)
  · intro ⟨g', r'⟩ hp
    rw [Finset.mem_filter] at hp
    rcases hp with ⟨hpv, hrg', hrr', hevn⟩
    unfold validColoredSet at hpv
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hpv
    have hvc' := hpv.2; unfold validColored at hvc'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hvc'
    let a := g' >>> sizeAt n
    let b := r' >>> sizeAt n
    have ha_lt : a < 1 <<< n := by
      rw [Nat.shiftLeft_eq, one_mul]
      apply Nat.lt_pow_two_of_testBit; intro k hk
      rw [Nat.testBit_shiftRight]
      apply testBit_false_of_lt_pow
      have h1 := hpv.1.1; rw [Nat.shiftLeft_eq, one_mul] at h1
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    have hb_lt : b < 1 <<< n := by
      rw [Nat.shiftLeft_eq, one_mul]
      apply Nat.lt_pow_two_of_testBit; intro k hk
      rw [Nat.testBit_shiftRight]
      apply testBit_false_of_lt_pow
      have h1 := hpv.1.2; rw [Nat.shiftLeft_eq, one_mul] at h1
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    have hg'_eq : g ||| (a <<< sizeAt n) = g' := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hk : k < sizeAt n
      · simp only [show ¬ (sizeAt n ≤ k) by omega, decide_false, Bool.false_and, Bool.or_false]
        rw [← hrg']; unfold restrictMask
        rw [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]; simp [hk]
      · have hgf : g.testBit k = false := by
          apply testBit_false_of_lt_pow; rw [Nat.shiftLeft_eq, one_mul] at hg
          exact lt_of_lt_of_le hg (Nat.pow_le_pow_right (by omega) (by omega))
        simp only [hgf, Bool.false_or, show sizeAt n ≤ k by omega, decide_true, Bool.true_and,
          a, Nat.testBit_shiftRight]
        congr 1; omega
    have hr'_eq : r ||| (b <<< sizeAt n) = r' := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hk : k < sizeAt n
      · simp only [show ¬ (sizeAt n ≤ k) by omega, decide_false, Bool.false_and, Bool.or_false]
        rw [← hrr']; unfold restrictMask
        rw [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]; simp [hk]
      · have hrf : r.testBit k = false := by
          apply testBit_false_of_lt_pow
          have hrlt := isSubmask_lt hrg hg; rw [Nat.shiftLeft_eq, one_mul] at hrlt
          exact lt_of_lt_of_le hrlt (Nat.pow_le_pow_right (by omega) (by omega))
        simp only [hrf, Bool.false_or, show sizeAt n ≤ k by omega, decide_true, Bool.true_and,
          b, Nat.testBit_shiftRight]
        congr 1; omega
    have hba : isSubmask b a = true := by
      rw [isSubmask_iff_testBit]; intro k hk
      rw [Nat.testBit_shiftRight] at hk ⊢
      exact (isSubmask_iff_testBit r' g').mp hvc'.1.1.2 _ hk
    have hav : (((a >>> v) &&& 1) == 1) = true := by
      rw [← hedge_vn hg, hg'_eq]; exact hevn
    refine ⟨⟨a, b⟩, ?_, Prod.ext hg'_eq hr'_eq⟩
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    exact ⟨⟨ha_lt, hav⟩, ⟨hb_lt, by rw [Bool.and_eq_true, hg'_eq, hr'_eq]; exact ⟨hba, hvc'.2⟩⟩⟩

/-- Single `L/U`-attachment identity over `validColoredSet (n + 2)`:
`2 * (Q.card / Δ²) * Y G Δ Q n g r = ∑ p ∈ validColoredSet (n + 2), (if restrictMask n p.1 = g ∧ restrictMask n p.2 = r ∧ hasEdge p.2 n (n+1) ∧ (∃ u < n, ...) then 1 else 0) * Y G Δ Q (n + 2) p.1 p.2`. -/
lemma Y_attach_eq_validColoredSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hreg : ∀ z : V, G.degree z = Δ) {Q : Finset (Sym2 V)}
    (hQ : IsStrongClique G Q)
    {n g r : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4)
    (hvc : validColored n g r = true) :
    2 * ((Q.card : ℝ) / (Δ : ℝ) ^ 2) * Y G Δ Q n g r =
      ∑ p ∈ validColoredSet (n + 2),
        (if restrictMask n p.1 = g ∧ restrictMask n p.2 = r ∧
            hasEdge p.2 n (n + 1) = true ∧
            (∃ u : Fin n, hasEdge p.1 u.1 n = true ∨ hasEdge p.1 u.1 (n + 1) = true)
          then (1 : ℝ) else 0) *
          Y G Δ Q (n + 2) p.1 p.2 := by
  unfold validColored at hvc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hvc
  rcases hvc with ⟨⟨⟨⟨⟨⟨_, _⟩, hg⟩, hr0⟩, hrg⟩, hconn⟩, _⟩
  have _ := hreg
  by_cases hpos : 0 < Q.card
  swap
  · have hQ0 : Q.card = 0 := by omega
    have hY0 : ∀ n' g' r', Y G Δ Q n' g' r' = 0 := fun n' g' r' => by
      unfold Y; simp [hQ0]
    simp [hY0]
  have hatt := Y_attach hΔ hQ hpos hn2 hn4 hg hr0 hrg
  have hnd_filt : ((subsetColored (attachPairs n)).filter (fun p => p.1 != 0)).Nodup :=
    ((subsetColored_nodup (attachPairs_nodup hn4)).1).filter _
  have h2 : (2 : ℝ) * ((Q.card : ℝ) / (Δ : ℝ) ^ 2) * Y G Δ Q n g r =
      ∑ p ∈ (subsetColored (attachPairs n)).toFinset.filter (fun p => p.1 ≠ 0),
        Y G Δ Q (n + 2) (g ||| p.1 ||| (1 <<< pairIdx n (n + 1))) (r ||| p.2 ||| (1 <<< pairIdx n (n + 1))) := by
    have hsum_f : (((subsetColored (attachPairs n)).filter (fun p => p.1 != 0)).map (fun p =>
        Y G Δ Q (n + 2) (g ||| p.1 ||| (1 <<< pairIdx n (n + 1))) (r ||| p.2 ||| (1 <<< pairIdx n (n + 1))))).sum =
        ∑ p ∈ (subsetColored (attachPairs n)).toFinset.filter (fun p => p.1 ≠ 0),
          Y G Δ Q (n + 2) (g ||| p.1 ||| (1 <<< pairIdx n (n + 1))) (r ||| p.2 ||| (1 <<< pairIdx n (n + 1))) := by
      rw [← List.sum_toFinset _ hnd_filt]
      congr 1; ext p; simp [List.mem_toFinset]
    rw [mul_assoc, hatt, hsum_f]; ring
  rw [h2]
  -- Drop unlinked terms on LHS via `Y_unlinked` and establish exact bijection with filtered `validColoredSet (n + 2)`!
  have hsz_lt : ∀ b ∈ attachPairs n, sizeAt n ≤ b ∧ b < sizeAt (n + 2) ∧ b ≠ pairIdx n (n + 1) := by
    intro b hb
    unfold attachPairs at hb
    rw [List.mem_append, List.mem_map, List.mem_map] at hb
    rcases hb with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · rw [List.mem_range] at hu
      refine ⟨by rw [pairIdx_ge_sizeAt_of_right hu]; omega, pairIdx_lt_sizeAt (by omega) (by omega) (by omega), ?_⟩
      rw [pairIdx_ge_sizeAt_of_right hu, pairIdx_ge_sizeAt_of_right (by omega : n < n + 1)]
      have : sizeAt n + u < sizeAt (n + 1) := by unfold sizeAt; interval_cases n <;> omega
      omega
    · rw [List.mem_range] at hu
      refine ⟨?_, pairIdx_lt_sizeAt (by omega) (by omega) (by omega), ?_⟩
      · rw [pairIdx_ge_sizeAt_of_right (by omega : u < n + 1)]
        have : sizeAt n ≤ sizeAt (n + 1) := by unfold sizeAt; interval_cases n <;> decide
        omega
      · rw [pairIdx_ge_sizeAt_of_right (by omega : u < n + 1), pairIdx_ge_sizeAt_of_right (by omega : n < n + 1)]
        omega
  have hnew_lt : pairIdx n (n + 1) < sizeAt (n + 2) := pairIdx_lt_sizeAt (by omega) (by omega) (by omega)
  have hnew_ge : sizeAt n ≤ pairIdx n (n + 1) := by
    rw [pairIdx_ge_sizeAt_of_right (by omega : n < n + 1)]
    have : sizeAt n ≤ sizeAt (n + 1) := by unfold sizeAt; interval_cases n <;> decide
    omega
  -- Helper: bits of `p ∈ subsetColored (attachPairs n)` lie strictly inside `attachPairs n`
  have hp_bits : ∀ p ∈ subsetColored (attachPairs n),
      p.1 < 1 <<< sizeAt (n + 2) ∧ isSubmask p.2 p.1 = true ∧
      (∀ k, p.1.testBit k = true → k ∈ attachPairs n) := by
    have hgen : ∀ (bs : List ℕ), (∀ b ∈ bs, b < sizeAt (n + 2)) →
        ∀ p ∈ subsetColored bs, p.1 < 1 <<< sizeAt (n + 2) ∧ isSubmask p.2 p.1 = true ∧
          (∀ k, p.1.testBit k = true → k ∈ bs) := by
      intro bs
      induction bs with
      | nil =>
        intro _ p hp; simp only [subsetColored, List.mem_singleton] at hp; subst hp
        exact ⟨by rw [Nat.shiftLeft_eq, one_mul]; positivity, by simp [isSubmask], fun k hk => by simp at hk⟩
      | cons b bs ih =>
        intro hbs p hp
        have hb := hbs b List.mem_cons_self
        have hbs' : ∀ x ∈ bs, x < sizeAt (n + 2) := fun x hx => hbs x (List.mem_cons_of_mem _ hx)
        simp only [subsetColored, List.mem_append, List.mem_map] at hp
        have hor_lt : ∀ x < 1 <<< sizeAt (n + 2), x ||| (1 <<< b) < 1 <<< sizeAt (n + 2) := by
          intro x hx; rw [Nat.shiftLeft_eq, one_mul] at hx
          rw [show (1 <<< sizeAt (n + 2)) = 2 ^ sizeAt (n + 2) by rw [Nat.shiftLeft_eq, one_mul]]
          apply Nat.lt_pow_two_of_testBit; intro j hj
          rw [Nat.testBit_or, testBit_false_of_lt_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hj)),
            testBit_one_shl]
          simp [show j ≠ b by omega]
        rcases hp with (h0 | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
        · have h := ih hbs' p h0; exact ⟨h.1, h.2.1, fun k hk => List.mem_cons_of_mem _ (h.2.2 k hk)⟩
        · have h := ih hbs' q hq
          refine ⟨hor_lt q.1 h.1, ?_, fun k hk => ?_⟩
          · rw [isSubmask_iff_testBit]; intro j hj
            rw [Nat.testBit_or, (isSubmask_iff_testBit q.2 q.1).mp h.2.1 j hj, Bool.true_or]
          · rw [Nat.testBit_or, testBit_one_shl, Bool.or_eq_true, decide_eq_true_eq] at hk
            rcases hk with hqk | rfl
            · exact List.mem_cons_of_mem _ (h.2.2 k hqk)
            · exact List.mem_cons_self
        · have h := ih hbs' q hq
          refine ⟨hor_lt q.1 h.1, ?_, fun k hk => ?_⟩
          · rw [isSubmask_iff_testBit]; intro j hj
            rw [Nat.testBit_or, Bool.or_eq_true] at hj ⊢
            rcases hj with hqj | hbj
            · exact Or.inl ((isSubmask_iff_testBit q.2 q.1).mp h.2.1 j hqj)
            · exact Or.inr hbj
          · rw [Nat.testBit_or, testBit_one_shl, Bool.or_eq_true, decide_eq_true_eq] at hk
            rcases hk with hqk | rfl
            · exact List.mem_cons_of_mem _ (h.2.2 k hqk)
            · exact List.mem_cons_self
    exact hgen (attachPairs n) (fun b hb => (hsz_lt b hb).2.1)
  -- Helper: `g ||| p.1 ||| newBit` is connected on `n + 2` whenever `p.1 ≠ 0`
  have hconn_att : ∀ p ∈ subsetColored (attachPairs n), p.1 ≠ 0 →
      isConnected (n + 2) (g ||| p.1 ||| (1 <<< pairIdx n (n + 1))) = true := by
    intro p hp hpne
    let g' := g ||| p.1 ||| (1 <<< pairIdx n (n + 1))
    have hbits := hp_bits p hp
    -- Find a bit `b ∈ attachPairs n` set in `p.1`
    have hex_b : ∃ b, p.1.testBit b = true := by
      by_contra hall; push Not at hall
      apply hpne; apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.zero_testBit]; exact Bool.eq_false_iff.mpr (hall k)
    rcases hex_b with ⟨b, hb⟩
    have hbm : b ∈ attachPairs n := hbits.2.2 b hb
    -- Either `b = pairIdx u n` or `b = pairIdx u (n+1)` for some `u < n`
    have hcross : ∃ u < n, hasEdge g' u n = true ∨ hasEdge g' u (n + 1) = true := by
      unfold attachPairs at hbm
      rw [List.mem_append, List.mem_map, List.mem_map] at hbm
      rcases hbm with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · rw [List.mem_range] at hu
        refine ⟨u, hu, Or.inl ?_⟩
        rw [hasEdge_iff_testBit]; exact ⟨by omega, by simp [g', Nat.testBit_or, hb]⟩
      · rw [List.mem_range] at hu
        refine ⟨u, hu, Or.inr ?_⟩
        rw [hasEdge_iff_testBit]; exact ⟨by omega, by simp [g', Nat.testBit_or, hb]⟩
    have hnn1 : hasEdge g' n (n + 1) = true := by
      rw [hasEdge_iff_testBit]; exact ⟨by omega, by simp [g', Nat.testBit_or]⟩
    -- All `0..n-1` reached in `n` steps via `g`; the cross-hit endpoint in step `n+1`; the other in step `n+2`!
    have hstep_g : ∀ r k, (reachStep n g r).testBit k = true → (reachStep (n + 2) g' r).testBit k = true := by
      intro r k hk; unfold reachStep at hk ⊢; rw [reachStep_go_testBit] at hk ⊢
      rcases hk with hr | ⟨i, hi, j, hji, hed, h1, h2⟩
      · exact Or.inl hr
      · right; refine ⟨i, by omega, j, hji, ?_, h1, h2⟩
        rw [hasEdge_iff_testBit] at hed ⊢; exact ⟨hed.1, by simp [g', Nat.testBit_or, hed.2]⟩
    have hreach_mono : ∀ r1 r2, (∀ k, r1.testBit k = true → r2.testBit k = true) →
        ∀ k, (reachStep (n + 2) g' r1).testBit k = true → (reachStep (n + 2) g' r2).testBit k = true := by
      intro r1 r2 hsub k hk; unfold reachStep at hk ⊢; rw [reachStep_go_testBit] at hk ⊢
      rcases hk with hr | ⟨i, hi, j, hji, hed, h1 | h1, h2⟩
      · exact Or.inl (hsub k hr)
      · exact Or.inr ⟨i, hi, j, hji, hed, Or.inl (hsub i h1), h2⟩
      · exact Or.inr ⟨i, hi, j, hji, hed, Or.inr (hsub j h1), h2⟩
    have hiter_sub : ∀ t r1 r2, (∀ k, r1.testBit k = true → r2.testBit k = true) →
        ∀ k, (isConnected.iter n g t r1).testBit k = true →
             (isConnected.iter (n + 2) g' t r2).testBit k = true := by
      intro t; induction t with
      | zero => intro r1 r2 hsub k hk; exact hsub k hk
      | succ t ih =>
        intro r1 r2 hsub k hk; simp only [isConnected.iter] at hk ⊢
        exact ih _ _ (fun j hj => hreach_mono r1 r2 hsub j (hstep_g r1 j hj)) k hk
    have hiter_lt : ∀ t r, (∀ m ≥ n + 2, r.testBit m = false) →
        ∀ m ≥ n + 2, (isConnected.iter (n + 2) g' t r).testBit m = false := by
      intro t; induction t with
      | zero => intro r hr m hm; exact hr m hm
      | succ t ih =>
        intro r hr m hm; simp only [isConnected.iter]
        apply ih _ _ m hm; intro x hx; by_contra h; simp only [Bool.not_eq_false] at h
        unfold reachStep at h; rw [reachStep_go_testBit] at h
        rcases h with hrx | ⟨i, hi, j, hji, _, _, hxi | hxj⟩
        · rw [hr x hx] at hrx; exact absurd hrx (by decide)
        · omega
        · omega
    have hiter_step : ∀ t r, isConnected.iter (n + 2) g' (t + 1) r =
        reachStep (n + 2) g' (isConnected.iter (n + 2) g' t r) := by
      intro t; induction t with
      | zero => intro r; rfl
      | succ s ih => intro r; simp only [isConnected.iter]; exact ih (reachStep _ _ r)
    have hconn_eq : isConnected.iter n g n 1 = (1 <<< n) - 1 := by
      unfold isConnected at hconn; simp only [Bool.and_eq_true, beq_iff_eq] at hconn; exact hconn.2
    have h_all_n : ∀ k < n, (isConnected.iter (n + 2) g' n 1).testBit k = true := by
      intro k hk; apply hiter_sub n 1 1 (fun _ h => h) k
      rw [hconn_eq, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]; simp [hk]
    have hreach_edge : ∀ r (x y : ℕ), x < n + 2 → y < n + 2 → r.testBit x = true → hasEdge g' x y = true →
        (reachStep (n + 2) g' r).testBit y = true := by
      intro r x y hx hy hrx hxy; unfold reachStep; rw [reachStep_go_testBit]; right
      by_cases hlt : y < x
      · exact ⟨x, hx, y, hlt, hxy, Or.inl hrx, Or.inr rfl⟩
      · have hne : x ≠ y := fun h => by rw [h, hasEdge_irrefl] at hxy; exact absurd hxy (by decide)
        rw [hasEdge_symm] at hxy; exact ⟨y, hy, x, by omega, hxy, Or.inr hrx, Or.inl rfl⟩
    have hreach_keep : ∀ r k, r.testBit k = true → (reachStep (n + 2) g' r).testBit k = true := by
      intro r k hk; unfold reachStep; rw [reachStep_go_testBit]; exact Or.inl hk
    rcases hcross with ⟨u, hu, hun | hun1⟩
    · have h1_n : (isConnected.iter (n + 2) g' (n + 1) 1).testBit n = true := by
        rw [hiter_step]; exact hreach_edge _ u n (by omega) (by omega) (h_all_n u hu) hun
      have h1_lt : ∀ k < n, (isConnected.iter (n + 2) g' (n + 1) 1).testBit k = true := fun k hk => by
        rw [hiter_step]; exact hreach_keep _ k (h_all_n k hk)
      unfold isConnected; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      refine ⟨by omega, ?_⟩
      apply Nat.eq_of_testBit_eq; intro k
      rw [show (1 <<< (n + 2)) = 2 ^ (n + 2) by rw [Nat.shiftLeft_eq, one_mul], Nat.testBit_two_pow_sub_one]
      by_cases hk : k < n + 2
      · simp only [hk, decide_true]; rw [hiter_step]
        by_cases hkn : k < n
        · exact hreach_keep _ k (h1_lt k hkn)
        · by_cases hke : k = n
          · rw [hke]; exact hreach_keep _ n h1_n
          · have hk1 : k = n + 1 := by omega
            rw [hk1]; exact hreach_edge _ n (n + 1) (by omega) (by omega) h1_n hnn1
      · simp only [hk, decide_false]
        exact hiter_lt (n + 2) 1 (fun m hm => by
          by_contra h; simp only [Bool.not_eq_false] at h
          rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h; omega) k (by omega)
    · have h1_n1 : (isConnected.iter (n + 2) g' (n + 1) 1).testBit (n + 1) = true := by
        rw [hiter_step]; exact hreach_edge _ u (n + 1) (by omega) (by omega) (h_all_n u hu) hun1
      have h1_lt : ∀ k < n, (isConnected.iter (n + 2) g' (n + 1) 1).testBit k = true := fun k hk => by
        rw [hiter_step]; exact hreach_keep _ k (h_all_n k hk)
      unfold isConnected; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      refine ⟨by omega, ?_⟩
      apply Nat.eq_of_testBit_eq; intro k
      rw [show (1 <<< (n + 2)) = 2 ^ (n + 2) by rw [Nat.shiftLeft_eq, one_mul], Nat.testBit_two_pow_sub_one]
      by_cases hk : k < n + 2
      · simp only [hk, decide_true]; rw [hiter_step]
        by_cases hkn : k < n
        · exact hreach_keep _ k (h1_lt k hkn)
        · by_cases hke : k = n + 1
          · rw [hke]; exact hreach_keep _ (n + 1) h1_n1
          · have hk0 : k = n := by omega
            rw [hk0]; rw [hasEdge_symm] at hnn1
            exact hreach_edge _ (n + 1) n (by omega) (by omega) h1_n1 hnn1
      · simp only [hk, decide_false]
        exact hiter_lt (n + 2) 1 (fun m hm => by
          by_contra h; simp only [Bool.not_eq_false] at h
          rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h; omega) k (by omega)
  -- Drop unlinked terms on LHS and match filtered `validColoredSet (n + 2)` bijectively!
  let S_lhs := ((subsetColored (attachPairs n)).toFinset.filter (fun p => p.1 ≠ 0)).filter
    (fun p => isLinkedMask (g ||| p.1 ||| (1 <<< pairIdx n (n + 1))) (r ||| p.2 ||| (1 <<< pairIdx n (n + 1))) = true)
  have hglt2 : g < 1 <<< sizeAt (n + 2) := by
    rw [Nat.shiftLeft_eq, one_mul] at hg ⊢
    have : sizeAt n ≤ sizeAt (n + 2) := by unfold sizeAt; interval_cases n <;> decide
    exact lt_of_lt_of_le hg (Nat.pow_le_pow_right (by omega) this)
  have hrlt2 : r < 1 <<< sizeAt (n + 2) := by
    have hrlt := isSubmask_lt hrg hg
    rw [Nat.shiftLeft_eq, one_mul] at hrlt ⊢
    have : sizeAt n ≤ sizeAt (n + 2) := by unfold sizeAt; interval_cases n <;> decide
    exact lt_of_lt_of_le hrlt (Nat.pow_le_pow_right (by omega) this)
  have hor3_lt : ∀ x < 1 <<< sizeAt (n + 2), ∀ y < 1 <<< sizeAt (n + 2),
      x ||| y ||| (1 <<< pairIdx n (n + 1)) < 1 <<< sizeAt (n + 2) := by
    intro x hx y hy; rw [Nat.shiftLeft_eq, one_mul] at hx hy
    rw [show (1 <<< sizeAt (n + 2)) = 2 ^ sizeAt (n + 2) by rw [Nat.shiftLeft_eq, one_mul]]
    apply Nat.lt_pow_two_of_testBit; intro k hk
    rw [Nat.testBit_or, Nat.testBit_or,
      testBit_false_of_lt_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hk)),
      testBit_false_of_lt_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) hk)),
      testBit_one_shl]
    simp [show k ≠ pairIdx n (n + 1) by omega]
  have hsub3 : ∀ p1 p2, isSubmask p2 p1 = true →
      isSubmask (r ||| p2 ||| (1 <<< pairIdx n (n + 1))) (g ||| p1 ||| (1 <<< pairIdx n (n + 1))) = true := by
    intro p1 p2 hp21; rw [isSubmask_iff_testBit]; intro k hk
    rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true] at hk ⊢
    rcases hk with (hrk | hp2k) | hn1
    · exact Or.inl (Or.inl ((isSubmask_iff_testBit r g).mp hrg k hrk))
    · exact Or.inl (Or.inr ((isSubmask_iff_testBit p2 p1).mp hp21 k hp2k))
    · exact Or.inr hn1
  have hlhs_eq : ∑ p ∈ (subsetColored (attachPairs n)).toFinset.filter (fun p => p.1 ≠ 0),
      Y G Δ Q (n + 2) (g ||| p.1 ||| (1 <<< pairIdx n (n + 1))) (r ||| p.2 ||| (1 <<< pairIdx n (n + 1))) =
      ∑ p ∈ S_lhs, Y G Δ Q (n + 2) (g ||| p.1 ||| (1 <<< pairIdx n (n + 1))) (r ||| p.2 ||| (1 <<< pairIdx n (n + 1))) := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun p => isLinkedMask (g ||| p.1 ||| (1 <<< pairIdx n (n + 1))) (r ||| p.2 ||| (1 <<< pairIdx n (n + 1))) = true)]
    have hz : ∑ p ∈ ((subsetColored (attachPairs n)).toFinset.filter (fun p => p.1 ≠ 0)).filter
        (fun p => ¬ isLinkedMask (g ||| p.1 ||| (1 <<< pairIdx n (n + 1))) (r ||| p.2 ||| (1 <<< pairIdx n (n + 1))) = true),
        Y G Δ Q (n + 2) (g ||| p.1 ||| (1 <<< pairIdx n (n + 1))) (r ||| p.2 ||| (1 <<< pairIdx n (n + 1))) = 0 := by
      apply Finset.sum_eq_zero; intro p hp
      rw [Finset.mem_filter, Finset.mem_filter, List.mem_toFinset] at hp
      have hb := hp_bits p hp.1.1
      exact Y_unlinked hQ (by omega) (hor3_lt g hglt2 p.1 hb.1) (hsub3 p.1 p.2 hb.2.1) (Bool.eq_false_iff.mpr hp.2)
    rw [hz, add_zero]
  rw [hlhs_eq]
  let S_rhs := (validColoredSet (n + 2)).filter (fun p =>
    restrictMask n p.1 = g ∧ restrictMask n p.2 = r ∧
    hasEdge p.2 n (n + 1) = true ∧
    (∃ u : Fin n, hasEdge p.1 u.1 n = true ∨ hasEdge p.1 u.1 (n + 1) = true))
  have hrhs_eq : ∑ p ∈ validColoredSet (n + 2),
      (if restrictMask n p.1 = g ∧ restrictMask n p.2 = r ∧
          hasEdge p.2 n (n + 1) = true ∧
          (∃ u : Fin n, hasEdge p.1 u.1 n = true ∨ hasEdge p.1 u.1 (n + 1) = true)
        then (1 : ℝ) else 0) * Y G Δ Q (n + 2) p.1 p.2 =
      ∑ p ∈ S_rhs, Y G Δ Q (n + 2) p.1 p.2 := by
    rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro p _; split_ifs <;> simp
  rw [hrhs_eq]
  refine Finset.sum_bij (fun p _ => (g ||| p.1 ||| (1 <<< pairIdx n (n + 1)), r ||| p.2 ||| (1 <<< pairIdx n (n + 1))))
    ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_filter, List.mem_toFinset] at hp
    rcases hp with ⟨⟨hpm, hpne⟩, hlink⟩
    have hb := hp_bits p hpm
    have hrest_g : restrictMask n (g ||| p.1 ||| (1 <<< pairIdx n (n + 1))) = g := by
      apply Nat.eq_of_testBit_eq; intro k
      unfold restrictMask; rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_or,
        show (1 <<< sizeAt n) = 2 ^ sizeAt n by rw [Nat.shiftLeft_eq, one_mul],
        Nat.testBit_two_pow_sub_one, testBit_one_shl]
      by_cases hk : k < sizeAt n
      · have hp1f : p.1.testBit k = false := by
          by_contra h; simp only [Bool.not_eq_false] at h
          have := (hsz_lt k (hb.2.2 k h)).1; omega
        simp [hk, hp1f, show k ≠ pairIdx n (n + 1) by omega]
      · simp only [hk, decide_false, Bool.and_false]
        symm; apply testBit_false_of_lt_pow; rw [Nat.shiftLeft_eq, one_mul] at hg
        exact lt_of_lt_of_le hg (Nat.pow_le_pow_right (by omega) (by omega))
    have hrest_r : restrictMask n (r ||| p.2 ||| (1 <<< pairIdx n (n + 1))) = r := by
      apply Nat.eq_of_testBit_eq; intro k
      unfold restrictMask; rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_or,
        show (1 <<< sizeAt n) = 2 ^ sizeAt n by rw [Nat.shiftLeft_eq, one_mul],
        Nat.testBit_two_pow_sub_one, testBit_one_shl]
      by_cases hk : k < sizeAt n
      · have hp2f : p.2.testBit k = false := by
          by_contra h; simp only [Bool.not_eq_false] at h
          have hp1t := (isSubmask_iff_testBit p.2 p.1).mp hb.2.1 k h
          have := (hsz_lt k (hb.2.2 k hp1t)).1; omega
        simp [hk, hp2f, show k ≠ pairIdx n (n + 1) by omega]
      · simp only [hk, decide_false, Bool.and_false]
        symm; apply testBit_false_of_lt_pow
        have hrlt := isSubmask_lt hrg hg; rw [Nat.shiftLeft_eq, one_mul] at hrlt
        exact lt_of_lt_of_le hrlt (Nat.pow_le_pow_right (by omega) (by omega))
    have hex_u : ∃ u : Fin n, hasEdge (g ||| p.1 ||| (1 <<< pairIdx n (n + 1))) u.1 n = true ∨
        hasEdge (g ||| p.1 ||| (1 <<< pairIdx n (n + 1))) u.1 (n + 1) = true := by
      have hex_b : ∃ b, p.1.testBit b = true := by
        by_contra hall; push Not at hall
        apply hpne; apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.zero_testBit]; exact Bool.eq_false_iff.mpr (hall k)
      rcases hex_b with ⟨b, hbt⟩
      have hbm := hb.2.2 b hbt
      unfold attachPairs at hbm
      rw [List.mem_append, List.mem_map, List.mem_map] at hbm
      rcases hbm with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · rw [List.mem_range] at hu
        exact ⟨⟨u, hu⟩, Or.inl (by rw [hasEdge_iff_testBit]; exact ⟨by omega, by simp [Nat.testBit_or, hbt]⟩)⟩
      · rw [List.mem_range] at hu
        exact ⟨⟨u, hu⟩, Or.inr (by rw [hasEdge_iff_testBit]; exact ⟨by omega, by simp [Nat.testBit_or, hbt]⟩)⟩
    rw [Finset.mem_filter]
    refine ⟨?_, hrest_g, hrest_r,
      by rw [hasEdge_iff_testBit]; exact ⟨by omega, by simp [Nat.testBit_or]⟩, hex_u⟩
    unfold validColoredSet
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    have hg3 := hor3_lt g hglt2 p.1 hb.1
    have hr3 := hor3_lt r hrlt2 p.2 (isSubmask_lt hb.2.1 hb.1)
    have hrpos : 0 < r ||| p.2 ||| (1 <<< pairIdx n (n + 1)) := by
      by_contra h0
      have hze : r ||| p.2 ||| (1 <<< pairIdx n (n + 1)) = 0 := by omega
      have ht := congrArg (·.testBit (pairIdx n (n + 1))) hze
      simp [Nat.testBit_or] at ht
    refine ⟨⟨hg3, hr3⟩, ?_⟩
    unfold validColored; simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨by omega, by omega⟩, hg3⟩, hrpos⟩, hsub3 p.1 p.2 hb.2.1⟩, hconn_att p hpm hpne⟩, hlink⟩
  · intro p1 h1 p2 h2 heq
    rw [Finset.mem_filter, Finset.mem_filter, List.mem_toFinset] at h1 h2
    have hb1 := hp_bits p1 h1.1.1; have hb2 := hp_bits p2 h2.1.1
    simp only [Prod.mk.injEq] at heq
    apply Prod.ext <;> (apply Nat.eq_of_testBit_eq; intro k)
    · by_cases hk : k ∈ attachPairs n
      · have hsz := hsz_lt k hk
        have hgf : g.testBit k = false := by
          apply testBit_false_of_lt_pow; rw [Nat.shiftLeft_eq, one_mul] at hg
          exact lt_of_lt_of_le hg (Nat.pow_le_pow_right (by omega) hsz.1)
        have ht := congrArg (fun x => x.testBit k) heq.1
        simp only [Nat.testBit_or, hgf, Bool.false_or, testBit_one_shl, hsz.2.2,
          decide_false, Bool.or_false] at ht
        exact ht
      · have hf1 : p1.1.testBit k = false := Bool.eq_false_iff.mpr fun h => hk (hb1.2.2 k h)
        have hf2 : p2.1.testBit k = false := Bool.eq_false_iff.mpr fun h => hk (hb2.2.2 k h)
        rw [hf1, hf2]
    · by_cases hk : k ∈ attachPairs n
      · have hsz := hsz_lt k hk
        have hrf : r.testBit k = false := by
          apply testBit_false_of_lt_pow; have hrlt := isSubmask_lt hrg hg
          rw [Nat.shiftLeft_eq, one_mul] at hrlt
          exact lt_of_lt_of_le hrlt (Nat.pow_le_pow_right (by omega) hsz.1)
        have ht := congrArg (fun x => x.testBit k) heq.2
        simp only [Nat.testBit_or, hrf, Bool.false_or, testBit_one_shl, hsz.2.2,
          decide_false, Bool.or_false] at ht
        exact ht
      · have hf1 : p1.2.testBit k = false := Bool.eq_false_iff.mpr fun h =>
          hk (hb1.2.2 k ((isSubmask_iff_testBit p1.2 p1.1).mp hb1.2.1 k h))
        have hf2 : p2.2.testBit k = false := Bool.eq_false_iff.mpr fun h =>
          hk (hb2.2.2 k ((isSubmask_iff_testBit p2.2 p2.1).mp hb2.2.1 k h))
        rw [hf1, hf2]
  · intro ⟨g', r'⟩ hp
    rw [Finset.mem_filter] at hp
    rcases hp with ⟨hpv, hrg', hrr', hnn1, ⟨u, hu⟩⟩
    unfold validColoredSet at hpv
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hpv
    have hvc' := hpv.2; unfold validColored at hvc'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hvc'
    -- Build the unique `p₀ ∈ subsetColored (attachPairs n)` matching `g', r'` on `attachPairs n`!
    have hnd_ap : (attachPairs n).Nodup := by
      have hdec : ∀ m ∈ ([2, 3, 4] : List ℕ), (attachPairs m).Nodup := by decide
      exact hdec n (by interval_cases n <;> simp)
    obtain ⟨p₀, ⟨hp₀_mem, hp₀_tb⟩, _⟩ := subsetColored_exists_unique hnd_ap
      (fun k => g'.testBit k) (fun k => r'.testBit k)
      (fun k _ hrk => (isSubmask_iff_testBit r' g').mp hvc'.1.1.2 k hrk)
    have hbits0 := hp_bits p₀ hp₀_mem
    have hap_iff : ∀ k, sizeAt n ≤ k → k < sizeAt (n + 2) → k ≠ pairIdx n (n + 1) → k ∈ attachPairs n := by
      intro k hk1 hk2 hkne
      rcases pairEnd_lt_of_lt_sizeAt (by omega : n + 2 ≤ 6) hk2 with ⟨h1, h2, hidx⟩
      unfold attachPairs; rw [List.mem_append, List.mem_map, List.mem_map]
      by_cases h2n : (pairEnd k).2 < n
      · exfalso
        have : pairIdx (pairEnd k).1 (pairEnd k).2 < sizeAt n := pairIdx_lt_sizeAt (by omega) h2n (by omega)
        omega
      · by_cases h2eq : (pairEnd k).2 = n
        · left; refine ⟨(pairEnd k).1, List.mem_range.mpr (by omega), ?_⟩
          rw [← h2eq, hidx]
        · have h2eq1 : (pairEnd k).2 = n + 1 := by omega
          have h1lt : (pairEnd k).1 < n := by
            by_contra hge
            have h1eq : (pairEnd k).1 = n := by omega
            apply hkne; rw [← hidx, h1eq, h2eq1]
          right; refine ⟨(pairEnd k).1, List.mem_range.mpr h1lt, ?_⟩
          rw [← h2eq1, hidx]
    have hg'_eq : g ||| p₀.1 ||| (1 <<< pairIdx n (n + 1)) = g' := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_or, Nat.testBit_or, testBit_one_shl]
      by_cases hk1 : k < sizeAt n
      · have hp1f : p₀.1.testBit k = false := Bool.eq_false_iff.mpr fun h => by
          have := (hsz_lt k (hbits0.2.2 k h)).1; omega
        simp only [hp1f, Bool.or_false, show k ≠ pairIdx n (n + 1) by omega, decide_false]
        rw [← hrg']; unfold restrictMask
        rw [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]; simp [hk1]
      · by_cases hk2 : k < sizeAt (n + 2)
        · have hgf : g.testBit k = false := by
            apply testBit_false_of_lt_pow; rw [Nat.shiftLeft_eq, one_mul] at hg
            exact lt_of_lt_of_le hg (Nat.pow_le_pow_right (by omega) (by omega))
          by_cases hkn : k = pairIdx n (n + 1)
          · subst hkn; simp only [decide_true, Bool.or_true]
            have hrnn := ((hasEdge_iff_testBit r' n (n + 1)).mp hnn1).2
            exact ((isSubmask_iff_testBit r' g').mp hvc'.1.1.2 _ hrnn).symm
          · simp only [hgf, Bool.false_or, hkn, decide_false, Bool.or_false]
            exact (hp₀_tb k (hap_iff k (by omega) hk2 hkn)).1
        · have hgf : g.testBit k = false := by
            apply testBit_false_of_lt_pow; rw [Nat.shiftLeft_eq, one_mul] at hglt2
            exact lt_of_lt_of_le hglt2 (Nat.pow_le_pow_right (by omega) (by omega))
          have hp1f : p₀.1.testBit k = false := by
            apply testBit_false_of_lt_pow; have := hbits0.1; rw [Nat.shiftLeft_eq, one_mul] at this
            exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
          have hg'f : g'.testBit k = false := by
            apply testBit_false_of_lt_pow; have := hpv.1.1; rw [Nat.shiftLeft_eq, one_mul] at this
            exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
          simp [hgf, hp1f, hg'f, show k ≠ pairIdx n (n + 1) by omega]
    have hr'_eq : r ||| p₀.2 ||| (1 <<< pairIdx n (n + 1)) = r' := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_or, Nat.testBit_or, testBit_one_shl]
      by_cases hk1 : k < sizeAt n
      · have hp2f : p₀.2.testBit k = false := Bool.eq_false_iff.mpr fun h => by
          have := (hsz_lt k (hbits0.2.2 k ((isSubmask_iff_testBit p₀.2 p₀.1).mp hbits0.2.1 k h))).1; omega
        simp only [hp2f, Bool.or_false, show k ≠ pairIdx n (n + 1) by omega, decide_false]
        rw [← hrr']; unfold restrictMask
        rw [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]; simp [hk1]
      · by_cases hk2 : k < sizeAt (n + 2)
        · have hrf : r.testBit k = false := by
            apply testBit_false_of_lt_pow; have hrlt := isSubmask_lt hrg hg
            rw [Nat.shiftLeft_eq, one_mul] at hrlt
            exact lt_of_lt_of_le hrlt (Nat.pow_le_pow_right (by omega) (by omega))
          by_cases hkn : k = pairIdx n (n + 1)
          · subst hkn; simp only [decide_true, Bool.or_true]
            exact ((hasEdge_iff_testBit r' n (n + 1)).mp hnn1).2.symm
          · simp only [hrf, Bool.false_or, hkn, decide_false, Bool.or_false]
            exact (hp₀_tb k (hap_iff k (by omega) hk2 hkn)).2
        · have hrf : r.testBit k = false := by
            apply testBit_false_of_lt_pow; rw [Nat.shiftLeft_eq, one_mul] at hrlt2
            exact lt_of_lt_of_le hrlt2 (Nat.pow_le_pow_right (by omega) (by omega))
          have hp2f : p₀.2.testBit k = false := by
            apply testBit_false_of_lt_pow; have := isSubmask_lt hbits0.2.1 hbits0.1
            rw [Nat.shiftLeft_eq, one_mul] at this
            exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
          have hr'f : r'.testBit k = false := by
            apply testBit_false_of_lt_pow; have := hpv.1.2; rw [Nat.shiftLeft_eq, one_mul] at this
            exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
          simp [hrf, hp2f, hr'f, show k ≠ pairIdx n (n + 1) by omega]
    have hp₀_ne : p₀.1 ≠ 0 := by
      intro hz
      rcases hu with hun | hun1
      · have hm : pairIdx u.1 n ∈ attachPairs n := by
          unfold attachPairs; rw [List.mem_append]; left
          exact List.mem_map.mpr ⟨u.1, List.mem_range.mpr u.2, rfl⟩
        have htb := (hp₀_tb _ hm).1
        rw [hz, Nat.zero_testBit] at htb
        have ht := ((hasEdge_iff_testBit g' u.1 n).mp hun).2
        rw [ht] at htb; exact absurd htb (by decide)
      · have hm : pairIdx u.1 (n + 1) ∈ attachPairs n := by
          unfold attachPairs; rw [List.mem_append]; right
          exact List.mem_map.mpr ⟨u.1, List.mem_range.mpr u.2, rfl⟩
        have htb := (hp₀_tb _ hm).1
        rw [hz, Nat.zero_testBit] at htb
        have ht := ((hasEdge_iff_testBit g' u.1 (n + 1)).mp hun1).2
        rw [ht] at htb; exact absurd htb (by decide)
    refine ⟨p₀, ?_, Prod.ext hg'_eq hr'_eq⟩
    rw [Finset.mem_filter, Finset.mem_filter, List.mem_toFinset]
    exact ⟨⟨hp₀_mem, hp₀_ne⟩, by rw [hg'_eq, hr'_eq]; exact hvc'.2⟩

/-! ### Order-Level `D`-Zero Sum and `L/U`-Nonpositivity Sum -/

/-- Order-`n` `D`-identity (`n ∈ {2, 3, 4, 5}`):
the sum over all parent keys `kp` of order `n` and `v < n` of `wD kp v * (Y_degree_residual)` is `0`! -/
theorem degree_sum_zero_order {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hreg : ∀ z : V, G.degree z = Δ) {Q : Finset (Sym2 V)}
    (hQ : IsStrongClique G Q)
    {n lo_n lo_n1 : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5)
    (parentKeys childKeys : List (ℕ × ℕ))
    (hndP : parentKeys.Nodup)
    (hvalidP : ∀ k ∈ parentKeys, validColored n k.1 k.2 = true)
    (hdisjP : ∀ k1 ∈ parentKeys, ∀ k2 ∈ parentKeys,
      (∃ τ : Equiv.Perm (Fin n), actMask (by omega : n ≤ 6) τ k1.1 = k2.1 ∧ actMask (by omega : n ≤ 6) τ k1.2 = k2.2) →
      k1 = k2)
    (hndC : childKeys.Nodup)
    (hpartC :
      (∀ k ∈ childKeys, validColored (n + 1) k.1 k.2 = true) ∧
      (∀ k1 ∈ childKeys, ∀ k2 ∈ childKeys,
        (∃ σ : Equiv.Perm (Fin (n + 1)), actMask (by omega : n + 1 ≤ 6) σ k1.1 = k2.1 ∧ actMask (by omega : n + 1 ≤ 6) σ k1.2 = k2.2) →
        k1 = k2) ∧
      (∀ p ∈ validColoredSet (n + 1),
        ∃ k ∈ childKeys, ∃ σ : Equiv.Perm (Fin (n + 1)), actMask (by omega : n + 1 ≤ 6) σ k.1 = p.1 ∧ actMask (by omega : n + 1 ≤ 6) σ k.2 = p.2))
    (keyPackTree : Tree16 ℕ)
    (hpackP : ∀ idx : Fin parentKeys.length,
      let info := keyPackTree.get4 0 (lo_n + idx.1)
      (info &&& 7) = n ∧ ((info >>> 3) &&& 32767) = (parentKeys.get idx).1 ∧
      ((info >>> 18) &&& 32767) = (parentKeys.get idx).2)
    (hpackP_n : ∀ kp < 729, ((keyPackTree.get4 0 kp) &&& 7) = n → lo_n ≤ kp ∧ kp < lo_n + parentKeys.length)
    (wD : ℕ → ℕ → ℤ) (wDSumTree wDSymTree : Tree16 ℤ)
    (hwDSum : ∀ idx : Fin parentKeys.length,
      wDSumTree.get3 0 (lo_n + idx.1) = ∑ v : Fin n, wD (lo_n + idx.1) v.1)
    (hwDSym : ∀ (idx : Fin parentKeys.length) (v : Fin n),
      wDSymTree.get3 0 ((lo_n + idx.1) * 5 + v.1) =
        ∑ α ∈ Finset.univ.filter (fun α : Equiv.Perm (Fin n) =>
          actMask (by omega : n ≤ 6) α (parentKeys.get idx).1 = (parentKeys.get idx).1 ∧
          actMask (by omega : n ≤ 6) α (parentKeys.get idx).2 = (parentKeys.get idx).2),
          wD (lo_n + idx.1) (α v).1)
    (dWits : ℕ → List ℕ)
    (hdWits : ∀ idx : Fin childKeys.length,
      checkDDelList n keyPackTree (childKeys.get idx).1 (childKeys.get idx).2 0 (dWits (lo_n1 + idx.1)) = true) :
    (∑ idx : Fin parentKeys.length,
      ((wDSumTree.get3 (0 : ℤ) (lo_n + idx.1) : ℤ) : ℝ) * Y G Δ Q n (parentKeys.get idx).1 (parentKeys.get idx).2) =
    ∑ idx : Fin childKeys.length,
      ((evalDChildList n wDSymTree (childKeys.get idx).1 0 (dWits (lo_n1 + idx.1)) : ℝ) /
        (autCount (n + 1) (childKeys.get idx).1 (childKeys.get idx).2 : ℝ)) *
        Y G Δ Q (n + 1) (childKeys.get idx).1 (childKeys.get idx).2 := by
  -- Expand LHS using `hwDSum` and `Y_degree_eq_validColoredSet`
  have hlhs : (∑ idx : Fin parentKeys.length,
      ((wDSumTree.get3 (0 : ℤ) (lo_n + idx.1) : ℤ) : ℝ) * Y G Δ Q n (parentKeys.get idx).1 (parentKeys.get idx).2) =
      ∑ p ∈ validColoredSet (n + 1),
        (∑ idx : Fin parentKeys.length,
          if restrictMask n p.1 = (parentKeys.get idx).1 ∧ restrictMask n p.2 = (parentKeys.get idx).2 then
            ∑ v : Fin n, if hasEdge p.1 v.1 n = true then (wD (lo_n + idx.1) v.1 : ℝ) else 0
          else 0) * Y G Δ Q (n + 1) p.1 p.2 := by
    calc ∑ idx : Fin parentKeys.length,
          ((wDSumTree.get3 (0 : ℤ) (lo_n + idx.1) : ℤ) : ℝ) * Y G Δ Q n (parentKeys.get idx).1 (parentKeys.get idx).2
        = ∑ idx : Fin parentKeys.length, ∑ v : Fin n,
            (wD (lo_n + idx.1) v.1 : ℝ) * Y G Δ Q n (parentKeys.get idx).1 (parentKeys.get idx).2 := by
          apply Finset.sum_congr rfl; intro idx _
          rw [hwDSum idx, Int.cast_sum, Finset.sum_mul]
      _ = ∑ idx : Fin parentKeys.length, ∑ v : Fin n, ∑ p ∈ validColoredSet (n + 1),
            ((wD (lo_n + idx.1) v.1 : ℝ) *
              (if restrictMask n p.1 = (parentKeys.get idx).1 ∧ restrictMask n p.2 = (parentKeys.get idx).2 ∧
                  hasEdge p.1 v.1 n = true then (1 : ℝ) else 0)) * Y G Δ Q (n + 1) p.1 p.2 := by
          apply Finset.sum_congr rfl; intro idx _
          apply Finset.sum_congr rfl; intro v _
          rw [Y_degree_eq_validColoredSet hΔ hreg hQ hn2 hn5 (hvalidP _ (List.get_mem _ _)) v.2, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro p _; ring
      _ = ∑ p ∈ validColoredSet (n + 1),
            (∑ idx : Fin parentKeys.length,
              if restrictMask n p.1 = (parentKeys.get idx).1 ∧ restrictMask n p.2 = (parentKeys.get idx).2 then
                ∑ v : Fin n, if hasEdge p.1 v.1 n = true then (wD (lo_n + idx.1) v.1 : ℝ) else 0
              else 0) * Y G Δ Q (n + 1) p.1 p.2 := by
          trans ∑ idx : Fin parentKeys.length, ∑ p ∈ validColoredSet (n + 1),
            (if restrictMask n p.1 = (parentKeys.get idx).1 ∧ restrictMask n p.2 = (parentKeys.get idx).2 then
              ∑ v : Fin n, if hasEdge p.1 v.1 n = true then (wD (lo_n + idx.1) v.1 : ℝ) else 0
            else 0) * Y G Δ Q (n + 1) p.1 p.2
          · apply Finset.sum_congr rfl; intro idx _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro p _
            rw [← Finset.sum_mul]
            congr 1
            by_cases hcond : restrictMask n p.1 = (parentKeys.get idx).1 ∧ restrictMask n p.2 = (parentKeys.get idx).2
            · simp only [hcond, true_and, ↓reduceIte]
              apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
            · simp only [hcond, ↓reduceIte]
              apply Finset.sum_eq_zero; intro v _
              rw [ite_eq_right_iff.mpr (fun h => absurd ⟨h.1, h.2.1⟩ hcond), mul_zero]
          · rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro p _; rw [Finset.sum_mul]
  rw [hlhs]
  rw [sum_colored_eq_sum_keys (by omega : 2 ≤ n + 1) (by omega : n + 1 ≤ 6) childKeys hndC hpartC
    (fun g r => Y G Δ Q (n + 1) g r) (fun σ g r => Y_actMask (by omega) σ g r)
    (fun g r => ∑ idx : Fin parentKeys.length,
      if restrictMask n g = (parentKeys.get idx).1 ∧ restrictMask n r = (parentKeys.get idx).2 then
        ∑ v : Fin n, if hasEdge g v.1 n = true then (wD (lo_n + idx.1) v.1 : ℝ) else 0
      else 0)]
  rw [list_map_sum_eq_fin_sum]
  apply Finset.sum_congr rfl; intro idx _
  have hvcC := hpartC.1 (childKeys.get idx) (List.get_mem _ _)
  unfold validColored at hvcC; simp only [Bool.and_eq_true] at hvcC
  have hsd := sound_D_child hn2 hn5 parentKeys hvalidP hdisjP hndP keyPackTree hpackP hpackP_n
    wD wDSymTree hwDSym hvcC.1.1.2 (dWits (lo_n1 + idx.1)) (hdWits idx)
  rw [hsd]

/-- Order-`n` `L/U`-inequality (`n ∈ {2, 3, 4}`):
when `L_num / 1000 ≤ σ ≤ U_num / 1000` and `pL, pU : ℕ → ℕ`, the `L/U` self term minus the
`L/U` attachment child sum is `≤ 0`! -/
theorem attach_sum_nonpos_order {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hreg : ∀ z : V, G.degree z = Δ) {Q : Finset (Sym2 V)}
    (hQ : IsStrongClique G Q)
    {n lo_n lo_n2 L_num U_num : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4)
    (hL : (L_num : ℝ) / 1000 ≤ (Q.card : ℝ) / (Δ : ℝ) ^ 2)
    (hU : (Q.card : ℝ) / (Δ : ℝ) ^ 2 ≤ (U_num : ℝ) / 1000)
    (parentKeys childKeys : List (ℕ × ℕ))
    (hndP : parentKeys.Nodup)
    (hvalidP : ∀ k ∈ parentKeys, validColored n k.1 k.2 = true)
    (hdisjP : ∀ k1 ∈ parentKeys, ∀ k2 ∈ parentKeys,
      (∃ τ : Equiv.Perm (Fin n), actMask (by omega : n ≤ 6) τ k1.1 = k2.1 ∧ actMask (by omega : n ≤ 6) τ k1.2 = k2.2) →
      k1 = k2)
    (hndC : childKeys.Nodup)
    (hpartC :
      (∀ k ∈ childKeys, validColored (n + 2) k.1 k.2 = true) ∧
      (∀ k1 ∈ childKeys, ∀ k2 ∈ childKeys,
        (∃ σ : Equiv.Perm (Fin (n + 2)), actMask (by omega : n + 2 ≤ 6) σ k1.1 = k2.1 ∧ actMask (by omega : n + 2 ≤ 6) σ k1.2 = k2.2) →
        k1 = k2) ∧
      (∀ p ∈ validColoredSet (n + 2),
        ∃ k ∈ childKeys, ∃ σ : Equiv.Perm (Fin (n + 2)), actMask (by omega : n + 2 ≤ 6) σ k.1 = p.1 ∧ actMask (by omega : n + 2 ≤ 6) σ k.2 = p.2))
    (keyPackTree : Tree16 ℕ)
    (hpackP : ∀ idx : Fin parentKeys.length,
      let info := keyPackTree.get4 0 (lo_n + idx.1)
      (info &&& 7) = n ∧ ((info >>> 3) &&& 32767) = (parentKeys.get idx).1 ∧
      ((info >>> 18) &&& 32767) = (parentKeys.get idx).2)
    (hpackP_n : ∀ kp < 53, ((keyPackTree.get4 0 kp) &&& 7) = n → lo_n ≤ kp ∧ kp < lo_n + parentKeys.length)
    (pL pU : ℕ → ℕ) (wLUSelfTree wLUAttTree : Tree16 ℤ)
    (hwSelf : ∀ idx : Fin parentKeys.length,
      wLUSelfTree.get2 0 (lo_n + idx.1) =
        (((pL (lo_n + idx.1) : ℤ) * (L_num : ℤ) - (pU (lo_n + idx.1) : ℤ) * (U_num : ℤ)) * 4000))
    (hwAtt : ∀ idx : Fin parentKeys.length,
      wLUAttTree.get2 0 (lo_n + idx.1) =
        2 * (autCount n (parentKeys.get idx).1 (parentKeys.get idx).2 : ℤ) *
          (((pL (lo_n + idx.1) : ℤ) - (pU (lo_n + idx.1) : ℤ)) * 2000000))
    (luWits : ℕ → List ℕ)
    (hluWits : ∀ idx : Fin childKeys.length,
      checkLUDelKey n keyPackTree (childKeys.get idx).1 (childKeys.get idx).2 (luWits (lo_n2 + idx.1)) = true) :
    (∑ idx : Fin parentKeys.length,
      ((wLUSelfTree.get2 (0 : ℤ) (lo_n + idx.1) : ℤ) : ℝ) * Y G Δ Q n (parentKeys.get idx).1 (parentKeys.get idx).2) -
    (∑ idx : Fin childKeys.length,
      ((evalLUChildList wLUAttTree (luWits (lo_n2 + idx.1)) : ℝ) /
        (autCount (n + 2) (childKeys.get idx).1 (childKeys.get idx).2 : ℝ)) *
        Y G Δ Q (n + 2) (childKeys.get idx).1 (childKeys.get idx).2) ≤ 0 := by
  let wLU : ℕ → ℤ := fun kp => ((pL kp : ℤ) - (pU kp : ℤ)) * 2000000
  -- Rewrite child sum via `sum_colored_eq_sum_keys` + `sound_LU_child` + `Y_attach_eq_validColoredSet`
  have hchild_eq : (∑ idx : Fin childKeys.length,
      ((evalLUChildList wLUAttTree (luWits (lo_n2 + idx.1)) : ℝ) /
        (autCount (n + 2) (childKeys.get idx).1 (childKeys.get idx).2 : ℝ)) *
        Y G Δ Q (n + 2) (childKeys.get idx).1 (childKeys.get idx).2) =
      ∑ idx : Fin parentKeys.length,
        (wLU (lo_n + idx.1) : ℝ) * (2 * ((Q.card : ℝ) / (Δ : ℝ) ^ 2) * Y G Δ Q n (parentKeys.get idx).1 (parentKeys.get idx).2) := by
    have h1 : (∑ idx : Fin parentKeys.length,
        (wLU (lo_n + idx.1) : ℝ) * (2 * ((Q.card : ℝ) / (Δ : ℝ) ^ 2) * Y G Δ Q n (parentKeys.get idx).1 (parentKeys.get idx).2)) =
        ∑ p ∈ validColoredSet (n + 2),
          (∑ idx : Fin parentKeys.length,
            if restrictMask n p.1 = (parentKeys.get idx).1 ∧
               restrictMask n p.2 = (parentKeys.get idx).2 ∧
               hasEdge p.2 n (n + 1) = true ∧
               (∃ u : Fin n, hasEdge p.1 u.1 n = true ∨ hasEdge p.1 u.1 (n + 1) = true) then
              (wLU (lo_n + idx.1) : ℝ)
            else 0) * Y G Δ Q (n + 2) p.1 p.2 := by
      calc ∑ idx : Fin parentKeys.length,
            (wLU (lo_n + idx.1) : ℝ) * (2 * ((Q.card : ℝ) / (Δ : ℝ) ^ 2) * Y G Δ Q n (parentKeys.get idx).1 (parentKeys.get idx).2)
          = ∑ idx : Fin parentKeys.length, ∑ p ∈ validColoredSet (n + 2),
              (if restrictMask n p.1 = (parentKeys.get idx).1 ∧
                  restrictMask n p.2 = (parentKeys.get idx).2 ∧
                  hasEdge p.2 n (n + 1) = true ∧
                  (∃ u : Fin n, hasEdge p.1 u.1 n = true ∨ hasEdge p.1 u.1 (n + 1) = true) then
                (wLU (lo_n + idx.1) : ℝ)
              else 0) * Y G Δ Q (n + 2) p.1 p.2 := by
            apply Finset.sum_congr rfl; intro idx _
            rw [Y_attach_eq_validColoredSet hΔ hreg hQ hn2 hn4 (hvalidP _ (List.get_mem _ _)), Finset.mul_sum]
            apply Finset.sum_congr rfl; intro p _; split_ifs <;> ring
        _ = _ := by
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro p _; rw [Finset.sum_mul]
    rw [h1]
    rw [sum_colored_eq_sum_keys (by omega : 2 ≤ n + 2) (by omega : n + 2 ≤ 6) childKeys hndC hpartC
      (fun g r => Y G Δ Q (n + 2) g r) (fun σ g r => Y_actMask (by omega) σ g r)
      (fun g r => ∑ idx : Fin parentKeys.length,
        if restrictMask n g = (parentKeys.get idx).1 ∧
           restrictMask n r = (parentKeys.get idx).2 ∧
           hasEdge r n (n + 1) = true ∧
           (∃ u : Fin n, hasEdge g u.1 n = true ∨ hasEdge g u.1 (n + 1) = true) then
          (wLU (lo_n + idx.1) : ℝ)
        else 0)]
    rw [list_map_sum_eq_fin_sum]
    apply Finset.sum_congr rfl; intro idx _
    have hvcC := hpartC.1 (childKeys.get idx) (List.get_mem _ _)
    unfold validColored at hvcC; simp only [Bool.and_eq_true] at hvcC
    have hslu := sound_LU_child hn2 hn4 parentKeys hvalidP hdisjP hndP keyPackTree hpackP hpackP_n
      wLU wLUAttTree hwAtt hvcC.1.2 hvcC.1.1.2 (luWits (lo_n2 + idx.1)) (hluWits idx)
    rw [hslu]
  rw [hchild_eq, ← Finset.sum_sub_distrib]
  apply Finset.sum_nonpos
  intro idx _
  rw [hwSelf idx]
  dsimp only [wLU]
  set σ : ℝ := (Q.card : ℝ) / (Δ : ℝ) ^ 2
  have hYnn : 0 ≤ Y G Δ Q n (parentKeys.get idx).1 (parentKeys.get idx).2 :=
    Y_nonneg G Δ Q n (parentKeys.get idx).1 (parentKeys.get idx).2
  have h1 : (((((pL (lo_n + idx.1) : ℤ) * (L_num : ℤ) - (pU (lo_n + idx.1) : ℤ) * (U_num : ℤ)) * 4000 : ℤ) : ℝ) *
      Y G Δ Q n (parentKeys.get idx).1 (parentKeys.get idx).2) -
      ((((pL (lo_n + idx.1) : ℤ) - (pU (lo_n + idx.1) : ℤ)) * 2000000 : ℤ) : ℝ) *
      (2 * σ * Y G Δ Q n (parentKeys.get idx).1 (parentKeys.get idx).2) =
      (4000000 : ℝ) * ((pL (lo_n + idx.1) : ℝ) * ((L_num : ℝ) / 1000 - σ) +
        (pU (lo_n + idx.1) : ℝ) * (σ - (U_num : ℝ) / 1000)) *
        Y G Δ Q n (parentKeys.get idx).1 (parentKeys.get idx).2 := by
    push_cast; ring
  rw [h1]
  have hL0 : (L_num : ℝ) / 1000 - σ ≤ 0 := by linarith
  have hU0 : σ - (U_num : ℝ) / 1000 ≤ 0 := by linarith
  have hpL0 : (0 : ℝ) ≤ (pL (lo_n + idx.1) : ℝ) := Nat.cast_nonneg _
  have hpU0 : (0 : ℝ) ≤ (pU (lo_n + idx.1) : ℝ) := Nat.cast_nonneg _
  have hcomb : (pL (lo_n + idx.1) : ℝ) * ((L_num : ℝ) / 1000 - σ) +
      (pU (lo_n + idx.1) : ℝ) * (σ - (U_num : ℝ) / 1000) ≤ 0 := by
    have ha : (pL (lo_n + idx.1) : ℝ) * ((L_num : ℝ) / 1000 - σ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpL0 hL0
    have hb : (pU (lo_n + idx.1) : ℝ) * (σ - (U_num : ℝ) / 1000) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpU0 hU0
    linarith
  have h4 : (4000000 : ℝ) * ((pL (lo_n + idx.1) : ℝ) * ((L_num : ℝ) / 1000 - σ) +
      (pU (lo_n + idx.1) : ℝ) * (σ - (U_num : ℝ) / 1000)) ≤ 0 := by linarith
  exact mul_nonpos_of_nonpos_of_nonneg h4 hYnn

/-! ### Master Section Deduction Theorem (`sound_section_master`) -/

/-- Split `∑ k ∈ Finset.range 23790, f k` into the five order intervals
`[0, 1)`, `[1, 6)`, `[6, 53)`, `[53, 729)`, `[729, 23790)`. -/
lemma sum_range_23790_split (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range 23790, f k =
      (∑ i : Fin 1, f (0 + i.1)) +
      (∑ i : Fin 5, f (1 + i.1)) +
      (∑ i : Fin 47, f (6 + i.1)) +
      (∑ i : Fin 676, f (53 + i.1)) +
      (∑ i : Fin 23061, f (729 + i.1)) := by
  have h1 : ∀ a b : ℕ, ∑ k ∈ Finset.range (a + b), f k =
      (∑ k ∈ Finset.range a, f k) + ∑ i : Fin b, f (a + i.1) := by
    intro a b
    rw [Finset.sum_range_add, Fin.sum_univ_eq_sum_range (fun x => f (a + x))]
  have h23790 : (23790 : ℕ) = 729 + 23061 := rfl
  have h729 : (729 : ℕ) = 53 + 676 := rfl
  have h53 : (53 : ℕ) = 6 + 47 := rfl
  have h6 : (6 : ℕ) = 1 + 5 := rfl
  have h1' : (1 : ℕ) = 0 + 1 := rfl
  rw [h23790, h1, h729, h1, h53, h1, h6, h1, h1', h1]
  simp only [Finset.sum_range_zero, zero_add]

/-- **Master Section Deduction Theorem**:
Combines the 5 order sums (moments, `D`-identities, `L/U`-inequalities, `S`-PSD transpose,
and key-level residual nonnegativity + 4 defect margins) into
`((unit : ℝ) / (marginDenom : ℝ)) * deltaQ Δ Q ≤ evalPolyWeights G Δ Q pw`. -/
theorem sound_section_master {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hreg : ∀ z : V, G.degree z = Δ) {Q : Finset (Sym2 V)}
    (hQ : IsStrongClique G Q) (hpos : 0 < Q.card)
    (keyPackTree : Tree16 ℕ)
    (unit marginDenom : ℤ) (hunit : 0 < unit) (hmd : 0 < marginDenom)
    (pw : PolyWeights)
    (momTerm dParent dChild luParent luChild sTerm : ℕ → ℤ)
    (Y_key : ℕ → ℝ)
    (hY_def : ∀ k, Y_key k =
      let info := keyPackTree.get4 0 k
      Y G Δ Q (info &&& 7) ((info >>> 3) &&& 32767) ((info >>> 18) &&& 32767))
    (hdef_keys :
      (keyPackTree.get4 0 1 &&& 7 = 3 ∧ ((keyPackTree.get4 0 1 >>> 3) &&& 32767) = 3 ∧ ((keyPackTree.get4 0 1 >>> 18) &&& 32767) = 2) ∧
      (keyPackTree.get4 0 3 &&& 7 = 3 ∧ ((keyPackTree.get4 0 3 >>> 3) &&& 32767) = 7 ∧ ((keyPackTree.get4 0 3 >>> 18) &&& 32767) = 4) ∧
      (keyPackTree.get4 0 4 &&& 7 = 3 ∧ ((keyPackTree.get4 0 4 >>> 3) &&& 32767) = 7 ∧ ((keyPackTree.get4 0 4 >>> 18) &&& 32767) = 6) ∧
      (keyPackTree.get4 0 5 &&& 7 = 3 ∧ ((keyPackTree.get4 0 5 >>> 3) &&& 32767) = 7 ∧ ((keyPackTree.get4 0 5 >>> 18) &&& 32767) = 7))
    (haut_pos : ∀ k < 23790, 0 < (keyPackTree.get4 0 k >>> 33))
    (hMom : evalPolyWeights G Δ Q pw =
      ∑ k ∈ Finset.range 23790,
        ((momTerm k : ℝ) / ((keyPackTree.get4 0 k >>> 33 : ℕ) : ℝ)) * Y_key k)
    (hD_zero :
      (∑ k ∈ Finset.range 23790,
        (((dChild k : ℝ) / ((keyPackTree.get4 0 k >>> 33 : ℕ) : ℝ)) - (dParent k : ℝ)) * Y_key k) = 0)
    (hLU_nonpos :
      (∑ k ∈ Finset.range 23790,
        ((luParent k : ℝ) - ((luChild k : ℝ) / ((keyPackTree.get4 0 k >>> 33 : ℕ) : ℝ))) * Y_key k) ≤ 0)
    (hS_nonneg :
      0 ≤ ∑ k ∈ Finset.range 23790, (sTerm k : ℝ) * Y_key k)
    (hKeyNonneg : ∀ k < 23790,
      0 ≤ momTerm k + ((keyPackTree.get4 0 k >>> 33 : ℕ) : ℤ) * (luParent k - dParent k - sTerm k) +
          dChild k - luChild k)
    (hDefMargin : ∀ k ∈ ({1, 3, 4, 5} : Finset ℕ),
      ((keyPackTree.get4 0 k >>> 33 : ℕ) : ℤ) * unit ≤
        (momTerm k + ((keyPackTree.get4 0 k >>> 33 : ℕ) : ℤ) * (luParent k - dParent k - sTerm k) +
          dChild k - luChild k) * marginDenom) :
    ((unit : ℝ) / (marginDenom : ℝ)) * deltaQ Δ Q ≤ evalPolyWeights G Δ Q pw := by
  let scaledVal : ℕ → ℤ := fun k =>
    momTerm k + ((keyPackTree.get4 0 k >>> 33 : ℕ) : ℤ) * (luParent k - dParent k - sTerm k) +
      dChild k - luChild k
  have hcomb_eq :
      ∑ k ∈ Finset.range 23790,
        ((scaledVal k : ℝ) / ((keyPackTree.get4 0 k >>> 33 : ℕ) : ℝ)) * Y_key k =
      (∑ k ∈ Finset.range 23790,
        ((momTerm k : ℝ) / ((keyPackTree.get4 0 k >>> 33 : ℕ) : ℝ)) * Y_key k) +
      (∑ k ∈ Finset.range 23790,
        (((dChild k : ℝ) / ((keyPackTree.get4 0 k >>> 33 : ℕ) : ℝ)) - (dParent k : ℝ)) * Y_key k) +
      (∑ k ∈ Finset.range 23790,
        ((luParent k : ℝ) - ((luChild k : ℝ) / ((keyPackTree.get4 0 k >>> 33 : ℕ) : ℝ))) * Y_key k) -
      (∑ k ∈ Finset.range 23790, (sTerm k : ℝ) * Y_key k) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k hk
    have hklt : k < 23790 := Finset.mem_range.mp hk
    set a : ℕ := keyPackTree.get4 0 k >>> 33
    have ha : (a : ℝ) ≠ 0 := by
      have := haut_pos k hklt; positivity
    dsimp only [scaledVal]
    change (((momTerm k + (a : ℤ) * (luParent k - dParent k - sTerm k) + dChild k - luChild k : ℤ) : ℝ) / (a : ℝ)) * Y_key k = _
    push_cast
    field_simp
    ring
  have hge := sum_scaledVal_ge_defect hΔ hreg hQ.1 hpos unit marginDenom hunit hmd keyPackTree
    scaledVal hdef_keys haut_pos hKeyNonneg hDefMargin
  dsimp only at hge
  have hY_eq : ∑ k ∈ Finset.range 23790,
        ((scaledVal k : ℝ) / ((keyPackTree.get4 0 k >>> 33 : ℕ) : ℝ)) *
          Y G Δ Q (keyPackTree.get4 0 k &&& 7)
            ((keyPackTree.get4 0 k >>> 3) &&& 32767)
            ((keyPackTree.get4 0 k >>> 18) &&& 32767) =
      ∑ k ∈ Finset.range 23790,
        ((scaledVal k : ℝ) / ((keyPackTree.get4 0 k >>> 33 : ℕ) : ℝ)) * Y_key k := by
    apply Finset.sum_congr rfl; intro k _; rw [hY_def k]
  rw [hY_eq, hcomb_eq, ← hMom, hD_zero] at hge
  linarith

end ErdosNesetril


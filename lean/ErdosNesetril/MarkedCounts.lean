module

public import ErdosNesetril.RegularCompletion
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

@[expose] public section

/-!
# Section 5.1–5.2: Marked Induced-Map Counts `X(P; i, j)` and Exact Identities

Formalizes all mathematical identities for the two-mark weighted counts `X(P; i, j)`
in a `Δ`-regular finite simple graph `G` with a strong clique `Q` and nonnegative
edge weights `w` supported on `Q` (`Z = ∑ e ∈ Q, w e ^ 2 > 0`):
* Bitmask pattern primitives matching `scripts/induced_c5/verify.py` bit-for-bit.
* `X_nonneg`, `X_le_one`, `X_swap`, `X_perm`, `X_unlinked`.
* `X_degree` (`eq:xdegree`), `X_diff` (`eq:xdiff`), `X_square` (`eq:xsquare`).
* `X_objective` (`eq:objective`) and `X_pentagon` (`X(5, 236, 3, 2) = η(w)`).
-/

namespace ErdosNesetril

/-! ### Bitmask Graph & Marked Pattern Primitives -/

/-- Index of unordered pair `{i, j}` (`i ≠ j`) in colexicographic order `j*(j-1)/2 + i` (`i < j`). -/
def pairIdx (i j : ℕ) : ℕ :=
  if i < j then j * (j - 1) / 2 + i else i * (i - 1) / 2 + j

/-- Bitmask for unordered pair `{i, j}` (`0` if `i = j`). -/
def pairBit (i j : ℕ) : ℕ :=
  if i == j then 0 else 1 <<< pairIdx i j

/-- Number of pairs on `n` vertices: `n * (n - 1) / 2`. -/
def sizeAt (n : ℕ) : ℕ := n * (n - 1) / 2

/-- Endpoints `(a, b)` with `a < b` of pair index `e < 15`. -/
def pairEnd : ℕ → ℕ × ℕ
  | 0  => (0, 1)
  | 1  => (0, 2)
  | 2  => (1, 2)
  | 3  => (0, 3)
  | 4  => (1, 3)
  | 5  => (2, 3)
  | 6  => (0, 4)
  | 7  => (1, 4)
  | 8  => (2, 4)
  | 9  => (3, 4)
  | 10 => (0, 5)
  | 11 => (1, 5)
  | 12 => (2, 5)
  | 13 => (3, 5)
  | 14 => (4, 5)
  | _  => (0, 1)

/-- Adjacency bit of vertices `i, j` in bitmask `g`. -/
def hasEdge (g i j : ℕ) : Bool :=
  i != j && (((g >>> pairIdx i j) &&& 1) == 1)

/-- Whether marked edges `e` and `f` are linked in bitmask `g`. -/
def isJoined (g e f : ℕ) : Bool :=
  let (a, b) := pairEnd e
  let (c, d) := pairEnd f
  hasEdge g a c || hasEdge g a d || hasEdge g b c || hasEdge g b d

/-- One BFS step expanding bitmask `reach` along edges of `g` on `n` vertices. -/
def reachStep (n g reach : ℕ) : ℕ :=
  let rec go (i acc : ℕ) : ℕ :=
    match i with
    | 0 => acc
    | i' + 1 =>
      let rec inner (j acc2 : ℕ) : ℕ :=
        match j with
        | 0 => acc2
        | j' + 1 =>
          let acc3 :=
            if hasEdge g i' j' && ((((reach >>> i') &&& 1) == 1) || (((reach >>> j') &&& 1) == 1))
            then acc2 ||| (1 <<< i') ||| (1 <<< j')
            else acc2
          inner j' acc3
      go i' (inner i' acc)
  go n reach

/-- Connectedness of bitmask graph `g` on `n` vertices (`0` reaches all `0..n-1`). -/
def isConnected (n g : ℕ) : Bool :=
  let rec iter (steps reach : ℕ) : ℕ :=
    match steps with
    | 0 => reach
    | s + 1 => iter s (reachStep n g reach)
  n ≥ 1 && iter n 1 == (1 <<< n) - 1

/-- Full validity predicate for a marked pattern `(n, g, e, f)`. -/
def validMarked (n g e f : ℕ) : Bool :=
  2 ≤ n && n ≤ 6 &&
  g < (1 <<< sizeAt n) &&
  e < sizeAt n && f < sizeAt n &&
  (((g >>> e) &&& 1) == 1) && (((g >>> f) &&& 1) == 1) &&
  isConnected n g

/-- Compact 26-bit encoding of `(n, g, e, f)` for kernel checks. -/
def encodePat (n g e f : ℕ) : ℕ :=
  n ||| (g <<< 3) ||| (e <<< 18) ||| (f <<< 22)

/-- Extract `i`-th image (`3` bits each) of a packed permutation `perm`. -/
def pAt (perm i : ℕ) : ℕ := (perm >>> (3 * i)) &&& 7

/-- Bitmask of images `{pAt perm 0, ..., pAt perm (n - 1)}`. -/
def permMask (n perm : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | k + 1 => permMask k perm ||| (1 <<< pAt perm k)

/-- Check that `perm` encodes a bijection on `{0, ..., n - 1}` (`n ≤ 6`). -/
def isValidPerm (n perm : ℕ) : Bool :=
  permMask n perm == (1 <<< n) - 1 &&
  let rec chk (k : ℕ) : Bool :=
    match k with
    | 0 => true
    | j + 1 => pAt perm j < n && chk j
  chk n

/-- Image of pair index `e` under permutation `perm`. -/
def relabelPair (perm e : ℕ) : ℕ :=
  let (a, b) := pairEnd e
  pairIdx (pAt perm a) (pAt perm b)

/-- Image of bitmask `g` on `n` vertices under `perm`. -/
def relabelMask (n perm g : ℕ) : ℕ :=
  let rec go (b acc : ℕ) : ℕ :=
    match b with
    | 0 => acc
    | b' + 1 =>
      let acc' := if ((g >>> b') &&& 1) == 1 then acc ||| (1 <<< relabelPair perm b') else acc
      go b' acc'
  go (sizeAt n) 0

/-- Canonicalize mark order `(min e' f', max e' f')` after applying `perm` to `(n, g, e, f)`. -/
def applyPermPat (n perm g e f : ℕ) : ℕ :=
  let g' := relabelMask n perm g
  let e' := relabelPair perm e
  let f' := relabelPair perm f
  let lo := if e' ≤ f' then e' else f'
  let hi := if e' ≤ f' then f' else e'
  encodePat n g' lo hi

/-- Vertex lifting for `S`-record gluing: keep `[0, k)`, shift `[k, k+m)` by `+m`. -/
def liftVert (k m x : ℕ) : ℕ := if x < k then x else x + m

/-- Pair lifting for `S`-record gluing. -/
def liftPair (k m e : ℕ) : ℕ :=
  let (a, b) := pairEnd e
  pairIdx (liftVert k m a) (liftVert k m b)

/-- Bitmask lifting for `S`-record gluing on `k + m` vertices. -/
def liftMask (k m g : ℕ) : ℕ :=
  let rec go (b acc : ℕ) : ℕ :=
    match b with
    | 0 => acc
    | b' + 1 =>
      let acc' := if ((g >>> b') &&& 1) == 1 then acc ||| (1 <<< liftPair k m b') else acc
      go b' acc'
  go (sizeAt (k + m)) 0

/-- List of all `2^(m*m)` cross-edge masks between `[k, k+m)` and `[k+m, k+2*m)`. -/
def crossPairs (k m : ℕ) : List ℕ :=
  (List.range m).flatMap fun di =>
    (List.range m).map fun dj =>
      pairIdx (k + di) (k + m + dj)

def subsetMasks : List ℕ → List ℕ
  | [] => [0]
  | b :: bs =>
    let rest := subsetMasks bs
    rest ++ rest.map (fun x => x ||| (1 <<< b))

def crossMasks (k m : ℕ) : List ℕ := subsetMasks (crossPairs k m)

/-! ### Elementary Arithmetic & Bitmask Lemmas -/

lemma pairIdx_comm (i j : ℕ) : pairIdx i j = pairIdx j i := by
  unfold pairIdx
  split_ifs with h1 h2
  · omega
  · rfl
  · rfl
  · have : i = j := by omega
    subst this; rfl

lemma hasEdge_symm (g i j : ℕ) : hasEdge g i j = hasEdge g j i := by
  unfold hasEdge
  rw [pairIdx_comm]
  by_cases h : i = j
  · subst h; simp
  · have h1 : (i != j) = true := bne_iff_ne.mpr h
    have h2 : (j != i) = true := bne_iff_ne.mpr (Ne.symm h)
    rw [h1, h2]

lemma hasEdge_irrefl (g i : ℕ) : hasEdge g i i = false := by
  simp [hasEdge]

lemma pairEnd_lt (e : ℕ) (he : e < 15) :
    (pairEnd e).1 < (pairEnd e).2 ∧ (pairEnd e).2 < 6 ∧ pairIdx (pairEnd e).1 (pairEnd e).2 = e := by
  interval_cases e <;> decide

lemma pairEnd_lt_of_lt_sizeAt {n e : ℕ} (hn : n ≤ 6) (he : e < sizeAt n) :
    (pairEnd e).1 < (pairEnd e).2 ∧ (pairEnd e).2 < n ∧ pairIdx (pairEnd e).1 (pairEnd e).2 = e := by
  have hdec : ∀ n < 7, ∀ e < sizeAt n,
      (pairEnd e).1 < (pairEnd e).2 ∧ (pairEnd e).2 < n ∧ pairIdx (pairEnd e).1 (pairEnd e).2 = e := by
    decide
  exact hdec n (by omega) e he

lemma pairIdx_lt_sizeAt {n i j : ℕ} (hi : i < n) (hj : j < n) (hne : i ≠ j) :
    pairIdx i j < sizeAt n := by
  unfold pairIdx sizeAt
  split_ifs with h
  · have h2 : j * (j - 1) + 2 * j = (j + 1) * j := by
      cases j with | zero => omega | succ m => simp only [Nat.add_sub_cancel]; ring
    have h4 : (j + 1) * j ≤ n * (n - 1) := Nat.mul_le_mul (by omega) (by omega)
    have h5 : (j + 1) * j / 2 ≤ n * (n - 1) / 2 := Nat.div_le_div_right h4
    omega
  · have h2 : i * (i - 1) + 2 * i = (i + 1) * i := by
      cases i with | zero => omega | succ m => simp only [Nat.add_sub_cancel]; ring
    have h4 : (i + 1) * i ≤ n * (n - 1) := Nat.mul_le_mul (by omega) (by omega)
    have h5 : (i + 1) * i / 2 ≤ n * (n - 1) / 2 := Nat.div_le_div_right h4
    omega

lemma pairEnd_pairIdx {i j : ℕ} (hi : i < 6) (hj : j < 6) (hne : i ≠ j) :
    pairEnd (pairIdx i j) = if i < j then (i, j) else (j, i) := by
  interval_cases i <;> interval_cases j <;> (try contradiction) <;> decide

lemma pairIdx_injective_unordered {a b c d : ℕ}
    (ha : a < 6) (hb : b < 6) (hc : c < 6) (hd : d < 6) (hab : a ≠ b) (hcd : c ≠ d)
    (heq : pairIdx a b = pairIdx c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h1 := pairEnd_pairIdx ha hb hab
  have h2 := pairEnd_pairIdx hc hd hcd
  rw [heq] at h1
  rw [h1] at h2
  split_ifs at h2 with hlt1 hlt2 <;> simp only [Prod.mk.injEq] at h2 <;> tauto

lemma nat_testBit_eq_shr_and (x k : ℕ) :
    x.testBit k = (((x >>> k) &&& 1) == 1) := by
  simp [Nat.testBit, Nat.and_one_is_mod]

lemma hasEdge_iff_testBit (g i j : ℕ) :
    hasEdge g i j = true ↔ i ≠ j ∧ g.testBit (pairIdx i j) = true := by
  unfold hasEdge
  rw [← nat_testBit_eq_shr_and]
  simp

lemma pairIdx_ge_sizeAt_of_right {n i : ℕ} (hi : i < n) :
    pairIdx i n = sizeAt n + i := by
  unfold pairIdx sizeAt
  simp only [hi, ↓reduceIte]

lemma testBit_one_shiftLeft_eq (m k : ℕ) : (1 <<< m).testBit k = true ↔ m = k := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]; simp

lemma testBit_one_shiftLeft_ne {a b : ℕ} (h : b ≠ a) : (1 <<< a).testBit b = false := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]; simp [Ne.symm h]

lemma testBit_false_of_lt_pow {a k : ℕ} (h : a < 2 ^ k) : a.testBit k = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]; rfl

lemma sizeAt_mono {a b : ℕ} (h : a ≤ b) : sizeAt a ≤ sizeAt b := by
  unfold sizeAt; exact Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

/-! ### Permutation Validity and Bijection Lemmas -/

lemma permMask_testBit (n perm k : ℕ) :
    (permMask n perm).testBit k = true ↔ ∃ i < n, pAt perm i = k := by
  induction n with
  | zero => simp [permMask]
  | succ m ih =>
    simp only [permMask, Nat.testBit_or, Bool.or_eq_true, ih, testBit_one_shiftLeft_eq]
    constructor
    · rintro (⟨i, hi, rfl⟩ | hEq)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨m, by omega, hEq⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases h : i < m
      · exact Or.inl ⟨i, h, rfl⟩
      · have : i = m := by omega
        subst this
        exact Or.inr rfl

lemma isValidPerm_lt {n perm : ℕ} (hv : isValidPerm n perm = true) :
    ∀ i < n, pAt perm i < n := by
  unfold isValidPerm at hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  have hchk : ∀ m, (isValidPerm.chk n perm m = true ↔ ∀ i < m, pAt perm i < n) := by
    intro m
    induction m with
    | zero => simp [isValidPerm.chk]
    | succ k ih =>
      simp only [isValidPerm.chk, Bool.and_eq_true, decide_eq_true_eq, ih]
      constructor
      · intro ⟨hk, hrest⟩ i hi
        by_cases h : i < k
        · exact hrest i h
        · have : i = k := by omega
          subst this; exact hk
      · intro hall
        exact ⟨hall k (by omega), fun i hi => hall i (by omega)⟩
  exact (hchk n).mp hv.2

lemma isValidPerm_surj {n perm : ℕ} (hv : isValidPerm n perm = true) :
    ∀ k < n, ∃ i < n, pAt perm i = k := by
  unfold isValidPerm at hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  intro k hk
  rw [← permMask_testBit, hv.1, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hk

/-- Bijection `Fin n ≃ Fin n` associated to a valid packed permutation `perm`. -/
noncomputable def permEquiv (n perm : ℕ) (hv : isValidPerm n perm = true) : Fin n ≃ Fin n :=
  Equiv.ofBijective
    (fun i : Fin n => ⟨pAt perm i.1, isValidPerm_lt hv i.1 i.2⟩)
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨fun k => by
      rcases isValidPerm_surj hv k.1 k.2 with ⟨i, hi, heq⟩
      exact ⟨⟨i, hi⟩, Fin.ext heq⟩, rfl⟩)

lemma permEquiv_apply (n perm : ℕ) (hv : isValidPerm n perm = true) (i : Fin n) :
    (permEquiv n perm hv i).1 = pAt perm i.1 := rfl

lemma permEquiv_inj {n perm : ℕ} (hv : isValidPerm n perm = true) {i j : ℕ}
    (hi : i < n) (hj : j < n) (heq : pAt perm i = pAt perm j) : i = j := by
  have h := (permEquiv n perm hv).injective (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) (Fin.ext heq)
  exact congrArg Fin.val h

lemma relabelMask_go_testBit (perm g : ℕ) (m acc k : ℕ) :
    (relabelMask.go perm g m acc).testBit k = true ↔
      acc.testBit k = true ∨ ∃ b < m, g.testBit b = true ∧ relabelPair perm b = k := by
  induction m generalizing acc with
  | zero => simp [relabelMask.go]
  | succ b' ih =>
    simp only [relabelMask.go, ih, ← nat_testBit_eq_shr_and]
    split_ifs with hb
    · simp only [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft_eq]
      constructor
      · rintro ((hacc | hEq) | ⟨b, hlt, hgb, hrb⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨b', by omega, hb, hEq⟩
        · exact Or.inr ⟨b, by omega, hgb, hrb⟩
      · rintro (hacc | ⟨b, hlt, hgb, hrb⟩)
        · exact Or.inl (Or.inl hacc)
        · by_cases h : b < b'
          · exact Or.inr ⟨b, h, hgb, hrb⟩
          · have : b = b' := by omega
            subst this
            exact Or.inl (Or.inr hrb)
    · constructor
      · rintro (hacc | ⟨b, hlt, hgb, hrb⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨b, by omega, hgb, hrb⟩
      · rintro (hacc | ⟨b, hlt, hgb, hrb⟩)
        · exact Or.inl hacc
        · by_cases h : b < b'
          · exact Or.inr ⟨b, h, hgb, hrb⟩
          · have : b = b' := by omega
            subst this
            exact absurd hgb hb

lemma relabelMask_hasEdge {n perm g : ℕ} (hn : n ≤ 6) (hv : isValidPerm n perm = true)
    (i j : Fin n) :
    hasEdge (relabelMask n perm g) (pAt perm i.1) (pAt perm j.1) = hasEdge g i.1 j.1 := by
  apply Bool.eq_iff_iff.mpr
  rw [hasEdge_iff_testBit, hasEdge_iff_testBit]
  unfold relabelMask
  rw [relabelMask_go_testBit]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨hne, b, hb, hgb, hrb⟩
    have hij : i.1 ≠ j.1 := fun h => hne (by rw [h])
    refine ⟨hij, ?_⟩
    rcases pairEnd_lt_of_lt_sizeAt hn hb with ⟨hab, hbn, hidxb⟩
    unfold relabelPair at hrb
    have hpa : pAt perm (pairEnd b).1 < 6 := by have := isValidPerm_lt hv (pairEnd b).1 (by omega); omega
    have hpb : pAt perm (pairEnd b).2 < 6 := by have := isValidPerm_lt hv (pairEnd b).2 hbn; omega
    have hpi : pAt perm i.1 < 6 := by have := isValidPerm_lt hv i.1 i.2; omega
    have hpj : pAt perm j.1 < 6 := by have := isValidPerm_lt hv j.1 j.2; omega
    have hpab : pAt perm (pairEnd b).1 ≠ pAt perm (pairEnd b).2 :=
      fun heq => by have := permEquiv_inj hv (by omega) hbn heq; omega
    rcases pairIdx_injective_unordered hpa hpb hpi hpj hpab hne hrb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha : (pairEnd b).1 = i.1 := permEquiv_inj hv (by omega) i.2 h1
      have hc : (pairEnd b).2 = j.1 := permEquiv_inj hv hbn j.2 h2
      rw [← ha, ← hc, hidxb]; exact hgb
    · have ha : (pairEnd b).1 = j.1 := permEquiv_inj hv (by omega) j.2 h1
      have hc : (pairEnd b).2 = i.1 := permEquiv_inj hv hbn i.2 h2
      rw [pairIdx_comm, ← ha, ← hc, hidxb]; exact hgb
  · rintro ⟨hne, hgb⟩
    have hpne : pAt perm i.1 ≠ pAt perm j.1 :=
      fun heq => hne (permEquiv_inj hv i.2 j.2 heq)
    refine ⟨hpne, pairIdx i.1 j.1, pairIdx_lt_sizeAt i.2 j.2 hne, hgb, ?_⟩
    unfold relabelPair
    rw [pairEnd_pairIdx (by omega) (by omega) hne]
    split_ifs
    · rfl
    · exact pairIdx_comm _ _

lemma relabelMask_lt {n perm g : ℕ} (hn : n ≤ 6) (hv : isValidPerm n perm = true) :
    relabelMask n perm g < 1 <<< sizeAt n := by
  rw [Nat.shiftLeft_eq, one_mul]
  apply Nat.lt_pow_two_of_testBit
  intro k hk
  by_contra h
  simp only [Bool.not_eq_false] at h
  unfold relabelMask at h
  rw [relabelMask_go_testBit] at h
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at h
  rcases h with ⟨b, hb, _, hrb⟩
  rcases pairEnd_lt_of_lt_sizeAt hn hb with ⟨hab, hbn, _⟩
  have h1 := isValidPerm_lt hv (pairEnd b).1 (by omega)
  have h2 := isValidPerm_lt hv (pairEnd b).2 hbn
  have hne : pAt perm (pairEnd b).1 ≠ pAt perm (pairEnd b).2 :=
    fun heq => by have := permEquiv_inj hv (by omega) hbn heq; omega
  have hlt : relabelPair perm b < sizeAt n := pairIdx_lt_sizeAt h1 h2 hne
  omega

lemma relabelPair_lt {n perm e : ℕ} (hn : n ≤ 6) (hv : isValidPerm n perm = true)
    (he : e < sizeAt n) : relabelPair perm e < sizeAt n := by
  rcases pairEnd_lt_of_lt_sizeAt hn he with ⟨hab, hbn, _⟩
  have h1 := isValidPerm_lt hv (pairEnd e).1 (by omega)
  have h2 := isValidPerm_lt hv (pairEnd e).2 hbn
  have hne : pAt perm (pairEnd e).1 ≠ pAt perm (pairEnd e).2 :=
    fun heq => by have := permEquiv_inj hv (by omega) hbn heq; omega
  exact pairIdx_lt_sizeAt h1 h2 hne

/-! ### Connectedness & Spanning Order Lemmas -/

lemma reachStep_inner_testBit (g reach i : ℕ) (j acc k : ℕ) :
    (reachStep.go.inner g reach i j acc).testBit k = true ↔
      acc.testBit k = true ∨
      ∃ j' < j, hasEdge g i j' = true ∧
        (reach.testBit i = true ∨ reach.testBit j' = true) ∧ (k = i ∨ k = j') := by
  induction j generalizing acc with
  | zero => simp [reachStep.go.inner]
  | succ j' ih =>
    simp only [reachStep.go.inner, ih]
    simp only [← nat_testBit_eq_shr_and]
    split_ifs with hc
    · simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
      simp only [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft_eq]
      constructor
      · rintro (((hacc | h1) | h2) | ⟨x, hx, he, hr, hkx⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨j', by omega, hc.1, hc.2, Or.inl h1.symm⟩
        · exact Or.inr ⟨j', by omega, hc.1, hc.2, Or.inr h2.symm⟩
        · exact Or.inr ⟨x, by omega, he, hr, hkx⟩
      · rintro (hacc | ⟨x, hx, he, hr, hkx⟩)
        · exact Or.inl (Or.inl (Or.inl hacc))
        · by_cases h : x < j'
          · exact Or.inr ⟨x, h, he, hr, hkx⟩
          · have : x = j' := by omega
            subst this
            rcases hkx with rfl | rfl
            · exact Or.inl (Or.inl (Or.inr rfl))
            · exact Or.inl (Or.inr rfl)
    · constructor
      · rintro (hacc | ⟨x, hx, he, hr, hkx⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨x, by omega, he, hr, hkx⟩
      · rintro (hacc | ⟨x, hx, he, hr, hkx⟩)
        · exact Or.inl hacc
        · by_cases h : x < j'
          · exact Or.inr ⟨x, h, he, hr, hkx⟩
          · have : x = j' := by omega
            subst this
            exfalso; apply hc
            simp only [Bool.and_eq_true, Bool.or_eq_true]
            exact ⟨he, hr⟩

lemma reachStep_go_testBit (g reach : ℕ) (m acc k : ℕ) :
    (reachStep.go g reach m acc).testBit k = true ↔
      acc.testBit k = true ∨
      ∃ i < m, ∃ j < i, hasEdge g i j = true ∧
        (reach.testBit i = true ∨ reach.testBit j = true) ∧ (k = i ∨ k = j) := by
  induction m generalizing acc with
  | zero => simp [reachStep.go]
  | succ i' ih =>
    simp only [reachStep.go, ih, reachStep_inner_testBit]
    constructor
    · rintro ((hacc | ⟨j, hj, he, hr, hk⟩) | ⟨i, hi, j, hji, he, hr, hk⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨i', by omega, j, hj, he, hr, hk⟩
      · exact Or.inr ⟨i, by omega, j, hji, he, hr, hk⟩
    · rintro (hacc | ⟨i, hi, j, hji, he, hr, hk⟩)
      · exact Or.inl (Or.inl hacc)
      · by_cases h : i < i'
        · exact Or.inr ⟨i, h, j, hji, he, hr, hk⟩
        · have : i = i' := by omega
          subst this
          exact Or.inl (Or.inr ⟨j, hji, he, hr, hk⟩)

/-- Every proper nonempty subset of `Fin n` has a crossing edge in `g` when `isConnected n g = true`. -/
lemma isConnected_has_cut_edge {n g : ℕ} (hconn : isConnected n g = true)
    (S : Finset (Fin n)) (hne : S.Nonempty) (hproper : S ≠ Finset.univ) :
    ∃ u ∈ S, ∃ v : Fin n, v ∉ S ∧ hasEdge g u.1 v.1 = true := by
  by_contra hnocut
  push Not at hnocut
  have hclosed : ∀ (u v : Fin n), hasEdge g u.1 v.1 = true → (u ∈ S ↔ v ∈ S) := by
    intro u v huv
    constructor
    · intro hu; by_contra hv; exact absurd huv (hnocut u hu v hv)
    · intro hv; by_contra hu
      rw [hasEdge_symm] at huv
      exact absurd huv (hnocut v hv u hu)
  unfold isConnected at hconn
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hconn
  obtain ⟨hn1, hiter⟩ := hconn
  let z0 : Fin n := ⟨0, by omega⟩
  have hinv : ∀ (T : Finset (Fin n)),
      (∀ u v : Fin n, hasEdge g u.1 v.1 = true → (u ∈ T ↔ v ∈ T)) →
      ∀ s reach, (∀ k, reach.testBit k = true → ∃ hk : k < n, ⟨k, hk⟩ ∈ T) →
      ∀ k, (isConnected.iter n g s reach).testBit k = true → ∃ hk : k < n, ⟨k, hk⟩ ∈ T := by
    intro T hT s
    induction s with
    | zero => intro reach hreach k hk; exact hreach k hk
    | succ s ih =>
      intro reach hreach k hk
      apply ih (reachStep n g reach) _ k hk
      intro m hm
      unfold reachStep at hm
      rw [reachStep_go_testBit] at hm
      rcases hm with hr | ⟨i, hi, j, hji, he, hr, hm_eq⟩
      · exact hreach m hr
      · rcases hr with hri | hrj
        · rcases hreach i hri with ⟨_, hiT⟩
          rcases hm_eq with hmi | hmj
          · subst hmi; exact ⟨hi, hiT⟩
          · subst hmj; exact ⟨by omega, (hT ⟨i, hi⟩ ⟨m, by omega⟩ he).mp hiT⟩
        · rcases hreach j hrj with ⟨_, hjT⟩
          rcases hm_eq with hmi | hmj
          · subst hmi; exact ⟨hi, (hT ⟨m, hi⟩ ⟨j, by omega⟩ he).mpr hjT⟩
          · subst hmj; exact ⟨by omega, hjT⟩
  have hbase : ∀ (T : Finset (Fin n)), z0 ∈ T →
      ∀ k, (1 : ℕ).testBit k = true → ∃ hk : k < n, ⟨k, hk⟩ ∈ T := by
    intro T h0T k hk
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at hk
    subst hk; exact ⟨by omega, h0T⟩
  by_cases h0S : z0 ∈ S
  · apply hproper
    ext x
    simp only [Finset.mem_univ, iff_true]
    have hxbit : (isConnected.iter n g n 1).testBit x.1 = true := by
      rw [hiter, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true x.2
    rcases hinv S hclosed n 1 (hbase S h0S) x.1 hxbit with ⟨_, hxS⟩
    exact hxS
  · rcases hne with ⟨x, hxS⟩
    have hxbit : (isConnected.iter n g n 1).testBit x.1 = true := by
      rw [hiter, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true x.2
    have hclosedC : ∀ u v : Fin n, hasEdge g u.1 v.1 = true → (u ∈ Sᶜ ↔ v ∈ Sᶜ) := by
      intro u v huv; simp only [Finset.mem_compl]; exact not_congr (hclosed u v huv)
    have h0C : z0 ∈ Sᶜ := Finset.mem_compl.mpr h0S
    rcases hinv Sᶜ hclosedC n 1 (hbase Sᶜ h0C) x.1 hxbit with ⟨_, hxC⟩
    exact absurd hxS (Finset.mem_compl.mp hxC)

/-- Spanning ordering of `Fin n` starting at an edge `{a, b}` of a connected graph `g`. -/
lemma exists_spanning_order {n g : ℕ} (hn : 2 ≤ n) (hconn : isConnected n g = true)
    (a b : Fin n) (hab : a ≠ b) :
    ∃ ord : Fin n ≃ Fin n,
      ord ⟨0, by omega⟩ = a ∧ ord ⟨1, by omega⟩ = b ∧
      ∀ t : Fin n, 2 ≤ t.1 → ∃ p : Fin n, p.1 < t.1 ∧ hasEdge g (ord p).1 (ord t).1 = true := by
  have hbuild : ∀ m (hm : m ≤ n) (hm2 : 2 ≤ m),
      ∃ f : Fin m → Fin n, Function.Injective f ∧
        f ⟨0, by omega⟩ = a ∧ f ⟨1, by omega⟩ = b ∧
        ∀ t : Fin m, 2 ≤ t.1 → ∃ p : Fin m, p.1 < t.1 ∧ hasEdge g (f p).1 (f t).1 = true := by
    intro m hmn hm2
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 1
      · subst hk
        refine ⟨fun i => if i.1 = 0 then a else b, ?_, rfl, rfl, fun t ht => by omega⟩
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all
      · have hk2 : 2 ≤ k := by omega
        obtain ⟨f, hfinj, hf0, hf1, hfp⟩ := ih (by omega) hk2
        let S : Finset (Fin n) := Finset.univ.image f
        have hScard : S.card = k := by
          rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
        have hSne : S.Nonempty := ⟨a, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, hf0⟩⟩
        have hSprop : S ≠ Finset.univ := by
          intro heq
          have := congrArg Finset.card heq
          rw [hScard, Finset.card_univ, Fintype.card_fin] at this
          omega
        obtain ⟨u, huS, v, hvS, huv⟩ := isConnected_has_cut_edge hconn S hSne hSprop
        obtain ⟨pu, _, hpu⟩ := Finset.mem_image.mp huS
        let f' : Fin (k + 1) → Fin n := fun i =>
          if h : i.1 < k then f ⟨i.1, h⟩ else v
        refine ⟨f', ?_, ?_, ?_, ?_⟩
        · intro i j hij
          dsimp only [f'] at hij
          split_ifs at hij with hi hj hj
          · have hval := congrArg Fin.val (hfinj hij)
            exact Fin.ext (by simpa using hval)
          · exfalso; exact hvS (hij ▸ Finset.mem_image.mpr ⟨⟨i.1, hi⟩, Finset.mem_univ _, rfl⟩)
          · exfalso; exact hvS (hij.symm ▸ Finset.mem_image.mpr ⟨⟨j.1, hj⟩, Finset.mem_univ _, rfl⟩)
          · exact Fin.ext (by omega)
        · dsimp only [f']; simp only [show 0 < k by omega, ↓reduceDIte]; exact hf0
        · dsimp only [f']; simp only [show 1 < k by omega, ↓reduceDIte]; exact hf1
        · intro t ht
          by_cases htk : t.1 < k
          · obtain ⟨p, hp, hpe⟩ := hfp ⟨t.1, htk⟩ ht
            refine ⟨⟨p.1, by omega⟩, hp, ?_⟩
            dsimp only [f']
            simp only [p.2, htk, ↓reduceDIte]
            exact hpe
          · refine ⟨⟨pu.1, by omega⟩, by dsimp only; omega, ?_⟩
            dsimp only [f']
            simp only [pu.2, htk, ↓reduceDIte, hpu]
            exact huv
  obtain ⟨f, hfinj, hf0, hf1, hfp⟩ := hbuild n (le_refl n) hn
  let ord : Fin n ≃ Fin n :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)
  exact ⟨ord, hf0, hf1, hfp⟩

/-! ### Marked Induced-Map Count `X(P; i, j)` -/

section MarkedX

variable {V : Type*}

/-- Induced map predicate (`G.Adj (ψ a) (ψ b) ↔ hasEdge g a b`), treating equal images as nonadjacent. -/
def IsInducedMap (G : SimpleGraph V) (n g : ℕ) (ψ : Fin n → V) : Prop :=
  ∀ a b : Fin n, G.Adj (ψ a) (ψ b) ↔ hasEdge g a.1 b.1 = true

instance instDecidableIsInducedMap (G : SimpleGraph V) [DecidableRel G.Adj] (n g : ℕ) (ψ : Fin n → V) :
    Decidable (IsInducedMap G n g ψ) := by
  unfold IsInducedMap; infer_instance

/-- Unordered edge image of pair index `e` under `ψ : Fin n → V` (`none` if out of bounds). -/
def markEdgeOpt {n : ℕ} (ψ : Fin n → V) (e : ℕ) : Option (Sym2 V) :=
  let (a, b) := pairEnd e
  if h : a < n ∧ b < n then some s(ψ ⟨a, h.1⟩, ψ ⟨b, h.2⟩) else none

/-- Weight evaluated on `markEdgeOpt ψ e` (`0` if out of bounds). -/
def markW (w : Sym2 V → ℝ) {n : ℕ} (ψ : Fin n → V) (e : ℕ) : ℝ :=
  match markEdgeOpt ψ e with
  | some edge => w edge
  | none => 0

lemma markW_eq {n e : ℕ} (hn : n ≤ 6) (he : e < sizeAt n) (w : Sym2 V → ℝ) (ψ : Fin n → V) :
    markW w ψ e = w s(ψ ⟨(pairEnd e).1, by have := pairEnd_lt_of_lt_sizeAt hn he; omega⟩,
                      ψ ⟨(pairEnd e).2, (pairEnd_lt_of_lt_sizeAt hn he).2.1⟩) := by
  rcases pairEnd_lt_of_lt_sizeAt hn he with ⟨h1, h2, _⟩
  unfold markW markEdgeOpt
  simp [show (pairEnd e).1 < n ∧ (pairEnd e).2 < n from ⟨by omega, h2⟩]

/-- Unnormalized sum `∑_ψ w_{ψ(e)} w_{ψ(f)}` over induced maps of `(n, g)` in `G`. -/
noncomputable def Xsum [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ)
    (n g e f : ℕ) : ℝ :=
  ∑ ψ : Fin n → V, if IsInducedMap G n g ψ then markW w ψ e * markW w ψ f else 0

/-- Normalized marked count `X(P; e, f) = Xsum / (2 Z Δ^(n - 2))` (`eq:X`). -/
noncomputable def X [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (w : Sym2 V → ℝ) (Z : ℝ)
    (n g e f : ℕ) : ℝ :=
  Xsum G w n g e f / (2 * Z * (Δ : ℝ) ^ (n - 2))

lemma Xsum_nonneg [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ℝ}
    (hw : ∀ e, 0 ≤ w e) (n g e f : ℕ) :
    0 ≤ Xsum G w n g e f := by
  unfold Xsum
  apply Finset.sum_nonneg
  intro ψ _
  split_ifs
  · have h1 : 0 ≤ markW w ψ e := by
      unfold markW; cases markEdgeOpt ψ e with | none => exact le_refl 0 | some x => exact hw x
    have h2 : 0 ≤ markW w ψ f := by
      unfold markW; cases markEdgeOpt ψ f with | none => exact le_refl 0 | some x => exact hw x
    exact mul_nonneg h1 h2
  · exact le_refl 0

lemma X_nonneg [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} {w : Sym2 V → ℝ} {Z : ℝ}
    (hZ : 0 < Z) (hw : ∀ e, 0 ≤ w e) (n g e f : ℕ) :
    0 ≤ X G Δ w Z n g e f := by
  unfold X
  exact div_nonneg (Xsum_nonneg hw n g e f) (by positivity)

lemma X_swap [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (w : Sym2 V → ℝ) (Z : ℝ)
    (n g e f : ℕ) :
    X G Δ w Z n g e f = X G Δ w Z n g f e := by
  unfold X Xsum
  congr 1
  apply Finset.sum_congr rfl
  intro ψ _
  split_ifs <;> ring

lemma X_diff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} {w : Sym2 V → ℝ} {Z : ℝ}
    (hZ : 0 < Z) (n g e f : ℕ) :
    0 ≤ X G Δ w Z n g e e + X G Δ w Z n g f f - 2 * X G Δ w Z n g e f := by
  unfold X
  have hden : 0 ≤ 2 * Z * (Δ : ℝ) ^ (n - 2) := by positivity
  have hnum : Xsum G w n g e e + Xsum G w n g f f - 2 * Xsum G w n g e f =
      ∑ ψ : Fin n → V, if IsInducedMap G n g ψ then (markW w ψ e - markW w ψ f) ^ 2 else 0 := by
    unfold Xsum
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro ψ _
    split_ifs <;> ring
  have hcomb : Xsum G w n g e e / (2 * Z * (Δ : ℝ) ^ (n - 2)) +
      Xsum G w n g f f / (2 * Z * (Δ : ℝ) ^ (n - 2)) -
      2 * (Xsum G w n g e f / (2 * Z * (Δ : ℝ) ^ (n - 2))) =
      (Xsum G w n g e e + Xsum G w n g f f - 2 * Xsum G w n g e f) /
        (2 * Z * (Δ : ℝ) ^ (n - 2)) := by ring
  rw [hcomb, hnum]
  exact div_nonneg (Finset.sum_nonneg fun ψ _ => by split_ifs <;> positivity) hden

lemma markW_relabel {n perm e : ℕ} (hn : n ≤ 6) (hv : isValidPerm n perm = true)
    (he : e < sizeAt n) (w : Sym2 V → ℝ) (ψ : Fin n → V) :
    markW w ψ (relabelPair perm e) = markW w (ψ ∘ permEquiv n perm hv) e := by
  have he' : relabelPair perm e < sizeAt n := relabelPair_lt hn hv he
  rw [markW_eq hn he', markW_eq hn he]
  rcases pairEnd_lt_of_lt_sizeAt hn he with ⟨hab, hbn, _⟩
  have hpa : pAt perm (pairEnd e).1 < n := isValidPerm_lt hv _ (by omega)
  have hpb : pAt perm (pairEnd e).2 < n := isValidPerm_lt hv _ hbn
  have hpne : pAt perm (pairEnd e).1 ≠ pAt perm (pairEnd e).2 :=
    fun heq => by have := permEquiv_inj hv (by omega) hbn heq; omega
  have hpe : pairEnd (relabelPair perm e) =
      if pAt perm (pairEnd e).1 < pAt perm (pairEnd e).2
      then (pAt perm (pairEnd e).1, pAt perm (pairEnd e).2)
      else (pAt perm (pairEnd e).2, pAt perm (pairEnd e).1) :=
    pairEnd_pairIdx (lt_of_lt_of_le hpa hn) (lt_of_lt_of_le hpb hn) hpne
  congr 1
  simp only [Function.comp_apply]
  split_ifs at hpe with hlt
  · have h1 : (pairEnd (relabelPair perm e)).1 = pAt perm (pairEnd e).1 := by rw [hpe]
    have h2 : (pairEnd (relabelPair perm e)).2 = pAt perm (pairEnd e).2 := by rw [hpe]
    congr 1 <;> [exact congrArg ψ (Fin.ext h1); exact congrArg ψ (Fin.ext h2)]
  · have h1 : (pairEnd (relabelPair perm e)).1 = pAt perm (pairEnd e).2 := by rw [hpe]
    have h2 : (pairEnd (relabelPair perm e)).2 = pAt perm (pairEnd e).1 := by rw [hpe]
    rw [Sym2.eq_swap]
    congr 1 <;> [exact congrArg ψ (Fin.ext h2); exact congrArg ψ (Fin.ext h1)]

/-- Relabeling invariance of `X` under any valid permutation `perm`. -/
lemma X_perm [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} {w : Sym2 V → ℝ} {Z : ℝ}
    {n perm g e f : ℕ} (hn : n ≤ 6) (hv : isValidPerm n perm = true)
    (he : e < sizeAt n) (hf : f < sizeAt n) :
    X G Δ w Z n (relabelMask n perm g) (relabelPair perm e) (relabelPair perm f) =
      X G Δ w Z n g e f := by
  unfold X Xsum
  congr 1
  let σ : Fin n ≃ Fin n := permEquiv n perm hv
  refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl V)) _ _ ?_
  intro ψ
  have hcomp : Equiv.arrowCongr σ.symm (Equiv.refl V) ψ = ψ ∘ σ := rfl
  rw [hcomp]
  have him : IsInducedMap G n (relabelMask n perm g) ψ ↔ IsInducedMap G n g (ψ ∘ σ) := by
    constructor
    · intro h a b
      have h1 := h (σ a) (σ b)
      simp only [Function.comp_apply]
      rw [h1]
      exact Eq.to_iff (congrArg (· = true) (relabelMask_hasEdge (g := g) hn hv a b))
    · intro h a b
      have h1 := h (σ.symm a) (σ.symm b)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1
      rw [h1]
      have h2 := relabelMask_hasEdge (g := g) hn hv (σ.symm a) (σ.symm b)
      have ha : pAt perm (σ.symm a).1 = a.1 := congrArg Fin.val (σ.apply_symm_apply a)
      have hb : pAt perm (σ.symm b).1 = b.1 := congrArg Fin.val (σ.apply_symm_apply b)
      rw [ha, hb] at h2
      exact Eq.to_iff (congrArg (· = true) h2.symm)
  by_cases h : IsInducedMap G n (relabelMask n perm g) ψ
  · simp only [h, him.mp h, ↓reduceIte, markW_relabel hn hv he, markW_relabel hn hv hf]
    rfl
  · simp only [h, mt him.mpr h, ↓reduceIte]

section WithFintypeDecEq

variable [Fintype V] [DecidableEq V]

/-- Unlinked marked edges contribute `0` whenever `w` is supported on a strong clique `Q`. -/
lemma X_unlinked {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} {Q : Finset (Sym2 V)}
    (hQ : IsStrongClique G Q) {w : Sym2 V → ℝ} (hsupp : ∀ e, e ∉ Q → w e = 0) {Z : ℝ}
    {n g e f : ℕ} (hn : n ≤ 6) (he : e < sizeAt n) (hf : f < sizeAt n)
    (hun : isJoined g e f = false) :
    X G Δ w Z n g e f = 0 := by
  unfold X Xsum
  suffices h0 : ∀ ψ : Fin n → V,
      (if IsInducedMap G n g ψ then markW w ψ e * markW w ψ f else 0) = 0 by
    simp [h0]
  intro ψ
  split_ifs with him
  · rw [markW_eq hn he, markW_eq hn hf]
    by_cases h1 : s(ψ ⟨(pairEnd e).1, by have := pairEnd_lt_of_lt_sizeAt hn he; omega⟩,
                    ψ ⟨(pairEnd e).2, (pairEnd_lt_of_lt_sizeAt hn he).2.1⟩) ∈ Q
    · by_cases h2 : s(ψ ⟨(pairEnd f).1, by have := pairEnd_lt_of_lt_sizeAt hn hf; omega⟩,
                      ψ ⟨(pairEnd f).2, (pairEnd_lt_of_lt_sizeAt hn hf).2.1⟩) ∈ Q
      · exfalso
        rcases hQ.2 _ h1 _ h2 with ⟨x, hx, y, hy, hxy⟩
        simp only [Sym2.mem_iff] at hx hy
        unfold isJoined at hun
        simp only [Bool.or_eq_false_iff] at hun
        rcases hun with ⟨⟨⟨h_ac, h_ad⟩, h_bc⟩, h_bd⟩
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd ((him _ _).mp hxy) (by simp [h_ac])
        · exact absurd ((him _ _).mp hxy) (by simp [h_ad])
        · exact absurd ((him _ _).mp hxy) (by simp [h_bc])
        · exact absurd ((him _ _).mp hxy) (by simp [h_bd])
      · rw [hsupp _ h2, mul_zero]
    · rw [hsupp _ h1, zero_mul]
  · rfl

/-- Upper bound `X(P; e, f) ≤ 1` for every valid connected marked pattern `(n, g, e, f)`. -/
lemma X_le_one {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hreg : ∀ v : V, G.degree v ≤ Δ) {Q : Finset (Sym2 V)} (hQ : Q ⊆ G.edgeFinset)
    {w : Sym2 V → ℝ} (_hw : ∀ e, 0 ≤ w e) (hsupp : ∀ e, e ∉ Q → w e = 0)
    (hZ : 0 < ∑ e ∈ Q, (w e) ^ 2)
    {n g e f : ℕ} (hval : validMarked n g e f = true) :
    X G Δ w (∑ e ∈ Q, (w e) ^ 2) n g e f ≤ 1 := by
  set Z : ℝ := ∑ e ∈ Q, (w e) ^ 2
  -- First reduce to diagonal `e = f` via `X_diff`: `2 X(e,f) ≤ X(e,e) + X(f,f)`.
  suffices hdiag : ∀ m, validMarked n g m m = true → X G Δ w Z n g m m ≤ 1 by
    unfold validMarked at hval
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hval
    rcases hval with ⟨⟨⟨⟨⟨⟨⟨hn2, hn6⟩, hg⟩, he⟩, hf⟩, hge⟩, hgf⟩, hconn⟩
    have hve : validMarked n g e e = true := by
      unfold validMarked; simp [hn2, hn6, hg, he, hge, hconn]
    have hvf : validMarked n g f f = true := by
      unfold validMarked; simp [hn2, hn6, hg, hf, hgf, hconn]
    have h1 := hdiag e hve
    have h2 := hdiag f hvf
    have hd := X_diff (G := G) (Δ := Δ) (w := w) hZ n g e f
    linarith
  intro m hvm
  unfold validMarked at hvm
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvm
  rcases hvm with ⟨⟨⟨⟨⟨⟨⟨hn2, hn6⟩, _⟩, hm⟩, _⟩, hgm⟩, _⟩, hconn⟩
  rcases pairEnd_lt_of_lt_sizeAt hn6 hm with ⟨hab, hbn, hidxm⟩
  let a : Fin n := ⟨(pairEnd m).1, by omega⟩
  let b : Fin n := ⟨(pairEnd m).2, hbn⟩
  have hab_ne : a ≠ b := fun h => by have := congrArg Fin.val h; dsimp [a, b] at this; omega
  obtain ⟨ord, hord0, hord1, hordp⟩ := exists_spanning_order hn2 hconn a b hab_ne
  -- Count valid maps `ψ` by reindexing along `ord` and peeling off vertices `n-1, ..., 2`.
  have hden_pos : (0 : ℝ) < 2 * Z * (Δ : ℝ) ^ (n - 2) := by positivity
  unfold X
  rw [div_le_one hden_pos]
  -- Reindex `ψ` by `ψ ↦ ψ ∘ ord.symm`, so positions `0, 1` become `a, b` and each `t ≥ 2` has a parent `< t`.
  have hreidx : Xsum G w n g m m =
      ∑ φ : Fin n → V, if IsInducedMap G n g (φ ∘ ord.symm) then (w s(φ ⟨0, by omega⟩, φ ⟨1, by omega⟩)) ^ 2 else 0 := by
    unfold Xsum
    refine Fintype.sum_equiv (Equiv.arrowCongr ord.symm (Equiv.refl V)) _ _ ?_
    intro ψ
    have hcomp : Equiv.arrowCongr ord.symm (Equiv.refl V) ψ = ψ ∘ ord := rfl
    have hinv : (ψ ∘ ord) ∘ ord.symm = ψ := by ext x; simp
    rw [hcomp, hinv]
    split_ifs with him
    · rw [markW_eq hn6 hm]
      have h0 : (ψ ∘ ord) ⟨0, by omega⟩ = ψ a := congrArg ψ hord0
      have h1 : (ψ ∘ ord) ⟨1, by omega⟩ = ψ b := congrArg ψ hord1
      rw [h0, h1, sq]
    · rfl
  rw [hreidx]
  -- Every induced map satisfies: `G.Adj (φ 0) (φ 1)` and `∀ t ≥ 2, G.Adj (φ (parent t)) (φ t)`.
  let parent : ∀ t : Fin n, 2 ≤ t.1 → Fin n := fun t ht => (hordp t ht).choose
  have hparent_lt : ∀ (t : Fin n) (ht : 2 ≤ t.1), (parent t ht).1 < t.1 :=
    fun t ht => (hordp t ht).choose_spec.1
  have hparent_adj : ∀ (t : Fin n) (ht : 2 ≤ t.1), hasEdge g (ord (parent t ht)).1 (ord t).1 = true :=
    fun t ht => (hordp t ht).choose_spec.2
  have h01_edge : hasEdge g a.1 b.1 = true := by
    rw [hasEdge_iff_testBit]
    refine ⟨by dsimp [a, b]; omega, ?_⟩
    rw [hidxm, nat_testBit_eq_shr_and]; simp [hgm]
  -- Bound by relaxing `IsInducedMap` to tree constraints:
  let TreeOK (k : ℕ) (hk : k ≤ n) (φ : Fin k → V) : Prop :=
    (∀ (h0 : 0 < k) (h1 : 1 < k), G.Adj (φ ⟨0, h0⟩) (φ ⟨1, h1⟩)) ∧
    ∀ (t : Fin k) (ht : 2 ≤ t.1),
      G.Adj (φ ⟨(parent ⟨t.1, by omega⟩ ht).1, by have hlt := hparent_lt ⟨t.1, by omega⟩ ht; dsimp only at hlt; omega⟩) (φ t)
  have hrelax : ∀ φ : Fin n → V, IsInducedMap G n g (φ ∘ ord.symm) → TreeOK n (le_refl n) φ := by
    intro φ him
    refine ⟨fun _ _ => ?_, fun t ht => ?_⟩
    · have h := (him a b).mpr h01_edge
      simp only [Function.comp_apply] at h
      have h0 : ord.symm a = ⟨0, by omega⟩ := by rw [← hord0, Equiv.symm_apply_apply]
      have h1 : ord.symm b = ⟨1, by omega⟩ := by rw [← hord1, Equiv.symm_apply_apply]
      rw [h0, h1] at h; exact h
    · have h := (him (ord (parent t ht)) (ord t)).mpr (hparent_adj t ht)
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using h
  classical
  have hstep1 : (∑ φ : Fin n → V, if IsInducedMap G n g (φ ∘ ord.symm) then (w s(φ ⟨0, by omega⟩, φ ⟨1, by omega⟩)) ^ 2 else 0) ≤
      ∑ φ : Fin n → V, if TreeOK n (le_refl n) φ then (w s(φ ⟨0, by omega⟩, φ ⟨1, by omega⟩)) ^ 2 else 0 := by
    apply Finset.sum_le_sum
    intro φ _
    split_ifs with h1 h2
    · exact le_refl _
    · exact absurd (hrelax φ h1) h2
    · positivity
    · exact le_refl _
  -- Induct on `k` (`2 ≤ k ≤ n`): `∑_{φ : Fin k → V} [TreeOK k φ] (w s(φ 0, φ 1))² ≤ 2 Z Δ^(k - 2)`.
  have hind : ∀ k (hk : k ≤ n) (hk2 : 2 ≤ k),
      (∑ φ : Fin k → V, if TreeOK k hk φ then (w s(φ ⟨0, by omega⟩, φ ⟨1, by omega⟩)) ^ 2 else 0) ≤
        2 * Z * (Δ : ℝ) ^ (k - 2) := by
    intro k hk hk2
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 1
      · subst hm
        simp only [show 1 + 1 - 2 = 0 by decide, pow_zero, mul_one]
        -- Bijection `(Fin 2 → V) ≃ V × V`:
        have hbi : (∑ φ : Fin 2 → V, if TreeOK 2 hk φ then (w s(φ ⟨0, by omega⟩, φ ⟨1, by omega⟩)) ^ 2 else 0) =
            ∑ p : V × V, if G.Adj p.1 p.2 then (w s(p.1, p.2)) ^ 2 else 0 := by
          let eq2 : (Fin 2 → V) ≃ V × V :=
            { toFun := fun φ => (φ 0, φ 1)
              invFun := fun p => ![p.1, p.2]
              left_inv := fun φ => by ext i; fin_cases i <;> rfl
              right_inv := fun ⟨_, _⟩ => rfl }
          refine Fintype.sum_equiv eq2 _ _ ?_
          intro φ
          have hok : TreeOK 2 hk φ ↔ G.Adj (φ 0) (φ 1) := by
            constructor
            · intro ⟨h, _⟩; exact h (by omega) (by omega)
            · intro h; exact ⟨fun _ _ => h, fun t ht => by omega⟩
          simp only [hok, eq2, Equiv.coe_fn_mk, Fin.zero_eta, Fin.mk_one]
        rw [hbi]
        -- Ordered adjacent pairs double-count unordered edges in `G.edgeFinset` (and `w` is supported on `Q ⊆ G.edgeFinset`)!
        have hdouble : (∑ p : V × V, if G.Adj p.1 p.2 then (w s(p.1, p.2)) ^ 2 else 0) = 2 * Z := by
          have hsum_Q : ∑ p : V × V, (if G.Adj p.1 p.2 then (w s(p.1, p.2)) ^ 2 else 0) =
              ∑ e ∈ Q, ∑ p : V × V, if s(p.1, p.2) = e then (w e) ^ 2 else 0 := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro p _
            by_cases hpQ : s(p.1, p.2) ∈ Q
            · have hadj : G.Adj p.1 p.2 := SimpleGraph.mem_edgeFinset.mp (hQ hpQ)
              simp only [hadj, ↓reduceIte]
              rw [Finset.sum_eq_single s(p.1, p.2)]
              · simp
              · intro e _ hne; simp only [Ne.symm hne, ↓reduceIte]
              · intro hnot; exact absurd hpQ hnot
            · rw [Finset.sum_eq_zero]
              · split_ifs
                · rw [hsupp _ hpQ]; ring
                · rfl
              · intro e he
                have hne : s(p.1, p.2) ≠ e := fun heq => hpQ (heq ▸ he)
                simp only [hne, ↓reduceIte]
          rw [hsum_Q, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro e he
          rcases e with ⟨u, v⟩
          have huv : u ≠ v := (SimpleGraph.mem_edgeFinset.mp (hQ he)).ne
          have hcard2 : (Finset.univ.filter (fun p : V × V => s(p.1, p.2) = s(u, v))).card = 2 := by
            have hpair : Finset.univ.filter (fun p : V × V => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
              ext ⟨a, b⟩
              simp
            rw [hpair, Finset.card_pair]
            intro h; exact huv (congrArg Prod.fst h)
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard2]
          norm_cast
        linarith
      · have hm2 : 2 ≤ m := by omega
        -- Split `Fin (m + 1) → V` into `(φ' : Fin m → V) × (v : V)` where `v = φ m`:
        let splitEquiv : (Fin (m + 1) → V) ≃ (Fin m → V) × V :=
          { toFun := fun φ => (fun i => φ ⟨i.1, by omega⟩, φ ⟨m, by omega⟩)
            invFun := fun p i => if h : i.1 < m then p.1 ⟨i.1, h⟩ else p.2
            left_inv := fun φ => by
              ext i; dsimp; split_ifs with h
              · rfl
              · congr 1; apply Fin.ext; dsimp only; omega
            right_inv := fun ⟨φ', v⟩ => by
              ext i
              · simp [i.2]
              · simp }
        have hsplit : (∑ φ : Fin (m + 1) → V,
              if TreeOK (m + 1) hk φ then (w s(φ ⟨0, by omega⟩, φ ⟨1, by omega⟩)) ^ 2 else 0) =
            ∑ φ' : Fin m → V, ∑ v : V,
              if TreeOK m (by omega) φ' ∧
                 G.Adj (φ' ⟨(parent ⟨m, by omega⟩ hm2).1, by have hlt := hparent_lt ⟨m, by omega⟩ hm2; dsimp only at hlt; omega⟩) v
              then (w s(φ' ⟨0, by omega⟩, φ' ⟨1, by omega⟩)) ^ 2 else 0 := by
          rw [← Fintype.sum_prod_type']
          refine Fintype.sum_equiv splitEquiv _ _ ?_
          intro φ
          dsimp only [splitEquiv, Equiv.coe_fn_mk]
          have hok : TreeOK (m + 1) hk φ ↔
              TreeOK m (by omega) (fun i => φ ⟨i.1, by omega⟩) ∧
              G.Adj (φ ⟨(parent ⟨m, by omega⟩ hm2).1, by have hlt := hparent_lt ⟨m, by omega⟩ hm2; dsimp only at hlt; omega⟩) (φ ⟨m, by omega⟩) := by
            constructor
            · rintro ⟨h01, hp⟩
              exact ⟨⟨fun _ _ => h01 (by omega) (by omega), fun t ht => hp ⟨t.1, by omega⟩ ht⟩, hp ⟨m, by omega⟩ hm2⟩
            · rintro ⟨⟨h01, hp⟩, hlast⟩
              refine ⟨fun _ _ => h01 (by omega) (by omega), fun t ht => ?_⟩
              by_cases htm : t.1 < m
              · exact hp ⟨t.1, htm⟩ ht
              · rcases t with ⟨tv, htv⟩
                dsimp only at htm ht ⊢
                have htv_eq : tv = m := by omega
                subst htv_eq
                exact hlast
          simp [hok]
        rw [hsplit]
        have hinner : ∀ φ' : Fin m → V,
            (∑ v : V, if TreeOK m (by omega) φ' ∧
                G.Adj (φ' ⟨(parent ⟨m, by omega⟩ hm2).1, by have hlt := hparent_lt ⟨m, by omega⟩ hm2; dsimp only at hlt; omega⟩) v
              then (w s(φ' ⟨0, by omega⟩, φ' ⟨1, by omega⟩)) ^ 2 else 0) ≤
            (Δ : ℝ) * (if TreeOK m (by omega) φ' then (w s(φ' ⟨0, by omega⟩, φ' ⟨1, by omega⟩)) ^ 2 else 0) := by
          intro φ'
          by_cases hok : TreeOK m (by omega) φ'
          · simp only [hok, true_and, ↓reduceIte]
            set u := φ' ⟨(parent ⟨m, by omega⟩ hm2).1, by have hlt := hparent_lt ⟨m, by omega⟩ hm2; dsimp only at hlt; omega⟩
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hcard : (Finset.univ.filter (fun v : V => G.Adj u v)).card = G.degree u := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
            rw [hcard]
            have hle : (G.degree u : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hreg u
            exact mul_le_mul_of_nonneg_right hle (by positivity)
          · simp [hok]
        calc (∑ φ' : Fin m → V, ∑ v : V,
              if TreeOK m (by omega) φ' ∧
                 G.Adj (φ' ⟨(parent ⟨m, by omega⟩ hm2).1, by have := hparent_lt ⟨m, by omega⟩ hm2; omega⟩) v
              then (w s(φ' ⟨0, by omega⟩, φ' ⟨1, by omega⟩)) ^ 2 else 0)
            ≤ ∑ φ' : Fin m → V,
                (Δ : ℝ) * (if TreeOK m (by omega) φ' then (w s(φ' ⟨0, by omega⟩, φ' ⟨1, by omega⟩)) ^ 2 else 0) :=
              Finset.sum_le_sum (fun φ' _ => hinner φ')
          _ = (Δ : ℝ) * ∑ φ' : Fin m → V,
                if TreeOK m (by omega) φ' then (w s(φ' ⟨0, by omega⟩, φ' ⟨1, by omega⟩)) ^ 2 else 0 := by
              rw [← Finset.mul_sum]
          _ ≤ (Δ : ℝ) * (2 * Z * (Δ : ℝ) ^ (m - 2)) :=
              mul_le_mul_of_nonneg_left (ih (by omega) hm2) (by positivity)
          _ = 2 * Z * (Δ : ℝ) ^ (m + 1 - 2) := by
              have hsub : m + 1 - 2 = (m - 2) + 1 := by omega
              rw [hsub, pow_succ]; ring
  exact le_trans hstep1 (hind n (le_refl n) hn2)

omit [DecidableEq V] in
/-- Degree-extension identity (`eq:xdegree`): appending a new vertex adjacent to `v`
sums to `X(n, g, e, f)` in any `Δ`-regular graph. -/
lemma X_degree {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hreg : ∀ v : V, G.degree v = Δ) {w : Sym2 V → ℝ} {Z : ℝ}
    {n g e f v : ℕ} (hn2 : 2 ≤ n) (hn6 : n < 6) (hg : g < 1 <<< sizeAt n)
    (he : e < sizeAt n) (hf : f < sizeAt n) (hv : v < n) :
    X G Δ w Z n g e f =
      ∑ a ∈ (Finset.range (1 <<< n)).filter (fun a => ((a >>> v) &&& 1) == 1),
        X G Δ w Z (n + 1) (g ||| (a <<< sizeAt n)) e f := by
  have hpow : (Δ : ℝ) ^ (n + 1 - 2) = (Δ : ℝ) ^ (n - 2) * (Δ : ℝ) := by
    have : n + 1 - 2 = (n - 2) + 1 := by omega
    rw [this, pow_succ]
  unfold X
  rw [← Finset.sum_div, hpow]
  have hΔpos : (Δ : ℝ) ≠ 0 := by positivity
  -- Show `(∑_a Xsum (n+1) (g ||| a << sizeAt n) e f) = Δ * Xsum n g e f`
  suffices hsum : (∑ a ∈ (Finset.range (1 <<< n)).filter (fun a => ((a >>> v) &&& 1) == 1),
      Xsum G w (n + 1) (g ||| (a <<< sizeAt n)) e f) = (Δ : ℝ) * Xsum G w n g e f by
    rw [hsum]; field_simp
  unfold Xsum
  rw [Finset.sum_comm]
  -- Split `ψ : Fin (n + 1) → V` into `(ψ' : Fin n → V, x : V)`:
  let splitEquiv : (Fin (n + 1) → V) ≃ (Fin n → V) × V :=
    { toFun := fun ψ => (fun i => ψ ⟨i.1, by omega⟩, ψ ⟨n, by omega⟩)
      invFun := fun p i => if h : i.1 < n then p.1 ⟨i.1, h⟩ else p.2
      left_inv := fun ψ => by
        ext i; dsimp; split_ifs with h
        · rfl
        · congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun ⟨ψ', x⟩ => by
        ext i
        · simp [i.2]
        · simp }
  have hrew : (∑ ψ : Fin (n + 1) → V,
        ∑ a ∈ (Finset.range (1 <<< n)).filter (fun a => ((a >>> v) &&& 1) == 1),
          if IsInducedMap G (n + 1) (g ||| (a <<< sizeAt n)) ψ then markW w ψ e * markW w ψ f else 0) =
      ∑ ψ' : Fin n → V, ∑ x : V,
        ∑ a ∈ (Finset.range (1 <<< n)).filter (fun a => ((a >>> v) &&& 1) == 1),
          if IsInducedMap G n g ψ' ∧ G.Adj (ψ' ⟨v, hv⟩) x ∧
             (∀ i : Fin n, G.Adj (ψ' i) x ↔ a.testBit i.1 = true)
          then markW w ψ' e * markW w ψ' f else 0 := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv splitEquiv _ _ ?_
    intro ψ
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mem_filter, Finset.mem_range] at ha
    rcases ha with ⟨ha_lt, hav⟩
    have hav_tb : a.testBit v = true := by rw [nat_testBit_eq_shr_and]; exact hav
    have hg_tb : ∀ k ≥ sizeAt n, g.testBit k = false := by
      intro k hk
      apply testBit_false_of_lt_pow
      rw [Nat.shiftLeft_eq, one_mul] at hg
      exact lt_of_lt_of_le hg (Nat.pow_le_pow_right (by omega) hk)
    have hiff : IsInducedMap G (n + 1) (g ||| (a <<< sizeAt n)) ψ ↔
        IsInducedMap G n g (fun i => ψ ⟨i.1, by omega⟩) ∧
        G.Adj (ψ ⟨v, by omega⟩) (ψ ⟨n, by omega⟩) ∧
        (∀ i : Fin n, G.Adj (ψ ⟨i.1, by omega⟩) (ψ ⟨n, by omega⟩) ↔ a.testBit i.1 = true) := by
      constructor
      · intro him
        refine ⟨fun i j => ?_, ?_, fun i => ?_⟩
        · have h := him ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
          rw [h, hasEdge_iff_testBit, hasEdge_iff_testBit]
          by_cases hij : i.1 = j.1
          · simp [hij]
          · have hlt : pairIdx i.1 j.1 < sizeAt n := pairIdx_lt_sizeAt i.2 j.2 hij
            simp [hij, Nat.testBit_or, Nat.testBit_shiftLeft, show ¬ (sizeAt n ≤ pairIdx i.1 j.1) by omega]
        · have h := him ⟨v, by omega⟩ ⟨n, by omega⟩
          rw [h, hasEdge_iff_testBit]
          refine ⟨by dsimp only; omega, ?_⟩
          rw [pairIdx_ge_sizeAt_of_right hv, Nat.testBit_or, Nat.testBit_shiftLeft]
          simp [hav_tb]
        · have h := him ⟨i.1, by omega⟩ ⟨n, by omega⟩
          rw [h, hasEdge_iff_testBit]
          rw [pairIdx_ge_sizeAt_of_right i.2, Nat.testBit_or, Nat.testBit_shiftLeft,
            hg_tb _ (by omega)]
          simp [show i.1 ≠ n by omega]
      · rintro ⟨him', _, hnbr⟩ p q
        by_cases hp : p.1 < n <;> by_cases hq : q.1 < n
        · have h := him' ⟨p.1, hp⟩ ⟨q.1, hq⟩
          rw [h, hasEdge_iff_testBit, hasEdge_iff_testBit]
          by_cases hpq : p.1 = q.1
          · simp [hpq]
          · have hlt : pairIdx p.1 q.1 < sizeAt n := pairIdx_lt_sizeAt hp hq hpq
            simp [hpq, Nat.testBit_or, Nat.testBit_shiftLeft, show ¬ (sizeAt n ≤ pairIdx p.1 q.1) by omega]
        · have hqn : q = ⟨n, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hqn]
          rw [hnbr ⟨p.1, hp⟩, hasEdge_iff_testBit, pairIdx_ge_sizeAt_of_right hp,
            Nat.testBit_or, Nat.testBit_shiftLeft, hg_tb _ (by omega)]
          simp [show p.1 ≠ n by omega]
        · have hpn : p = ⟨n, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hpn]
          rw [SimpleGraph.adj_comm, hnbr ⟨q.1, hq⟩, hasEdge_symm, hasEdge_iff_testBit,
            pairIdx_ge_sizeAt_of_right hq, Nat.testBit_or, Nat.testBit_shiftLeft, hg_tb _ (by omega)]
          simp [show q.1 ≠ n by omega]
        · have hpn : p = ⟨n, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hqn : q = ⟨n, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hpn, hqn]
          simp [hasEdge_irrefl]
    have hme : markW w ψ e = markW w (fun i : Fin n => ψ ⟨i.1, by omega⟩) e := by
      have he1 : e < sizeAt (n + 1) := lt_of_lt_of_le he (sizeAt_mono (by omega))
      rw [markW_eq (by omega) he1, markW_eq (by omega) he]
    have hmf : markW w ψ f = markW w (fun i : Fin n => ψ ⟨i.1, by omega⟩) f := by
      have hf1 : f < sizeAt (n + 1) := lt_of_lt_of_le hf (sizeAt_mono (by omega))
      rw [markW_eq (by omega) hf1, markW_eq (by omega) hf]
    dsimp only [splitEquiv, Equiv.coe_fn_mk]
    rw [hme, hmf]
    by_cases hc : IsInducedMap G (n + 1) (g ||| (a <<< sizeAt n)) ψ
    · have hiff' := hiff.mp hc
      simp [hc, hiff']
    · simp only [hc, mt hiff.mpr hc, ↓reduceIte]
  rw [hrew, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ψ' _
  by_cases him : IsInducedMap G n g ψ'
  · simp only [him, true_and, ↓reduceIte]
    -- For each `x` adjacent to `ψ' v`, there is a UNIQUE `a < 2^n` encoding `fun i => G.Adj (ψ' i) x`!
    have hinner : ∀ x : V,
        (∑ a ∈ (Finset.range (1 <<< n)).filter (fun a => ((a >>> v) &&& 1) == 1),
          if G.Adj (ψ' ⟨v, hv⟩) x ∧ ∀ i : Fin n, G.Adj (ψ' i) x ↔ a.testBit i.1 = true
          then markW w ψ' e * markW w ψ' f else 0) =
        if G.Adj (ψ' ⟨v, hv⟩) x then markW w ψ' e * markW w ψ' f else 0 := by
      intro x
      by_cases hadj : G.Adj (ψ' ⟨v, hv⟩) x
      · simp only [hadj, true_and, ↓reduceIte]
        let a₀ : ℕ := (List.finRange n).foldl (fun acc i => if G.Adj (ψ' i) x then acc ||| (1 <<< i.1) else acc) 0
        have ha₀_tb : ∀ k : ℕ, a₀.testBit k = decide (∃ hk : k < n, G.Adj (ψ' ⟨k, hk⟩) x) := by
          have hfold : ∀ (L : List (Fin n)) (acc : ℕ) (k : ℕ),
              (L.foldl (fun a i => if G.Adj (ψ' i) x then a ||| (1 <<< i.1) else a) acc).testBit k = true ↔
              acc.testBit k = true ∨ ∃ i ∈ L, i.1 = k ∧ G.Adj (ψ' i) x := by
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
          intro k
          apply Bool.eq_iff_iff.mpr
          rw [hfold (List.finRange n) 0 k]
          simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, decide_eq_true_eq, List.mem_finRange, true_and]
          constructor
          · rintro ⟨i, rfl, hi⟩; exact ⟨i.2, hi⟩
          · rintro ⟨hk, hi⟩; exact ⟨⟨k, hk⟩, rfl, hi⟩
        have ha₀_lt : a₀ < 1 <<< n := by
          rw [Nat.shiftLeft_eq, one_mul]
          apply Nat.lt_pow_two_of_testBit
          intro k hk
          rw [ha₀_tb]
          simp [show ¬ (k < n) by omega]
        have ha₀_mem : a₀ ∈ (Finset.range (1 <<< n)).filter (fun a => ((a >>> v) &&& 1) == 1) := by
          rw [Finset.mem_filter, Finset.mem_range, ← nat_testBit_eq_shr_and, ha₀_tb]
          exact ⟨ha₀_lt, by simp [hv, hadj]⟩
        rw [Finset.sum_eq_single a₀]
        · have hall₀ : ∀ i : Fin n, G.Adj (ψ' i) x ↔ a₀.testBit i.1 = true :=
            fun i => by rw [ha₀_tb]; simp [i.2]
          simp [hall₀]
        · intro a ha hne
          have hnot : ¬ ∀ i : Fin n, G.Adj (ψ' i) x ↔ a.testBit i.1 = true := by
            intro hall
            apply hne
            rw [Finset.mem_filter, Finset.mem_range] at ha
            apply Nat.eq_of_testBit_eq
            intro k
            by_cases hk : k < n
            · rw [ha₀_tb]
              apply Bool.eq_iff_iff.mpr
              rw [← hall ⟨k, hk⟩]; simp [hk]
            · rw [ha₀_tb]
              have h1 : a.testBit k = false := by
                apply testBit_false_of_lt_pow
                rw [Nat.shiftLeft_eq, one_mul] at ha
                exact lt_of_lt_of_le ha.1 (Nat.pow_le_pow_right (by omega) (by omega))
              simp [h1, hk]
          simp only [hnot, ↓reduceIte]
        · intro hnot; exact absurd ha₀_mem hnot
      · simp [hadj]
    simp_rw [hinner]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun x : V => G.Adj (ψ' ⟨v, hv⟩) x)).card = Δ := by
      rw [← hreg (ψ' ⟨v, hv⟩), ← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext x; simp [SimpleGraph.mem_neighborFinset]
    rw [hcard]
  · simp [him]

/-! ### `S`-Record Gluing Identity (`eq:xsquare`) -/

lemma liftMask_go_testBit (k m g : ℕ) (b acc x : ℕ) :
    (liftMask.go k m g b acc).testBit x = true ↔
      acc.testBit x = true ∨ ∃ a < b, g.testBit a = true ∧ liftPair k m a = x := by
  induction b generalizing acc with
  | zero => simp [liftMask.go]
  | succ b' ih =>
    simp only [liftMask.go, ih, ← nat_testBit_eq_shr_and]
    split_ifs with hb
    · simp only [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft_eq]
      constructor
      · rintro ((hacc | hEq) | ⟨a, ha, hga, hla⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨b', by omega, hb, hEq⟩
        · exact Or.inr ⟨a, by omega, hga, hla⟩
      · rintro (hacc | ⟨a, ha, hga, hla⟩)
        · exact Or.inl (Or.inl hacc)
        · by_cases h : a < b'
          · exact Or.inr ⟨a, h, hga, hla⟩
          · have : a = b' := by omega
            subst this
            exact Or.inl (Or.inr hla)
    · constructor
      · rintro (hacc | ⟨a, ha, hga, hla⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨a, by omega, hga, hla⟩
      · rintro (hacc | ⟨a, ha, hga, hla⟩)
        · exact Or.inl hacc
        · by_cases h : a < b'
          · exact Or.inr ⟨a, h, hga, hla⟩
          · have : a = b' := by omega
            subst this
            exact absurd hga hb

lemma liftVert_inj {k m a b : ℕ} (ha : a < k + m) (hb : b < k + m)
    (heq : liftVert k m a = liftVert k m b) : a = b := by
  unfold liftVert at heq
  split_ifs at heq <;> omega

lemma liftMask_testBit_eq {k m g a b : ℕ} (hkm6 : k + 2 * m ≤ 6)
    (ha : a < k + m) (hb : b < k + m) (hne : a ≠ b) :
    (liftMask k m g).testBit (pairIdx (liftVert k m a) (liftVert k m b)) = g.testBit (pairIdx a b) := by
  apply Bool.eq_iff_iff.mpr
  unfold liftMask
  rw [liftMask_go_testBit]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨p, hp, hgp, hlp⟩
    rcases pairEnd_lt_of_lt_sizeAt (by omega : k + m ≤ 6) hp with ⟨hp1, hp2, hidxp⟩
    unfold liftPair at hlp
    have hla : liftVert k m a < 6 := by unfold liftVert; split_ifs <;> omega
    have hlb : liftVert k m b < 6 := by unfold liftVert; split_ifs <;> omega
    have hlp1 : liftVert k m (pairEnd p).1 < 6 := by unfold liftVert; split_ifs <;> omega
    have hlp2 : liftVert k m (pairEnd p).2 < 6 := by unfold liftVert; split_ifs <;> omega
    have hlne1 : liftVert k m (pairEnd p).1 ≠ liftVert k m (pairEnd p).2 :=
      fun heq => by have := liftVert_inj (by omega) hp2 heq; omega
    have hlne2 : liftVert k m a ≠ liftVert k m b :=
      fun heq => hne (liftVert_inj ha hb heq)
    rcases pairIdx_injective_unordered hlp1 hlp2 hla hlb hlne1 hlne2 hlp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e1 := liftVert_inj (by omega) ha h1
      have e2 := liftVert_inj hp2 hb h2
      rw [← e1, ← e2, hidxp]; exact hgp
    · have e1 := liftVert_inj (by omega) hb h1
      have e2 := liftVert_inj hp2 ha h2
      rw [pairIdx_comm, ← e1, ← e2, hidxp]; exact hgp
  · intro hg
    refine ⟨pairIdx a b, pairIdx_lt_sizeAt ha hb hne, hg, ?_⟩
    unfold liftPair
    rw [pairEnd_pairIdx (by omega) (by omega) hne]
    split_ifs
    · rfl
    · exact pairIdx_comm _ _

lemma liftMask_testBit_false_left {k m g a b : ℕ} (hkm6 : k + 2 * m ≤ 6)
    (ha : a < k + m) (hb : b < k + m) (hne : a ≠ b) (hbig : k ≤ a ∨ k ≤ b) :
    (liftMask k m g).testBit (pairIdx a b) = false := by
  by_contra h
  simp only [Bool.not_eq_false] at h
  unfold liftMask at h
  rw [liftMask_go_testBit] at h
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at h
  rcases h with ⟨p, hp, _, hlp⟩
  rcases pairEnd_lt_of_lt_sizeAt (by omega : k + m ≤ 6) hp with ⟨hp1, hp2, _⟩
  unfold liftPair at hlp
  have hlp1 : liftVert k m (pairEnd p).1 < 6 := by unfold liftVert; split_ifs <;> omega
  have hlp2 : liftVert k m (pairEnd p).2 < 6 := by unfold liftVert; split_ifs <;> omega
  have hlne : liftVert k m (pairEnd p).1 ≠ liftVert k m (pairEnd p).2 :=
    fun heq => by have := liftVert_inj (by omega) hp2 heq; omega
  rcases pairIdx_injective_unordered hlp1 hlp2 (by omega) (by omega) hlne hne hlp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    (unfold liftVert at h1 h2; split_ifs at h1 h2 <;> omega)

lemma liftMask_testBit_false_cross {k m g a b : ℕ} (hkm6 : k + 2 * m ≤ 6)
    (ha1 : k ≤ a) (ha2 : a < k + m) (hb1 : k + m ≤ b) (hb2 : b < k + 2 * m) :
    (liftMask k m g).testBit (pairIdx a b) = false := by
  by_contra h
  simp only [Bool.not_eq_false] at h
  unfold liftMask at h
  rw [liftMask_go_testBit] at h
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at h
  rcases h with ⟨p, hp, _, hlp⟩
  rcases pairEnd_lt_of_lt_sizeAt (by omega : k + m ≤ 6) hp with ⟨hp1, hp2, _⟩
  unfold liftPair at hlp
  have hlp1 : liftVert k m (pairEnd p).1 < 6 := by unfold liftVert; split_ifs <;> omega
  have hlp2 : liftVert k m (pairEnd p).2 < 6 := by unfold liftVert; split_ifs <;> omega
  have hlne : liftVert k m (pairEnd p).1 ≠ liftVert k m (pairEnd p).2 :=
    fun heq => by have := liftVert_inj (by omega) hp2 heq; omega
  rcases pairIdx_injective_unordered hlp1 hlp2 (by omega) (by omega) hlne (by omega) hlp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    (unfold liftVert at h1 h2; split_ifs at h1 h2 <;> omega)

lemma subsetMasks_nodup {L : List ℕ} (hnd : L.Nodup) :
    (subsetMasks L).Nodup ∧
    ∀ x ∈ subsetMasks L, ∀ b, x.testBit b = true → b ∈ L := by
  induction L with
  | nil => simp [subsetMasks]
  | cons a bs ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hnd_bs, hsupp_bs⟩ := ih hnd.2
    have hnot_a : ∀ x ∈ subsetMasks bs, x.testBit a = false := by
      intro x hx
      by_contra h
      simp only [Bool.not_eq_false] at h
      exact hnd.1 (hsupp_bs x hx a h)
    have hnd_map : ((subsetMasks bs).map (fun x => x ||| (1 <<< a))).Nodup := by
      rw [List.nodup_map_iff_inj_on hnd_bs]
      intro x hx y hy heq
      apply Nat.eq_of_testBit_eq
      intro b
      by_cases hba : b = a
      · subst hba; rw [hnot_a x hx, hnot_a y hy]
      · have := congrArg (fun z => z.testBit b) heq
        simp only [Nat.testBit_or, testBit_one_shiftLeft_ne hba, Bool.or_false] at this
        exact this
    have hdisj : ∀ x ∈ subsetMasks bs, ∀ y ∈ (subsetMasks bs).map (fun z => z ||| (1 <<< a)), x ≠ y := by
      intro x hx y hy heq
      rcases List.mem_map.mp hy with ⟨z, _, rfl⟩
      have := congrArg (fun t => t.testBit a) heq
      simp [hnot_a x hx] at this
    refine ⟨List.nodup_append.mpr ⟨hnd_bs, hnd_map, hdisj⟩, ?_⟩
    intro x hx b hb
    simp only [subsetMasks, List.mem_append, List.mem_map] at hx
    rcases hx with hx | ⟨z, hz, rfl⟩
    · exact List.mem_cons_of_mem a (hsupp_bs x hx b hb)
    · simp only [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft_eq] at hb
      rcases hb with hzb | hab
      · exact List.mem_cons_of_mem a (hsupp_bs z hz b hzb)
      · subst hab; exact List.mem_cons_self

lemma subsetMasks_exists_unique {L : List ℕ} (hnd : L.Nodup) (P : ℕ → Bool) :
    ∃! x, x ∈ subsetMasks L ∧ ∀ b ∈ L, x.testBit b = P b := by
  induction L with
  | nil =>
    refine ⟨0, ⟨by simp [subsetMasks], fun _ h => by simp at h⟩, fun y ⟨hy, _⟩ => ?_⟩
    simp [subsetMasks] at hy; exact hy
  | cons a bs ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨x₀, ⟨hx₀, hpx₀⟩, huniq⟩ := ih hnd.2
    have hnot_a : ∀ y ∈ subsetMasks bs, y.testBit a = false := by
      intro y hy
      by_contra h
      simp only [Bool.not_eq_false] at h
      exact hnd.1 ((subsetMasks_nodup hnd.2).2 y hy a h)
    cases hPa : P a
    · refine ⟨x₀, ⟨by simp [subsetMasks, hx₀], fun b hb => ?_⟩, ?_⟩
      · rcases List.mem_cons.mp hb with rfl | hb'
        · rw [hnot_a x₀ hx₀, hPa]
        · exact hpx₀ b hb'
      · rintro y ⟨hy, hpy⟩
        simp only [subsetMasks, List.mem_append, List.mem_map] at hy
        rcases hy with hy | ⟨z, hz, rfl⟩
        · exact huniq y ⟨hy, fun b hb => hpy b (List.mem_cons_of_mem a hb)⟩
        · have := hpy a List.mem_cons_self
          simp [hPa] at this
    · refine ⟨x₀ ||| (1 <<< a), ⟨by simp [subsetMasks]; right; exact ⟨x₀, hx₀, rfl⟩, fun b hb => ?_⟩, ?_⟩
      · rcases List.mem_cons.mp hb with rfl | hb'
        · simp [hPa]
        · have hba : b ≠ a := fun h => hnd.1 (h ▸ hb')
          simp only [Nat.testBit_or, testBit_one_shiftLeft_ne hba, Bool.or_false]
          exact hpx₀ b hb'
      · rintro y ⟨hy, hpy⟩
        simp only [subsetMasks, List.mem_append, List.mem_map] at hy
        rcases hy with hy | ⟨z, hz, rfl⟩
        · have := hpy a List.mem_cons_self
          rw [hnot_a y hy, hPa] at this
          exact absurd this (by decide)
        · congr 1
          apply huniq z
          refine ⟨hz, fun b hb => ?_⟩
          have hba : b ≠ a := fun h => hnd.1 (h ▸ hb)
          have := hpy b (List.mem_cons_of_mem a hb)
          simp only [Nat.testBit_or, testBit_one_shiftLeft_ne hba, Bool.or_false] at this
          exact this

lemma crossPairs_nodup {k m : ℕ} (hkm6 : k + 2 * m ≤ 6) : (crossPairs k m).Nodup := by
  unfold crossPairs
  rw [List.nodup_flatMap]
  refine ⟨fun di hdi => ?_, ?_⟩
  · rw [List.mem_range] at hdi
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro dj1 h1 dj2 h2 heq
    rw [List.mem_range] at h1 h2
    rcases pairIdx_injective_unordered (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) heq with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_range]
    intro x hx1 hx2
    rw [List.mem_map] at hx1 hx2
    rcases hx1 with ⟨dj1, h1, rfl⟩
    rcases hx2 with ⟨dj2, h2, heq⟩
    rw [List.mem_range] at h1 h2
    simp only [List.length_range] at hi hj
    rcases pairIdx_injective_unordered (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) heq with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

lemma mem_crossPairs_iff {k m p : ℕ} :
    p ∈ crossPairs k m ↔ ∃ di < m, ∃ dj < m, pairIdx (k + di) (k + m + dj) = p := by
  simp [crossPairs]

end WithFintypeDecEq

/-- Non-dependent extension of a root map `u : Fin k → V` by `a : Fin m → V`. -/
def extendRoot {k m : ℕ} (u : Fin k → V) (a : Fin m → V) : Fin (k + m) → V :=
  fun i => if h : i.1 < k then u ⟨i.1, h⟩ else a ⟨i.1 - k, by omega⟩

/-- Non-dependent gluing of a root map `u : Fin k → V` with two wings `a, b : Fin m → V`. -/
def glueRoot {k m : ℕ} (u : Fin k → V) (a b : Fin m → V) : Fin (k + 2 * m) → V :=
  fun i =>
    if h1 : i.1 < k then u ⟨i.1, h1⟩
    else if h2 : i.1 < k + m then a ⟨i.1 - k, by omega⟩
    else b ⟨i.1 - (k + m), by omega⟩

lemma markW_glueRoot_left {k m e : ℕ} (hkm6 : k + 2 * m ≤ 6) (he : e < sizeAt (k + m))
    (w : Sym2 V → ℝ) (u : Fin k → V) (a b : Fin m → V) :
    markW w (glueRoot u a b) e = markW w (extendRoot u a) e := by
  have he2 : e < sizeAt (k + 2 * m) := lt_of_lt_of_le he (sizeAt_mono (by omega))
  rw [markW_eq hkm6 he2, markW_eq (by omega) he]
  rcases pairEnd_lt_of_lt_sizeAt (by omega) he with ⟨h1, h2, _⟩
  congr 1; congr 1
  · unfold glueRoot extendRoot; dsimp only
    by_cases hk : (pairEnd e).1 < k
    · simp only [hk, ↓reduceDIte]
    · simp only [hk, show (pairEnd e).1 < k + m by omega, ↓reduceDIte]
  · unfold glueRoot extendRoot; dsimp only
    by_cases hk : (pairEnd e).2 < k
    · simp only [hk, ↓reduceDIte]
    · simp only [hk, h2, ↓reduceDIte]

lemma markW_glueRoot_right {k m e : ℕ} (hkm6 : k + 2 * m ≤ 6) (he : e < sizeAt (k + m))
    (w : Sym2 V → ℝ) (u : Fin k → V) (a b : Fin m → V) :
    markW w (glueRoot u a b) (liftPair k m e) = markW w (extendRoot u b) e := by
  rcases pairEnd_lt_of_lt_sizeAt (by omega : k + m ≤ 6) he with ⟨h1, h2, _⟩
  have hl1 : liftVert k m (pairEnd e).1 < k + 2 * m := by unfold liftVert; split_ifs <;> omega
  have hl2 : liftVert k m (pairEnd e).2 < k + 2 * m := by unfold liftVert; split_ifs <;> omega
  have hlne : liftVert k m (pairEnd e).1 ≠ liftVert k m (pairEnd e).2 :=
    fun heq => by have := liftVert_inj (by omega) h2 heq; omega
  have he_lt : liftPair k m e < sizeAt (k + 2 * m) := pairIdx_lt_sizeAt hl1 hl2 hlne
  rw [markW_eq hkm6 he_lt, markW_eq (by omega) he]
  have hpe := pairEnd_pairIdx (by omega : liftVert k m (pairEnd e).1 < 6)
    (by omega : liftVert k m (pairEnd e).2 < 6) hlne
  have hlt : liftVert k m (pairEnd e).1 < liftVert k m (pairEnd e).2 := by
    unfold liftVert; split_ifs <;> omega
  simp only [hlt, ↓reduceIte] at hpe
  have hfst : (pairEnd (liftPair k m e)).1 = liftVert k m (pairEnd e).1 := by
    unfold liftPair; rw [hpe]
  have hsnd : (pairEnd (liftPair k m e)).2 = liftVert k m (pairEnd e).2 := by
    unfold liftPair; rw [hpe]
  congr 1; congr 1
  · unfold glueRoot extendRoot liftVert at *
    dsimp only; simp only [hfst]
    split_ifs <;> (try omega) <;> first | rfl | (congr 1; apply Fin.ext; dsimp only; omega)
  · unfold glueRoot extendRoot liftVert at *
    dsimp only; simp only [hsnd]
    split_ifs <;> (try omega) <;> first | rfl | (congr 1; apply Fin.ext; dsimp only; omega)

section WithFintypeDecEq2

variable [Fintype V] [DecidableEq V]

/-- Exact gluing identity for two flags sharing the same root mask on `k` vertices (`eq:xsquare`). -/
lemma Xsum_glue_eq_dot {G : SimpleGraph V} [DecidableRel G.Adj] (w : Sym2 V → ℝ)
    {k m g₁ e₁ g₂ e₂ : ℕ} (hk1 : 1 ≤ k) (hkm2 : 2 ≤ k + m) (hkm6 : k + 2 * m ≤ 6)
    (hg₁ : g₁ < 1 <<< sizeAt (k + m)) (_hg₂ : g₂ < 1 <<< sizeAt (k + m))
    (he₁ : e₁ < sizeAt (k + m)) (he₂ : e₂ < sizeAt (k + m))
    (hcore : (g₁ &&& ((1 <<< sizeAt k) - 1)) = (g₂ &&& ((1 <<< sizeAt k) - 1))) :
    let f : ℕ → ℕ → (Fin k → V) → ℝ := fun g e u =>
      ∑ a : Fin m → V, if IsInducedMap G (k + m) g (extendRoot u a) then markW w (extendRoot u a) e else 0
    ((crossMasks k m).map (fun extra =>
        Xsum G w (k + 2 * m) (g₁ ||| liftMask k m g₂ ||| extra) e₁ (liftPair k m e₂))).sum =
      ∑ u : Fin k → V, f g₁ e₁ u * f g₂ e₂ u := by
  intro f
  have hnd_cp : (crossPairs k m).Nodup := crossPairs_nodup hkm6
  have hnd_cm : (crossMasks k m).Nodup := (subsetMasks_nodup hnd_cp).1
  have hsupp_cm : ∀ extra ∈ crossMasks k m, ∀ b, extra.testBit b = true → b ∈ crossPairs k m :=
    (subsetMasks_nodup hnd_cp).2
  rw [← List.sum_toFinset _ hnd_cm]
  have hcore_tb : ∀ b < sizeAt k, g₁.testBit b = g₂.testBit b := by
    intro b hb
    have h := congrArg (fun x => x.testBit b) hcore
    simp only [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
      decide_eq_true hb, Bool.and_true] at h
    exact h
  have hg₁_hi : ∀ b ≥ sizeAt (k + m), g₁.testBit b = false := by
    intro b hb
    apply testBit_false_of_lt_pow
    rw [Nat.shiftLeft_eq, one_mul] at hg₁
    exact lt_of_lt_of_le hg₁ (Nat.pow_le_pow_right (by omega) hb)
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
  -- Swap sum over `extra` and sum over `ψ`, then reindex `ψ` via `decomp`:
  unfold Xsum
  rw [Finset.sum_comm]
  have hreidx : (∑ ψ : Fin (k + 2 * m) → V,
        ∑ extra ∈ (crossMasks k m).toFinset,
          if IsInducedMap G (k + 2 * m) (g₁ ||| liftMask k m g₂ ||| extra) ψ
          then markW w ψ e₁ * markW w ψ (liftPair k m e₂) else 0) =
      ∑ u : Fin k → V, ∑ a : Fin m → V, ∑ b : Fin m → V,
        ∑ extra ∈ (crossMasks k m).toFinset,
          if IsInducedMap G (k + 2 * m) (g₁ ||| liftMask k m g₂ ||| extra) (glueRoot u a b)
          then markW w (extendRoot u a) e₁ * markW w (extendRoot u b) e₂ else 0 := by
    simp_rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv decomp _ _ ?_
    intro ψ
    have hψ : glueRoot (decomp ψ).1 (decomp ψ).2.1 (decomp ψ).2.2 = ψ := decomp.left_inv ψ
    apply Finset.sum_congr rfl
    intro extra _
    rw [hψ, ← markW_glueRoot_left hkm6 he₁, ← markW_glueRoot_right hkm6 he₂, hψ]
  rw [hreidx]
  -- Expand RHS `∑ u, f g₁ e₁ u * f g₂ e₂ u` to triple sum over `u, a, b`:
  have hrhs : (∑ u : Fin k → V, f g₁ e₁ u * f g₂ e₂ u) =
      ∑ u : Fin k → V, ∑ a : Fin m → V, ∑ b : Fin m → V,
        if IsInducedMap G (k + m) g₁ (extendRoot u a) ∧ IsInducedMap G (k + m) g₂ (extendRoot u b)
        then markW w (extendRoot u a) e₁ * markW w (extendRoot u b) e₂ else 0 := by
    apply Finset.sum_congr rfl; intro u _
    dsimp only [f]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    by_cases h1 : IsInducedMap G (k + m) g₁ (extendRoot u a) <;>
      by_cases h2 : IsInducedMap G (k + m) g₂ (extendRoot u b) <;>
      simp [h1, h2]
  rw [hrhs]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  -- Helper characterization of `IsInducedMap (g₁ ||| liftMask g₂ ||| extra) (glueRoot u a b)`:
  have hchar : ∀ extra ∈ crossMasks k m,
      IsInducedMap G (k + 2 * m) (g₁ ||| liftMask k m g₂ ||| extra) (glueRoot u a b) ↔
      IsInducedMap G (k + m) g₁ (extendRoot u a) ∧
      IsInducedMap G (k + m) g₂ (extendRoot u b) ∧
      ∀ (di dj : Fin m),
        G.Adj (a di) (b dj) ↔ extra.testBit (pairIdx (k + di.1) (k + m + dj.1)) = true := by
    intro extra hextra
    have hex_left : ∀ x y, x < k + m → y < k + m → x ≠ y → extra.testBit (pairIdx x y) = false := by
      intro x y hx hy hne
      by_contra h; simp only [Bool.not_eq_false] at h
      exact hcp_not_left _ (hsupp_cm extra hextra _ h) x y hx hy hne rfl
    have hex_right : ∀ x y, x < k + m → y < k + m → x ≠ y →
        extra.testBit (pairIdx (liftVert k m x) (liftVert k m y)) = false := by
      intro x y hx hy hne
      by_contra h; simp only [Bool.not_eq_false] at h
      exact hcp_not_right _ (hsupp_cm extra hextra _ h) x y hx hy hne rfl
    have hmask_left : ∀ x y : Fin (k + m),
        hasEdge (g₁ ||| liftMask k m g₂ ||| extra) x.1 y.1 = hasEdge g₁ x.1 y.1 := by
      intro x y
      apply Bool.eq_iff_iff.mpr
      rw [hasEdge_iff_testBit, hasEdge_iff_testBit]
      by_cases hxy : x.1 = y.1
      · simp [hxy]
      · simp only [hxy, ne_eq, not_false_eq_true, true_and, Nat.testBit_or,
          hex_left x.1 y.1 x.2 y.2 hxy, Bool.or_false]
        by_cases hlt : x.1 < k ∧ y.1 < k
        · have hlx : liftVert k m x.1 = x.1 := by unfold liftVert; simp only [hlt.1, ↓reduceIte]
          have hly : liftVert k m y.1 = y.1 := by unfold liftVert; simp only [hlt.2, ↓reduceIte]
          have hlm := liftMask_testBit_eq (g := g₂) hkm6 x.2 y.2 hxy
          rw [hlx, hly] at hlm
          rw [hlm, ← hcore_tb (pairIdx x.1 y.1) (pairIdx_lt_sizeAt hlt.1 hlt.2 hxy)]
          simp
        · have hbig : k ≤ x.1 ∨ k ≤ y.1 := by omega
          rw [liftMask_testBit_false_left hkm6 x.2 y.2 hxy hbig]
          simp
    have hmask_right : ∀ x y : Fin (k + m),
        hasEdge (g₁ ||| liftMask k m g₂ ||| extra) (liftVert k m x.1) (liftVert k m y.1) =
          hasEdge g₂ x.1 y.1 := by
      intro x y
      apply Bool.eq_iff_iff.mpr
      rw [hasEdge_iff_testBit, hasEdge_iff_testBit]
      by_cases hxy : x.1 = y.1
      · simp [hxy]
      · have hlne : liftVert k m x.1 ≠ liftVert k m y.1 := fun h => hxy (liftVert_inj x.2 y.2 h)
        simp only [hxy, hlne, ne_eq, not_false_eq_true, true_and, Nat.testBit_or,
          hex_right x.1 y.1 x.2 y.2 hxy, Bool.or_false, liftMask_testBit_eq hkm6 x.2 y.2 hxy]
        by_cases hlt : x.1 < k ∧ y.1 < k
        · have hlx : liftVert k m x.1 = x.1 := by unfold liftVert; simp only [hlt.1, ↓reduceIte]
          have hly : liftVert k m y.1 = y.1 := by unfold liftVert; simp only [hlt.2, ↓reduceIte]
          rw [hlx, hly, hcore_tb (pairIdx x.1 y.1) (pairIdx_lt_sizeAt hlt.1 hlt.2 hxy)]
          simp
        · have hbig : k + m ≤ liftVert k m x.1 ∨ k + m ≤ liftVert k m y.1 := by
            unfold liftVert; split_ifs <;> omega
          have hge : sizeAt (k + m) ≤ pairIdx (liftVert k m x.1) (liftVert k m y.1) := by
            unfold pairIdx sizeAt
            split_ifs with hlt2
            · have : k + m ≤ liftVert k m y.1 := by rcases hbig with h | h <;> omega
              have hle : (k + m) * (k + m - 1) ≤ liftVert k m y.1 * (liftVert k m y.1 - 1) :=
                Nat.mul_le_mul (by omega) (by omega)
              have hdiv := Nat.div_le_div_right (c := 2) hle
              omega
            · have : k + m ≤ liftVert k m x.1 := by rcases hbig with h | h <;> omega
              have hle : (k + m) * (k + m - 1) ≤ liftVert k m x.1 * (liftVert k m x.1 - 1) :=
                Nat.mul_le_mul (by omega) (by omega)
              have hdiv := Nat.div_le_div_right (c := 2) hle
              omega
          rw [hg₁_hi _ hge]
          simp
    have hmask_cross : ∀ (di dj : Fin m),
        hasEdge (g₁ ||| liftMask k m g₂ ||| extra) (k + di.1) (k + m + dj.1) =
          extra.testBit (pairIdx (k + di.1) (k + m + dj.1)) := by
      intro di dj
      apply Bool.eq_iff_iff.mpr
      rw [hasEdge_iff_testBit]
      have hne : k + di.1 ≠ k + m + dj.1 := by omega
      have hge : sizeAt (k + m) ≤ pairIdx (k + di.1) (k + m + dj.1) := by
        unfold pairIdx sizeAt
        simp only [show k + di.1 < k + m + dj.1 by omega, ↓reduceIte]
        have hle : (k + m) * (k + m - 1) ≤ (k + m + dj.1) * (k + m + dj.1 - 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have hdiv := Nat.div_le_div_right (c := 2) hle
        omega
      have hlm0 : (liftMask k m g₂).testBit (pairIdx (k + di.1) (k + m + dj.1)) = false :=
        liftMask_testBit_false_cross hkm6 (by omega) (by omega) (by omega) (by omega)
      simp only [hne, ne_eq, not_false_eq_true, true_and, Nat.testBit_or,
        hg₁_hi _ hge, hlm0, Bool.false_or]
    have hgl_l : ∀ x : Fin (k + m), glueRoot u a b ⟨x.1, by omega⟩ = extendRoot u a x := by
      intro x; unfold glueRoot extendRoot; dsimp only
      split_ifs <;> first | rfl | omega
    have hgl_r : ∀ x : Fin (k + m),
        glueRoot u a b ⟨liftVert k m x.1, by unfold liftVert; split_ifs <;> omega⟩ = extendRoot u b x := by
      intro x; unfold glueRoot extendRoot liftVert; dsimp only
      split_ifs <;> (try omega) <;> first | rfl | (congr 1; apply Fin.ext; dsimp only; omega)
    constructor
    · intro him
      refine ⟨fun x y => ?_, fun x y => ?_, fun di dj => ?_⟩
      · have h := him ⟨x.1, by omega⟩ ⟨y.1, by omega⟩
        rw [hgl_l x, hgl_l y, hmask_left x y] at h; exact h
      · have h := him ⟨liftVert k m x.1, by unfold liftVert; split_ifs <;> omega⟩
          ⟨liftVert k m y.1, by unfold liftVert; split_ifs <;> omega⟩
        rw [hgl_r x, hgl_r y, hmask_right x y] at h; exact h
      · have h := him ⟨k + di.1, by omega⟩ ⟨k + m + dj.1, by omega⟩
        have ha_eq : glueRoot u a b ⟨k + di.1, by omega⟩ = a di := by
          unfold glueRoot; dsimp only
          simp only [show ¬ (k + di.1 < k) by omega, show k + di.1 < k + m by omega, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
        have hb_eq : glueRoot u a b ⟨k + m + dj.1, by omega⟩ = b dj := by
          unfold glueRoot; dsimp only
          simp only [show ¬ (k + m + dj.1 < k) by omega, show ¬ (k + m + dj.1 < k + m) by omega, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
        rw [ha_eq, hb_eq, hmask_cross di dj] at h; exact h
    · rintro ⟨h1, h2, hcross⟩ p q
      by_cases hp : p.1 < k + m <;> by_cases hq : q.1 < k + m
      · have h := h1 ⟨p.1, hp⟩ ⟨q.1, hq⟩
        rw [← hgl_l ⟨p.1, hp⟩, ← hgl_l ⟨q.1, hq⟩, ← hmask_left ⟨p.1, hp⟩ ⟨q.1, hq⟩] at h
        exact h
      · by_cases hp_k : p.1 < k
        · let px : Fin (k + m) := ⟨p.1, by omega⟩
          let qx : Fin (k + m) := ⟨q.1 - m, by omega⟩
          have h := h2 px qx
          have hpl : liftVert k m px.1 = p.1 := by unfold liftVert; dsimp only [px]; simp only [hp_k, ↓reduceIte]
          have hql : liftVert k m qx.1 = q.1 := by
            unfold liftVert; dsimp only [qx]; simp only [show ¬ (q.1 - m < k) by omega, ↓reduceIte]; omega
          have hglp : extendRoot u b px = glueRoot u a b p := by
            rw [← hgl_r px]; congr 1; exact Fin.ext hpl
          have hglq : extendRoot u b qx = glueRoot u a b q := by
            rw [← hgl_r qx]; congr 1; exact Fin.ext hql
          rw [hglp, hglq, ← hmask_right px qx, hpl, hql] at h; exact h
        · let di : Fin m := ⟨p.1 - k, by omega⟩
          let dj : Fin m := ⟨q.1 - (k + m), by omega⟩
          have h := hcross di dj
          have hp_eq : k + di.1 = p.1 := by dsimp [di]; omega
          have hq_eq : k + m + dj.1 = q.1 := by dsimp [dj]; omega
          have hglp : glueRoot u a b p = a di := by
            unfold glueRoot; simp only [hp_k, hp, ↓reduceDIte]; rfl
          have hglq : glueRoot u a b q = b dj := by
            unfold glueRoot; simp only [show ¬ (q.1 < k) by omega, hq, ↓reduceDIte]; rfl
          rw [hglp, hglq, ← hp_eq, ← hq_eq, hmask_cross di dj]
          exact h
      · by_cases hq_k : q.1 < k
        · let px : Fin (k + m) := ⟨p.1 - m, by omega⟩
          let qx : Fin (k + m) := ⟨q.1, by omega⟩
          have h := h2 px qx
          have hpl : liftVert k m px.1 = p.1 := by
            unfold liftVert; dsimp only [px]; simp only [show ¬ (p.1 - m < k) by omega, ↓reduceIte]; omega
          have hql : liftVert k m qx.1 = q.1 := by unfold liftVert; dsimp only [qx]; simp only [hq_k, ↓reduceIte]
          have hglp : extendRoot u b px = glueRoot u a b p := by
            rw [← hgl_r px]; congr 1; exact Fin.ext hpl
          have hglq : extendRoot u b qx = glueRoot u a b q := by
            rw [← hgl_r qx]; congr 1; exact Fin.ext hql
          rw [hglp, hglq, ← hmask_right px qx, hpl, hql] at h; exact h
        · let di : Fin m := ⟨q.1 - k, by omega⟩
          let dj : Fin m := ⟨p.1 - (k + m), by omega⟩
          have h := hcross di dj
          have hq_eq : k + di.1 = q.1 := by dsimp [di]; omega
          have hp_eq : k + m + dj.1 = p.1 := by dsimp [dj]; omega
          have hglq : glueRoot u a b q = a di := by
            unfold glueRoot; simp only [hq_k, hq, ↓reduceDIte]; rfl
          have hglp : glueRoot u a b p = b dj := by
            unfold glueRoot; simp only [show ¬ (p.1 < k) by omega, hp, ↓reduceDIte]; rfl
          rw [SimpleGraph.adj_comm, hglp, hglq, hasEdge_symm, ← hq_eq, ← hp_eq, hmask_cross di dj]
          exact h
      · let px : Fin (k + m) := ⟨p.1 - m, by omega⟩
        let qx : Fin (k + m) := ⟨q.1 - m, by omega⟩
        have h := h2 px qx
        have hpl : liftVert k m px.1 = p.1 := by
          unfold liftVert; dsimp only [px]; simp only [show ¬ (p.1 - m < k) by omega, ↓reduceIte]; omega
        have hql : liftVert k m qx.1 = q.1 := by
          unfold liftVert; dsimp only [qx]; simp only [show ¬ (q.1 - m < k) by omega, ↓reduceIte]; omega
        have hglp : extendRoot u b px = glueRoot u a b p := by
          rw [← hgl_r px]; congr 1; exact Fin.ext hpl
        have hglq : extendRoot u b qx = glueRoot u a b q := by
          rw [← hgl_r qx]; congr 1; exact Fin.ext hql
        rw [hglp, hglq, ← hmask_right px qx, hpl, hql] at h; exact h
  by_cases hboth : IsInducedMap G (k + m) g₁ (extendRoot u a) ∧ IsInducedMap G (k + m) g₂ (extendRoot u b)
  · simp only [hboth]
    -- Unique `extra₀ ∈ crossMasks k m` matching cross adjacencies between `a` and `b`!
    let P : ℕ → Bool := fun p =>
      let (x, y) := pairEnd p
      if h : k ≤ x ∧ x < k + m ∧ k + m ≤ y ∧ y < k + 2 * m
      then decide (G.Adj (a ⟨x - k, by omega⟩) (b ⟨y - (k + m), by omega⟩))
      else false
    obtain ⟨extra₀, ⟨hex₀_mem, hex₀_spec⟩, hex₀_uniq⟩ := subsetMasks_exists_unique hnd_cp P
    have hP_eval : ∀ (di dj : Fin m),
        P (pairIdx (k + di.1) (k + m + dj.1)) = decide (G.Adj (a di) (b dj)) := by
      intro di dj
      dsimp only [P]
      rw [pairEnd_pairIdx (by omega) (by omega) (by omega)]
      simp only [show k + di.1 < k + m + dj.1 by omega, ↓reduceIte]
      have hcond : k ≤ k + di.1 ∧ k + di.1 < k + m ∧ k + m ≤ k + m + dj.1 ∧ k + m + dj.1 < k + 2 * m := by omega
      simp only [hcond, true_and, ↓reduceDIte]
      have h1 : (⟨k + di.1 - k, by omega⟩ : Fin m) = di := Fin.ext (by dsimp only; omega)
      have h2 : (⟨k + m + dj.1 - (k + m), by omega⟩ : Fin m) = dj := Fin.ext (by dsimp only; omega)
      rw [h1, h2]
    rw [Finset.sum_eq_single extra₀]
    · have him0 : IsInducedMap G (k + 2 * m) (g₁ ||| liftMask k m g₂ ||| extra₀) (glueRoot u a b) := by
        rw [hchar extra₀ hex₀_mem]
        refine ⟨hboth.1, hboth.2, fun di dj => ?_⟩
        rw [hex₀_spec _ (mem_crossPairs_iff.mpr ⟨di.1, di.2, dj.1, dj.2, rfl⟩), hP_eval di dj]
        simp
      simp only [him0, ↓reduceIte]
      rfl
    · intro extra hextra hne
      rw [List.mem_toFinset] at hextra
      have hnot_im : ¬ IsInducedMap G (k + 2 * m) (g₁ ||| liftMask k m g₂ ||| extra) (glueRoot u a b) := by
        intro him
        apply hne
        apply hex₀_uniq extra
        refine ⟨hextra, fun p hp => ?_⟩
        rcases mem_crossPairs_iff.mp hp with ⟨di, hdi, dj, hdj, rfl⟩
        rw [hP_eval ⟨di, hdi⟩ ⟨dj, hdj⟩]
        exact Bool.eq_iff_iff.mpr (by
          rw [decide_eq_true_iff]
          exact (((hchar extra hextra).mp him).2.2 ⟨di, hdi⟩ ⟨dj, hdj⟩).symm)
      simp only [hnot_im, ↓reduceIte]
    · intro hnot; exact absurd (List.mem_toFinset.mpr hex₀_mem) hnot
  · simp only [hboth, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro extra hextra
    rw [List.mem_toFinset] at hextra
    have hnot_im : ¬ IsInducedMap G (k + 2 * m) (g₁ ||| liftMask k m g₂ ||| extra) (glueRoot u a b) :=
      fun him => hboth ⟨((hchar extra hextra).mp him).1, ((hchar extra hextra).mp him).2.1⟩
    simp only [hnot_im, ↓reduceIte]

/-- Full PSD square-family inequality (`eq:xsquare`), matching `scripts/induced_c5/verify.py`
lines 106–138 including symmetric `j ≤ i` doubling! -/
lemma X_square {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} {w : Sym2 V → ℝ} {Z : ℝ}
    (hZ : 0 < Z) {k m : ℕ} (hk1 : 1 ≤ k) (hkm2 : 2 ≤ k + m) (hkm6 : k + 2 * m ≤ 6)
    (flags : List (ℕ × ℕ)) (vecs : List (List ℤ))
    (hflags : ∀ fl ∈ flags, fl.1 < 1 <<< sizeAt (k + m) ∧ fl.2 < sizeAt (k + m))
    (hcore : ∀ fl₁ ∈ flags, ∀ fl₂ ∈ flags,
      (fl₁.1 &&& ((1 <<< sizeAt k) - 1)) = (fl₂.1 &&& ((1 <<< sizeAt k) - 1)))
    (_hvecs : ∀ row ∈ vecs, row.length = flags.length) :
    0 ≤ ∑ i : Fin flags.length, ∑ j : Fin (i.1 + 1),
      let coef : ℤ := (if j.1 = i.1 then 1 else 2) *
        (vecs.map (fun row => row.getD i.1 0 * row.getD j.1 0)).sum
      (coef : ℝ) *
        ((crossMasks k m).map (fun extra =>
          X G Δ w Z (k + 2 * m)
            ((flags.get i).1 ||| liftMask k m (flags.get ⟨j.1, by omega⟩).1 ||| extra)
            (flags.get i).2 (liftPair k m (flags.get ⟨j.1, by omega⟩).2))).sum := by
  let f : Fin flags.length → (Fin k → V) → ℝ := fun i u =>
    ∑ a : Fin m → V,
      if IsInducedMap G (k + m) (flags.get i).1 (extendRoot u a)
      then markW w (extendRoot u a) (flags.get i).2 else 0
  let T : Fin flags.length → Fin flags.length → ℝ := fun i j =>
    ((crossMasks k m).map (fun extra =>
      X G Δ w Z (k + 2 * m)
        ((flags.get i).1 ||| liftMask k m (flags.get j).1 ||| extra)
        (flags.get i).2 (liftPair k m (flags.get j).2))).sum
  have hT_eq : ∀ i j : Fin flags.length,
      T i j = (∑ u : Fin k → V, f i u * f j u) / (2 * Z * (Δ : ℝ) ^ (k + 2 * m - 2)) := by
    intro i j
    have hi := hflags (flags.get i) (List.get_mem _ i)
    have hj := hflags (flags.get j) (List.get_mem _ j)
    have hc := hcore _ (List.get_mem _ i) _ (List.get_mem _ j)
    have hg := Xsum_glue_eq_dot (G := G) w hk1 hkm2 hkm6 hi.1 hj.1 hi.2 hj.2 hc
    dsimp only [T, X]
    have hdiv : ∀ (L : List ℕ) (g : ℕ → ℝ) (c : ℝ),
        (L.map (fun x => g x / c)).sum = (L.map g).sum / c := by
      intro L g c
      induction L with
      | nil => simp
      | cons x xs ih => simp [ih, add_div]
    rw [hdiv, hg]
  have hT_symm : ∀ i j : Fin flags.length, T i j = T j i := by
    intro i j; rw [hT_eq i j, hT_eq j i]
    congr 1; apply Finset.sum_congr rfl; intro u _; ring
  -- Rewrite upper-triangular doubled sum as full square sum `∑ row ∈ vecs, ∑ i, ∑ j, row[i] * row[j] * T i j`:
  have hsym_sum : ∀ (M : Fin flags.length → Fin flags.length → ℝ),
      (∀ i j, M i j = M j i) →
      (∑ i : Fin flags.length, ∑ j : Fin (i.1 + 1), (if j.1 = i.1 then (1 : ℝ) else 2) * M i ⟨j.1, by omega⟩) =
        ∑ i : Fin flags.length, ∑ j : Fin flags.length, M i j := by
    intro M hM
    -- Split `∑ i, ∑ j` into `j.1 < i.1`, `j.1 = i.1`, `i.1 < j.1`
    have hsplit : ∀ i : Fin flags.length,
        (∑ j : Fin (i.1 + 1), (if j.1 = i.1 then (1 : ℝ) else 2) * M i ⟨j.1, by omega⟩) =
        M i i + 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin flags.length => j.1 < i.1), M i j := by
      intro i
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ↓reduceIte, one_mul, Fin.eta]
      rw [add_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun (j : Fin i.1) _ => (⟨j.1, by omega⟩ : Fin flags.length)) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
      · intro j₁ _ j₂ _ h
        have hv := congrArg Fin.val h
        exact Fin.ext (by simpa using hv)
      · intro j hj; rw [Finset.mem_filter] at hj
        exact ⟨⟨j.1, hj.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro j _; simp only [show j.1 ≠ i.1 by omega, ↓reduceIte]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, two_mul]
    have hswap : (∑ i : Fin flags.length, ∑ j ∈ Finset.univ.filter (fun j : Fin flags.length => j.1 < i.1), M i j) =
        ∑ i : Fin flags.length, ∑ j ∈ Finset.univ.filter (fun j : Fin flags.length => i.1 < j.1), M i j := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      rw [hM i j]
    conv_lhs => arg 2; arg 1; rw [hswap]
    rw [← add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    have hpart : (∑ j : Fin flags.length, M i j) =
        M i i +
        (∑ j ∈ Finset.univ.filter (fun j : Fin flags.length => i.1 < j.1), M i j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin flags.length => j.1 < i.1), M i j) := by
      have hdiag : M i i = ∑ j : Fin flags.length, if j = i then M i j else 0 := by
        simp
      simp_rw [Finset.sum_filter]
      rw [hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      by_cases h1 : j = i
      · subst h1; simp
      · have hne : j.1 ≠ i.1 := fun h => h1 (Fin.ext h)
        by_cases h2 : i.1 < j.1
        · have h3 : ¬ (j.1 < i.1) := by omega
          simp [h1, h2, h3]
        · have h3 : j.1 < i.1 := by omega
          simp [h1, h2, h3]
    linarith [hpart]
  -- Apply `hsym_sum` to `M i j = (∑ row ∈ vecs, row[i] * row[j]) * T i j`:
  let M : Fin flags.length → Fin flags.length → ℝ := fun i j =>
    (((vecs.map (fun row => row.getD i.1 0 * row.getD j.1 0)).sum : ℤ) : ℝ) * T i j
  have hM_symm : ∀ i j, M i j = M j i := by
    intro i j
    dsimp only [M]
    rw [hT_symm i j]
    congr 1; congr 1
    have hmap : vecs.map (fun row => row.getD i.1 0 * row.getD j.1 0) =
        vecs.map (fun row => row.getD j.1 0 * row.getD i.1 0) :=
      List.map_congr_left (fun row _ => mul_comm _ _)
    rw [hmap]
  have hlhs_eq : (∑ i : Fin flags.length, ∑ j : Fin (i.1 + 1),
        (((if j.1 = i.1 then 1 else 2) *
          (vecs.map (fun row => row.getD i.1 0 * row.getD j.1 0)).sum : ℤ) : ℝ) *
          T i ⟨j.1, by omega⟩) =
      ∑ i : Fin flags.length, ∑ j : Fin flags.length, M i j := by
    rw [← hsym_sum M hM_symm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    dsimp only [M]
    split_ifs <;> push_cast <;> ring
  change 0 ≤ ∑ i : Fin flags.length, ∑ j : Fin (i.1 + 1),
      (((if j.1 = i.1 then 1 else 2) *
        (vecs.map (fun row => row.getD i.1 0 * row.getD j.1 0)).sum : ℤ) : ℝ) *
        T i ⟨j.1, by omega⟩
  rw [hlhs_eq]
  -- Swap sum over `vecs` to outside and express each row as a sum of squares over `u`:
  have hrow_sum : ∀ (vs : List (List ℤ)),
      (∑ i : Fin flags.length, ∑ j : Fin flags.length,
        (((vs.map (fun row => row.getD i.1 0 * row.getD j.1 0)).sum : ℤ) : ℝ) * T i j) =
      (vs.map (fun row =>
        (∑ u : Fin k → V, (∑ i : Fin flags.length, (row.getD i.1 0 : ℝ) * f i u) ^ 2) /
          (2 * Z * (Δ : ℝ) ^ (k + 2 * m - 2)))).sum := by
    intro vs
    induction vs with
    | nil => simp
    | cons row rest ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul]
      have hsplitM : (∑ i : Fin flags.length, ∑ j : Fin flags.length,
          ((row.getD i.1 0 : ℝ) * (row.getD j.1 0 : ℝ) +
            (((rest.map (fun r => r.getD i.1 0 * r.getD j.1 0)).sum : ℤ) : ℝ)) * T i j) =
          (∑ i : Fin flags.length, ∑ j : Fin flags.length,
            ((row.getD i.1 0 : ℝ) * (row.getD j.1 0 : ℝ)) * T i j) +
          (∑ i : Fin flags.length, ∑ j : Fin flags.length,
            (((rest.map (fun r => r.getD i.1 0 * r.getD j.1 0)).sum : ℤ) : ℝ) * T i j) := by
        simp_rw [add_mul, Finset.sum_add_distrib]
      rw [hsplitM, ih]
      congr 1
      simp_rw [hT_eq, ← mul_div_assoc, ← Finset.sum_div]
      congr 1
      calc ∑ i : Fin flags.length, ∑ j : Fin flags.length,
            (row.getD i.1 0 : ℝ) * (row.getD j.1 0 : ℝ) * ∑ u : Fin k → V, f i u * f j u
          = ∑ i : Fin flags.length, ∑ j : Fin flags.length, ∑ u : Fin k → V,
              ((row.getD i.1 0 : ℝ) * f i u) * ((row.getD j.1 0 : ℝ) * f j u) := by
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro j _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro u _; ring
        _ = ∑ u : Fin k → V, ∑ i : Fin flags.length, ∑ j : Fin flags.length,
              ((row.getD i.1 0 : ℝ) * f i u) * ((row.getD j.1 0 : ℝ) * f j u) := by
            conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
        _ = ∑ u : Fin k → V, (∑ i : Fin flags.length, (row.getD i.1 0 : ℝ) * f i u) ^ 2 := by
            apply Finset.sum_congr rfl; intro u _
            rw [sq, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro i _
            rw [← Finset.mul_sum]
  rw [hrow_sum vecs]
  apply List.sum_nonneg
  intro x hx
  rcases List.mem_map.mp hx with ⟨row, _, rfl⟩
  exact div_nonneg (Finset.sum_nonneg fun u _ => sq_nonneg _) (by positivity)

/-! ### Objective Identity (`eq:objective`) and Induced Pentagon Identity (`X(5, 236, 3, 2) = η(w)`) -/

/-- Set of 15 four-vertex masks `P` with edges `01, 23` and at least one cross adjacency. -/
def maskP : Finset ℕ := (Finset.range 64).filter (fun g => (g &&& 33) == 33 && (g &&& 30) != 0)

/-- Set of 9 four-vertex masks `I ⊆ P` where both `2` and `3` have a neighbor in `{0, 1}`. -/
def maskI : Finset ℕ := maskP.filter (fun g => (g &&& 6) != 0 && (g &&& 24) != 0)

/-- Exact objective identity (`eq:objective`):
`2 * (∑ e ∈ Q, γ_e w_e² - W²) / (Δ² Z) = 2 X(3,7,0,0) + ∑_{g ∈ I} X(4,g,0,0) - ∑_{g ∈ P} X(4,g,0,5)`. -/
lemma X_objective {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hreg : ∀ v : V, G.degree v = Δ) {Q : Finset (Sym2 V)} (hQ : IsStrongClique G Q)
    {w : Sym2 V → ℝ} (hsupp : ∀ e, e ∉ Q → w e = 0)
    (hZ : 0 < ∑ e ∈ Q, (w e) ^ 2) :
    let Z : ℝ := ∑ e ∈ Q, (w e) ^ 2
    let W : ℝ := ∑ e ∈ Q, w e
    2 * ((∑ e ∈ Q, gamma G Δ e * (w e) ^ 2 - W ^ 2) / ((Δ : ℝ) ^ 2 * Z)) =
      2 * X G Δ w Z 3 7 0 0 +
      (∑ g ∈ maskI, X G Δ w Z 4 g 0 0) -
      (∑ g ∈ maskP, X G Δ w Z 4 g 0 5) := by
  intro Z W
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by positivity
  -- Helper: double sum over ordered edges `(u, v)` vs unordered edges `e ∈ Q`
  have hpair_sum : ∀ (F : V → V → ℝ) (hF : ∀ u v, F u v = F v u),
      (∑ p : V × V, if G.Adj p.1 p.2 then F p.1 p.2 * w s(p.1, p.2) ^ 2 else 0) =
      2 * ∑ e ∈ Q, Sym2.lift ⟨F, hF⟩ e * w e ^ 2 := by
    intro F hF
    have hsum_Q : (∑ p : V × V, if G.Adj p.1 p.2 then F p.1 p.2 * w s(p.1, p.2) ^ 2 else 0) =
        ∑ e ∈ Q, ∑ p : V × V, if s(p.1, p.2) = e then Sym2.lift ⟨F, hF⟩ e * w e ^ 2 else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p _
      by_cases hpQ : s(p.1, p.2) ∈ Q
      · have hadj : G.Adj p.1 p.2 := SimpleGraph.mem_edgeFinset.mp (hQ.1 hpQ)
        simp only [hadj, ↓reduceIte]
        rw [Finset.sum_eq_single s(p.1, p.2)]
        · simp
        · intro e _ hne; simp only [Ne.symm hne, ↓reduceIte]
        · intro hnot; exact absurd hpQ hnot
      · rw [Finset.sum_eq_zero]
        · split_ifs
          · rw [hsupp _ hpQ]; ring
          · rfl
        · intro e he
          have hne : s(p.1, p.2) ≠ e := fun heq => hpQ (heq ▸ he)
          simp only [hne, ↓reduceIte]
    rw [hsum_Q, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro e he
    rcases e with ⟨u, v⟩
    have huv : u ≠ v := (SimpleGraph.mem_edgeFinset.mp (hQ.1 he)).ne
    have hpair : Finset.univ.filter (fun p : V × V => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext ⟨a, b⟩; simp
    rw [← Finset.sum_filter, hpair, Finset.sum_pair]
    · ring
    · intro h; exact huv (congrArg Prod.fst h)
  -- 1. Triangle term: `Xsum 3 7 0 0 = 2 * Δ * ∑ e ∈ Q, t_e * w e ^ 2`
  have hK3 : Xsum G w 3 7 0 0 =
      2 * ∑ e ∈ Q, Sym2.lift ⟨fun u v => ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ),
        fun u v => by dsimp only; rw [Finset.inter_comm]⟩ e * w e ^ 2 := by
    unfold Xsum
    let eq3 : (Fin 3 → V) ≃ (V × V) × V :=
      { toFun := fun ψ => ((ψ 0, ψ 1), ψ 2)
        invFun := fun ⟨⟨u, v⟩, x⟩ => ![u, v, x]
        left_inv := fun ψ => by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨⟨u, v⟩, x⟩ => rfl }
    have hrew : (∑ ψ : Fin 3 → V, if IsInducedMap G 3 7 ψ then markW w ψ 0 * markW w ψ 0 else 0) =
        ∑ p : V × V, ∑ x : V,
          if G.Adj p.1 p.2 ∧ G.Adj p.1 x ∧ G.Adj p.2 x then w s(p.1, p.2) ^ 2 else 0 := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv eq3 _ _ ?_
      intro ψ
      have hiff : IsInducedMap G 3 7 ψ ↔ G.Adj (ψ 0) (ψ 1) ∧ G.Adj (ψ 0) (ψ 2) ∧ G.Adj (ψ 1) (ψ 2) := by
        constructor
        · intro h
          exact ⟨(h 0 1).mpr (by decide), (h 0 2).mpr (by decide), (h 1 2).mpr (by decide)⟩
        · rintro ⟨h01, h02, h12⟩ a b
          fin_cases a <;> fin_cases b <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
            first | exact iff_of_false (G.loopless.irrefl _) (by decide)
                  | exact iff_of_true h01 (by decide)
                  | exact iff_of_true h01.symm (by decide)
                  | exact iff_of_true h02 (by decide)
                  | exact iff_of_true h02.symm (by decide)
                  | exact iff_of_true h12 (by decide)
                  | exact iff_of_true h12.symm (by decide)
      rw [markW_eq (by decide) (by decide : 0 < sizeAt 3)]
      dsimp only [eq3, Equiv.coe_fn_mk, pairEnd]
      by_cases h : IsInducedMap G 3 7 ψ
      · simp only [h, hiff.mp h, ↓reduceIte, sq]
        rfl
      · simp only [h, mt hiff.mpr h, ↓reduceIte]
    rw [hrew, ← hpair_sum _ (fun u v => by rw [Finset.inter_comm])]
    apply Finset.sum_congr rfl; intro p _
    by_cases hadj : G.Adj p.1 p.2
    · simp only [hadj, true_and, ↓reduceIte]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      exact congrArg (fun S : Finset V => (S.card : ℝ)) (by ext x; simp [SimpleGraph.mem_neighborFinset])
    · simp [hadj]
  -- 2. Internal-edge term `∑ g ∈ maskI, Xsum 4 g 0 0` and pair-product term `∑ g ∈ maskP, Xsum 4 g 0 5`:
  -- Helper: given any `ψ : Fin 4 → V`, its unique 6-bit mask `mask4 ψ < 64`:
  let mask4 : (Fin 4 → V) → ℕ := fun ψ =>
    (if G.Adj (ψ 0) (ψ 1) then 1 else 0) +
    (if G.Adj (ψ 0) (ψ 2) then 2 else 0) +
    (if G.Adj (ψ 1) (ψ 2) then 4 else 0) +
    (if G.Adj (ψ 0) (ψ 3) then 8 else 0) +
    (if G.Adj (ψ 1) (ψ 3) then 16 else 0) +
    (if G.Adj (ψ 2) (ψ 3) then 32 else 0)
  have hmask4_lt : ∀ ψ, mask4 ψ < 64 := by
    intro ψ; dsimp only [mask4]; split_ifs <;> omega
  have hmask4_iff : ∀ (g : ℕ) (hg : g < 64) (ψ : Fin 4 → V),
      IsInducedMap G 4 g ψ ↔ g = mask4 ψ := by
    intro g hg ψ
    have hbits : ∀ (b0 b1 b2 b3 b4 b5 : Bool),
        let m := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
          (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)
        hasEdge m 0 1 = b0 ∧ hasEdge m 0 2 = b1 ∧ hasEdge m 1 2 = b2 ∧
        hasEdge m 0 3 = b3 ∧ hasEdge m 1 3 = b4 ∧ hasEdge m 2 3 = b5 := by
      intro b0 b1 b2 b3 b4 b5
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide
    have hm := hbits (decide (G.Adj (ψ 0) (ψ 1))) (decide (G.Adj (ψ 0) (ψ 2)))
      (decide (G.Adj (ψ 1) (ψ 2))) (decide (G.Adj (ψ 0) (ψ 3)))
      (decide (G.Adj (ψ 1) (ψ 3))) (decide (G.Adj (ψ 2) (ψ 3)))
    have hmeq : ((if decide (G.Adj (ψ 0) (ψ 1)) then 1 else 0) +
        (if decide (G.Adj (ψ 0) (ψ 2)) then 2 else 0) +
        (if decide (G.Adj (ψ 1) (ψ 2)) then 4 else 0) +
        (if decide (G.Adj (ψ 0) (ψ 3)) then 8 else 0) +
        (if decide (G.Adj (ψ 1) (ψ 3)) then 16 else 0) +
        (if decide (G.Adj (ψ 2) (ψ 3)) then 32 else 0)) = mask4 ψ := by
      dsimp only [mask4]; simp
    rw [hmeq] at hm
    constructor
    · intro him
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 6
      · have hchk : ∀ a b : Fin 4, hasEdge g a.1 b.1 = hasEdge (mask4 ψ) a.1 b.1 := by
          intro a b
          apply Bool.eq_iff_iff.mpr
          rw [← him a b]
          fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
          · exact iff_of_false (G.loopless.irrefl _) (by simp [hasEdge_irrefl])
          · rw [hm.1]; simp
          · rw [hm.2.1]; simp
          · rw [hm.2.2.2.1]; simp
          · rw [SimpleGraph.adj_comm, hasEdge_symm, hm.1]; simp
          · exact iff_of_false (G.loopless.irrefl _) (by simp [hasEdge_irrefl])
          · rw [hm.2.2.1]; simp
          · rw [hm.2.2.2.2.1]; simp
          · rw [SimpleGraph.adj_comm, hasEdge_symm, hm.2.1]; simp
          · rw [SimpleGraph.adj_comm, hasEdge_symm, hm.2.2.1]; simp
          · exact iff_of_false (G.loopless.irrefl _) (by simp [hasEdge_irrefl])
          · rw [hm.2.2.2.2.2]; simp
          · rw [SimpleGraph.adj_comm, hasEdge_symm, hm.2.2.2.1]; simp
          · rw [SimpleGraph.adj_comm, hasEdge_symm, hm.2.2.2.2.1]; simp
          · rw [SimpleGraph.adj_comm, hasEdge_symm, hm.2.2.2.2.2]; simp
          · exact iff_of_false (G.loopless.irrefl _) (by simp [hasEdge_irrefl])
        interval_cases k
        · apply Bool.eq_iff_iff.mpr
          have := congrArg (· = true) (hchk 0 1)
          rw [hasEdge_iff_testBit, hasEdge_iff_testBit] at this; simpa [pairIdx] using this
        · apply Bool.eq_iff_iff.mpr
          have := congrArg (· = true) (hchk 0 2)
          rw [hasEdge_iff_testBit, hasEdge_iff_testBit] at this; simpa [pairIdx] using this
        · apply Bool.eq_iff_iff.mpr
          have := congrArg (· = true) (hchk 1 2)
          rw [hasEdge_iff_testBit, hasEdge_iff_testBit] at this; simpa [pairIdx] using this
        · apply Bool.eq_iff_iff.mpr
          have := congrArg (· = true) (hchk 0 3)
          rw [hasEdge_iff_testBit, hasEdge_iff_testBit] at this; simpa [pairIdx] using this
        · apply Bool.eq_iff_iff.mpr
          have := congrArg (· = true) (hchk 1 3)
          rw [hasEdge_iff_testBit, hasEdge_iff_testBit] at this; simpa [pairIdx] using this
        · apply Bool.eq_iff_iff.mpr
          have := congrArg (· = true) (hchk 2 3)
          rw [hasEdge_iff_testBit, hasEdge_iff_testBit] at this; simpa [pairIdx] using this
      · have h26 : (64 : ℕ) = 2 ^ 6 := by decide
        have h6k : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        rw [testBit_false_of_lt_pow (lt_of_lt_of_le (h26 ▸ hg) h6k),
            testBit_false_of_lt_pow (lt_of_lt_of_le (h26 ▸ hmask4_lt ψ) h6k)]
    · intro rfl a b
      fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · exact iff_of_false (G.loopless.irrefl _) (by simp [hasEdge_irrefl])
      · rw [hm.1]; simp
      · rw [hm.2.1]; simp
      · rw [hm.2.2.2.1]; simp
      · rw [SimpleGraph.adj_comm, hasEdge_symm, hm.1]; simp
      · exact iff_of_false (G.loopless.irrefl _) (by simp [hasEdge_irrefl])
      · rw [hm.2.2.1]; simp
      · rw [hm.2.2.2.2.1]; simp
      · rw [SimpleGraph.adj_comm, hasEdge_symm, hm.2.1]; simp
      · rw [SimpleGraph.adj_comm, hasEdge_symm, hm.2.2.1]; simp
      · exact iff_of_false (G.loopless.irrefl _) (by simp [hasEdge_irrefl])
      · rw [hm.2.2.2.2.2]; simp
      · rw [SimpleGraph.adj_comm, hasEdge_symm, hm.2.2.2.1]; simp
      · rw [SimpleGraph.adj_comm, hasEdge_symm, hm.2.2.2.2.1]; simp
      · rw [SimpleGraph.adj_comm, hasEdge_symm, hm.2.2.2.2.2]; simp
      · exact iff_of_false (G.loopless.irrefl _) (by simp [hasEdge_irrefl])
  have hmask4_memI : ∀ ψ, mask4 ψ ∈ maskI ↔
      G.Adj (ψ 0) (ψ 1) ∧ G.Adj (ψ 2) (ψ 3) ∧
      (G.Adj (ψ 0) (ψ 2) ∨ G.Adj (ψ 1) (ψ 2)) ∧ (G.Adj (ψ 0) (ψ 3) ∨ G.Adj (ψ 1) (ψ 3)) := by
    intro ψ
    have hchk : ∀ b0 b1 b2 b3 b4 b5 : Bool,
        let m := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
          (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)
        ((m &&& 33) == 33 && (m &&& 30) != 0 && ((m &&& 6) != 0 && (m &&& 24) != 0)) =
          (b0 && b5 && (b1 || b2) && (b3 || b4)) := by
      intro b0 b1 b2 b3 b4 b5
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide
    have h := hchk (decide (G.Adj (ψ 0) (ψ 1))) (decide (G.Adj (ψ 0) (ψ 2)))
      (decide (G.Adj (ψ 1) (ψ 2))) (decide (G.Adj (ψ 0) (ψ 3)))
      (decide (G.Adj (ψ 1) (ψ 3))) (decide (G.Adj (ψ 2) (ψ 3)))
    have hmeq : ((if decide (G.Adj (ψ 0) (ψ 1)) then 1 else 0) +
        (if decide (G.Adj (ψ 0) (ψ 2)) then 2 else 0) +
        (if decide (G.Adj (ψ 1) (ψ 2)) then 4 else 0) +
        (if decide (G.Adj (ψ 0) (ψ 3)) then 8 else 0) +
        (if decide (G.Adj (ψ 1) (ψ 3)) then 16 else 0) +
        (if decide (G.Adj (ψ 2) (ψ 3)) then 32 else 0)) = mask4 ψ := by
      dsimp only [mask4]; simp
    rw [hmeq] at h
    simp only [maskI, maskP, Finset.mem_filter, Finset.mem_range, hmask4_lt ψ, true_and]
    have hiff : ((mask4 ψ &&& 33) == 33 && (mask4 ψ &&& 30) != 0) = true ∧
        ((mask4 ψ &&& 6) != 0 && (mask4 ψ &&& 24) != 0) = true ↔
        ((mask4 ψ &&& 33) == 33 && (mask4 ψ &&& 30) != 0 &&
          ((mask4 ψ &&& 6) != 0 && (mask4 ψ &&& 24) != 0)) = true :=
      (Bool.and_eq_true _ _).symm.to_iff
    rw [hiff, h]
    simp [and_assoc]
  have hmask4_memP : ∀ ψ, mask4 ψ ∈ maskP ↔
      G.Adj (ψ 0) (ψ 1) ∧ G.Adj (ψ 2) (ψ 3) ∧
      (G.Adj (ψ 0) (ψ 2) ∨ G.Adj (ψ 1) (ψ 2) ∨ G.Adj (ψ 0) (ψ 3) ∨ G.Adj (ψ 1) (ψ 3)) := by
    intro ψ
    have hchk : ∀ b0 b1 b2 b3 b4 b5 : Bool,
        let m := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
          (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)
        ((m &&& 33) == 33 && (m &&& 30) != 0) = (b0 && b5 && (b1 || b2 || b3 || b4)) := by
      intro b0 b1 b2 b3 b4 b5
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide
    have h := hchk (decide (G.Adj (ψ 0) (ψ 1))) (decide (G.Adj (ψ 0) (ψ 2)))
      (decide (G.Adj (ψ 1) (ψ 2))) (decide (G.Adj (ψ 0) (ψ 3)))
      (decide (G.Adj (ψ 1) (ψ 3))) (decide (G.Adj (ψ 2) (ψ 3)))
    have hmeq : ((if decide (G.Adj (ψ 0) (ψ 1)) then 1 else 0) +
        (if decide (G.Adj (ψ 0) (ψ 2)) then 2 else 0) +
        (if decide (G.Adj (ψ 1) (ψ 2)) then 4 else 0) +
        (if decide (G.Adj (ψ 0) (ψ 3)) then 8 else 0) +
        (if decide (G.Adj (ψ 1) (ψ 3)) then 16 else 0) +
        (if decide (G.Adj (ψ 2) (ψ 3)) then 32 else 0)) = mask4 ψ := by
      dsimp only [mask4]; simp
    rw [hmeq] at h
    simp only [maskP, Finset.mem_filter, Finset.mem_range, hmask4_lt ψ, true_and, h]
    simp [and_assoc, or_assoc]
  -- Collapse `∑ g ∈ S, Xsum 4 g e f = ∑ ψ, if mask4 ψ ∈ S then markW e * markW f else 0` for `S ⊆ range 64`:
  have hcollapse4 : ∀ (S : Finset ℕ) (_hS : ∀ g ∈ S, g < 64) (e f : ℕ),
      (∑ g ∈ S, Xsum G w 4 g e f) =
        ∑ ψ : Fin 4 → V, if mask4 ψ ∈ S then markW w ψ e * markW w ψ f else 0 := by
    intro S hS e f
    unfold Xsum
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ψ _
    have hcongr : (∑ g ∈ S, if IsInducedMap G 4 g ψ then markW w ψ e * markW w ψ f else 0) =
        ∑ g ∈ S, if g = mask4 ψ then markW w ψ e * markW w ψ f else 0 := by
      apply Finset.sum_congr rfl; intro g hg
      simp only [hmask4_iff g (hS g hg) ψ]
    rw [hcongr]
    simp
  -- Compute `∑ g ∈ maskI, Xsum 4 g 0 0`:
  have hI_sum : (∑ g ∈ maskI, Xsum G w 4 g 0 0) =
      4 * ∑ e ∈ Q, Sym2.lift ⟨fun u v => ((G.edgeFinset.filter (fun f => ∀ x ∈ f, x ∈ S_uv G u v)).card : ℝ),
        fun u v => by
          dsimp only
          exact congrArg (fun S : Finset (Sym2 V) => (S.card : ℝ)) (by
            ext f; simp only [Finset.mem_filter, S_uv, Finset.mem_union, or_comm])⟩ e * w e ^ 2 := by
    rw [hcollapse4 maskI (fun g hg => Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1)]
    let eq4 : (Fin 4 → V) ≃ (V × V) × (V × V) :=
      { toFun := fun ψ => ((ψ 0, ψ 1), (ψ 2, ψ 3))
        invFun := fun ⟨⟨u, v⟩, ⟨x, y⟩⟩ => ![u, v, x, y]
        left_inv := fun ψ => by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨⟨u, v⟩, ⟨x, y⟩⟩ => rfl }
    have hrew : (∑ ψ : Fin 4 → V, if mask4 ψ ∈ maskI then markW w ψ 0 * markW w ψ 0 else 0) =
        ∑ p : V × V, ∑ q : V × V,
          if G.Adj p.1 p.2 ∧ G.Adj q.1 q.2 ∧ q.1 ∈ S_uv G p.1 p.2 ∧ q.2 ∈ S_uv G p.1 p.2
          then w s(p.1, p.2) ^ 2 else 0 := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv eq4 _ _ ?_
      intro ψ
      rw [markW_eq (by decide) (by decide : 0 < sizeAt 4)]
      dsimp only [eq4, Equiv.coe_fn_mk, pairEnd]
      have hcond : mask4 ψ ∈ maskI ↔
          G.Adj (ψ 0) (ψ 1) ∧ G.Adj (ψ 2) (ψ 3) ∧ ψ 2 ∈ S_uv G (ψ 0) (ψ 1) ∧ ψ 3 ∈ S_uv G (ψ 0) (ψ 1) := by
        rw [hmask4_memI]
        simp only [S_uv, Finset.mem_union, SimpleGraph.mem_neighborFinset]
      simp only [hcond, sq, Fin.zero_eta, Fin.mk_one]
    rw [hrew]
    have hinner : ∀ p : V × V,
        (∑ q : V × V, if G.Adj p.1 p.2 ∧ G.Adj q.1 q.2 ∧ q.1 ∈ S_uv G p.1 p.2 ∧ q.2 ∈ S_uv G p.1 p.2
          then w s(p.1, p.2) ^ 2 else 0) =
        if G.Adj p.1 p.2 then
          (2 * ((G.edgeFinset.filter (fun f => ∀ x ∈ f, x ∈ S_uv G p.1 p.2)).card : ℝ)) * w s(p.1, p.2) ^ 2
        else 0 := by
      intro p
      by_cases hadj : G.Adj p.1 p.2
      · simp only [hadj, true_and, ↓reduceIte]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        -- Ordered edges `(q.1, q.2)` in `S_uv` = 2 * unordered edges in `S_uv`
        have h2card : (Finset.univ.filter (fun q : V × V =>
              G.Adj q.1 q.2 ∧ q.1 ∈ S_uv G p.1 p.2 ∧ q.2 ∈ S_uv G p.1 p.2)).card =
            2 * (G.edgeFinset.filter (fun f => ∀ x ∈ f, x ∈ S_uv G p.1 p.2)).card := by
          have hsum_f : (Finset.univ.filter (fun q : V × V =>
                G.Adj q.1 q.2 ∧ q.1 ∈ S_uv G p.1 p.2 ∧ q.2 ∈ S_uv G p.1 p.2)).card =
              ∑ f ∈ G.edgeFinset.filter (fun f => ∀ x ∈ f, x ∈ S_uv G p.1 p.2),
                (Finset.univ.filter (fun q : V × V => s(q.1, q.2) = f)).card := by
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
            conv_rhs => arg 2; ext f; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
            symm
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro q _
            by_cases hq : G.Adj q.1 q.2 ∧ q.1 ∈ S_uv G p.1 p.2 ∧ q.2 ∈ S_uv G p.1 p.2
            · simp only [hq]
              rw [Finset.sum_eq_single s(q.1, q.2)]
              · simp
              · intro f _ hne; simp only [Ne.symm hne, ↓reduceIte]
              · intro hnot
                exfalso; apply hnot
                rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
                refine ⟨hq.1, fun x hx => ?_⟩
                simp only [Sym2.mem_iff] at hx
                rcases hx with rfl | rfl <;> [exact hq.2.1; exact hq.2.2]
            · simp only [hq, ↓reduceIte]
              apply Finset.sum_eq_zero
              intro f hf
              rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at hf
              have hne : s(q.1, q.2) ≠ f := by
                intro heq; subst heq
                exact hq ⟨hf.1, hf.2 q.1 (Sym2.mem_mk_left _ _), hf.2 q.2 (Sym2.mem_mk_right _ _)⟩
              simp only [hne, ↓reduceIte]
          rw [hsum_f]
          have hconst : ∀ f ∈ G.edgeFinset.filter (fun f => ∀ x ∈ f, x ∈ S_uv G p.1 p.2),
              (Finset.univ.filter (fun q : V × V => s(q.1, q.2) = f)).card = 2 := by
            intro f hf
            rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at hf
            rcases f with ⟨x, y⟩
            have hne : x ≠ y := hf.1.ne
            have hset : Finset.univ.filter (fun q : V × V => s(q.1, q.2) = s(x, y)) = {(x, y), (y, x)} := by
              ext ⟨a, b⟩; simp
            rw [hset, Finset.card_pair]
            intro h; exact hne (congrArg Prod.fst h)
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
        rw [h2card]; push_cast; rfl
      · simp [hadj]
    simp_rw [hinner]
    have h2out : (∑ p : V × V, if G.Adj p.1 p.2 then
        (2 * ((G.edgeFinset.filter (fun f => ∀ x ∈ f, x ∈ S_uv G p.1 p.2)).card : ℝ)) * w s(p.1, p.2) ^ 2 else 0) =
        2 * ∑ p : V × V, if G.Adj p.1 p.2 then
          ((G.edgeFinset.filter (fun f => ∀ x ∈ f, x ∈ S_uv G p.1 p.2)).card : ℝ) * w s(p.1, p.2) ^ 2 else 0 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; split_ifs <;> ring
    rw [h2out, hpair_sum (fun u v => ((G.edgeFinset.filter (fun f => ∀ x ∈ f, x ∈ S_uv G u v)).card : ℝ))
      (fun u v => by
        exact congrArg (fun S : Finset (Sym2 V) => (S.card : ℝ)) (by
          ext f; simp only [Finset.mem_filter, S_uv, Finset.mem_union, or_comm]))]
    ring
  -- Compute `∑ g ∈ maskP, Xsum 4 g 0 5 = 4 * W ^ 2`:
  have hP_sum : (∑ g ∈ maskP, Xsum G w 4 g 0 5) = 4 * W ^ 2 := by
    rw [hcollapse4 maskP (fun g hg => Finset.mem_range.mp (Finset.mem_filter.mp hg).1)]
    let eq4 : (Fin 4 → V) ≃ (V × V) × (V × V) :=
      { toFun := fun ψ => ((ψ 0, ψ 1), (ψ 2, ψ 3))
        invFun := fun ⟨⟨u, v⟩, ⟨x, y⟩⟩ => ![u, v, x, y]
        left_inv := fun ψ => by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨⟨u, v⟩, ⟨x, y⟩⟩ => rfl }
    have hrew : (∑ ψ : Fin 4 → V, if mask4 ψ ∈ maskP then markW w ψ 0 * markW w ψ 5 else 0) =
        ∑ p : V × V, ∑ q : V × V,
          (if G.Adj p.1 p.2 then w s(p.1, p.2) else 0) * (if G.Adj q.1 q.2 then w s(q.1, q.2) else 0) := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv eq4 _ _ ?_
      intro ψ
      rw [markW_eq (by decide) (by decide : 0 < sizeAt 4),
          markW_eq (by decide) (by decide : 5 < sizeAt 4)]
      dsimp only [eq4, Equiv.coe_fn_mk, pairEnd]
      simp only [hmask4_memP, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      by_cases hp : s(ψ 0, ψ 1) ∈ Q
      · by_cases hq : s(ψ 2, ψ 3) ∈ Q
        · have h1 : G.Adj (ψ 0) (ψ 1) := SimpleGraph.mem_edgeFinset.mp (hQ.1 hp)
          have h2 : G.Adj (ψ 2) (ψ 3) := SimpleGraph.mem_edgeFinset.mp (hQ.1 hq)
          have hlink : G.Adj (ψ 0) (ψ 2) ∨ G.Adj (ψ 1) (ψ 2) ∨ G.Adj (ψ 0) (ψ 3) ∨ G.Adj (ψ 1) (ψ 3) := by
            rcases hQ.2 _ hp _ hq with ⟨a, ha, b, hb, hab⟩
            simp only [Sym2.mem_iff] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact Or.inl hab
            · exact Or.inr (Or.inr (Or.inl hab))
            · exact Or.inr (Or.inl hab)
            · exact Or.inr (Or.inr (Or.inr hab))
          simp [h1, h2, hlink]
        · rw [hsupp _ hq]; split_ifs <;> ring
      · rw [hsupp _ hp]; split_ifs <;> ring
    rw [hrew]
    have hfact : (∑ p : V × V, ∑ q : V × V,
          (if G.Adj p.1 p.2 then w s(p.1, p.2) else 0) * (if G.Adj q.1 q.2 then w s(q.1, q.2) else 0)) =
        (∑ p : V × V, if G.Adj p.1 p.2 then w s(p.1, p.2) else 0) ^ 2 := by
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro p _
      rw [Finset.mul_sum]
    rw [hfact]
    have h2W : (∑ p : V × V, if G.Adj p.1 p.2 then w s(p.1, p.2) else 0) = 2 * W := by
      have hsum_Q : (∑ p : V × V, if G.Adj p.1 p.2 then w s(p.1, p.2) else 0) =
          ∑ e ∈ Q, ∑ p : V × V, if s(p.1, p.2) = e then w e else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro p _
        by_cases hpQ : s(p.1, p.2) ∈ Q
        · have hadj : G.Adj p.1 p.2 := SimpleGraph.mem_edgeFinset.mp (hQ.1 hpQ)
          simp only [hadj, ↓reduceIte]
          rw [Finset.sum_eq_single s(p.1, p.2)]
          · simp
          · intro e _ hne; simp only [Ne.symm hne, ↓reduceIte]
          · intro hnot; exact absurd hpQ hnot
        · rw [Finset.sum_eq_zero]
          · split_ifs
            · exact hsupp _ hpQ
            · rfl
          · intro e he
            have hne : s(p.1, p.2) ≠ e := fun heq => hpQ (heq ▸ he)
            simp only [hne, ↓reduceIte]
      rw [hsum_Q, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro e he
      rcases e with ⟨u, v⟩
      have huv : u ≠ v := (SimpleGraph.mem_edgeFinset.mp (hQ.1 he)).ne
      have hpair : Finset.univ.filter (fun p : V × V => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩; simp
      rw [← Finset.sum_filter, hpair, Finset.sum_pair]
      · ring
      · intro h; exact huv (congrArg Prod.fst h)
    rw [h2W]; ring
  -- Combine via `lem_closed_regular`: `gamma G Δ s(u, v) = Δ * |N(u) ∩ N(v)| + |{f ∈ E(G) | f ⊆ S_uv}|`
  have hgamma_eq : ∀ e ∈ Q, gamma G Δ e =
      (Δ : ℝ) * Sym2.lift ⟨fun u v => ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ),
        fun u v => by dsimp only; rw [Finset.inter_comm]⟩ e +
      Sym2.lift ⟨fun u v => ((G.edgeFinset.filter (fun f => ∀ x ∈ f, x ∈ S_uv G u v)).card : ℝ),
        fun u v => by
          dsimp only
          exact congrArg (fun S : Finset (Sym2 V) => (S.card : ℝ)) (by
            ext f; simp only [Finset.mem_filter, S_uv, Finset.mem_union, or_comm])⟩ e := by
    intro e _
    rcases e with ⟨u, v⟩
    have hreg_cl := lem_closed_regular (G := G) (u := u) (v := v) hΔ hreg
    unfold gamma
    unfold g_uv t_uv m_uv at hreg_cl
    simp only [Sym2.lift_mk]
    have hΔne : (Δ : ℝ) ≠ 0 := hΔpos.ne'
    have hΔ2 : (Δ : ℝ) ^ 2 ≠ 0 := by positivity
    have hcast : (closedConflictDeg G s(u, v) : ℝ) =
        2 * (Δ : ℝ) ^ 2 - (Δ : ℝ) * ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) -
        ((G.edgeFinset.filter (fun f => ∀ x ∈ f, x ∈ S_uv G u v)).card : ℝ) := by
      have h1 : (Δ : ℝ) ^ 2 * (((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) / (Δ : ℝ)) =
          (Δ : ℝ) * ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) := by field_simp
      have h2 : (Δ : ℝ) ^ 2 * (((G.edgeFinset.filter (fun f => ∀ x ∈ f, x ∈ S_uv G u v)).card : ℝ) / (Δ : ℝ) ^ 2) =
          ((G.edgeFinset.filter (fun f => ∀ x ∈ f, x ∈ S_uv G u v)).card : ℝ) := by field_simp
      linarith
    linarith
  have hsum_gamma : (∑ e ∈ Q, gamma G Δ e * w e ^ 2) =
      (Δ : ℝ) * (Xsum G w 3 7 0 0 / 2) + (∑ g ∈ maskI, Xsum G w 4 g 0 0) / 4 := by
    have h1 : (∑ e ∈ Q, gamma G Δ e * w e ^ 2) =
        (Δ : ℝ) * (∑ e ∈ Q, Sym2.lift ⟨fun u v => ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ),
          fun u v => by dsimp only; rw [Finset.inter_comm]⟩ e * w e ^ 2) +
        (∑ e ∈ Q, Sym2.lift ⟨fun u v => ((G.edgeFinset.filter (fun f => ∀ x ∈ f, x ∈ S_uv G u v)).card : ℝ),
          fun u v => by
            dsimp only
            exact congrArg (fun S : Finset (Sym2 V) => (S.card : ℝ)) (by
              ext f; simp only [Finset.mem_filter, S_uv, Finset.mem_union, or_comm])⟩ e * w e ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro e he
      rw [hgamma_eq e he]; ring
    rw [h1, hK3, hI_sum]; ring
  -- Unfold `X` on RHS and finish by `field_simp; ring`:
  unfold X
  rw [← Finset.sum_div, ← Finset.sum_div]
  simp only [Nat.reduceSub, pow_one]
  rw [hsum_gamma, hP_sum]
  have hZne : Z ≠ 0 := hZ.ne'
  have hΔne : (Δ : ℝ) ≠ 0 := hΔpos.ne'
  field_simp
  ring

/-- Induced pentagon identity: `X(5, 236, 3, 2) = η(w)`. -/
lemma X_pentagon {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    {Q : Finset (Sym2 V)} (hQ : Q ⊆ G.edgeFinset)
    {w : Sym2 V → ℝ} (hsupp : ∀ e, e ∉ Q → w e = 0) (Z : ℝ) :
    X G Δ w Z 5 236 3 2 =
      (∑ e ∈ Q, ∑ f ∈ Q, (C_ef G e f : ℝ) * w e * w f) / (2 * (Δ : ℝ) ^ 3 * Z) := by
  unfold X
  simp only [show 5 - 2 = 3 by decide]
  have hden : 2 * Z * (Δ : ℝ) ^ 3 = 2 * (Δ : ℝ) ^ 3 * Z := by ring
  rw [hden]
  congr 1
  -- Show `Xsum G w 5 236 3 2 = ∑ e ∈ Q, ∑ f ∈ Q, (C_ef G e f : ℝ) * w e * w f`!
  unfold Xsum
  -- Helper properties of the induced 5-cycle mask `236`:
  have h236_edges :
      hasEdge 236 0 3 = true ∧ hasEdge 236 3 2 = true ∧ hasEdge 236 2 1 = true ∧
      hasEdge 236 1 4 = true ∧ hasEdge 236 4 0 = true ∧
      hasEdge 236 0 1 = false ∧ hasEdge 236 0 2 = false ∧ hasEdge 236 1 3 = false ∧
      hasEdge 236 2 4 = false ∧ hasEdge 236 3 4 = false := by decide
  have h236_sep : ∀ i j : Fin 5, i ≠ j → ∃ k : Fin 5, hasEdge 236 i.1 k.1 ≠ hasEdge 236 j.1 k.1 := by
    decide
  have h236_deg : ∀ i : Fin 5, (Finset.univ.filter (fun j : Fin 5 => hasEdge 236 i.1 j.1 = true)).card = 2 := by
    decide
  have him_inj : ∀ ψ : Fin 5 → V, IsInducedMap G 5 236 ψ → Function.Injective ψ := by
    intro ψ him i j hij
    by_contra hne
    rcases h236_sep i j hne with ⟨k, hk⟩
    have h1 := him i k
    have h2 := him j k
    rw [hij] at h1
    have hiff : hasEdge 236 i.1 k.1 = true ↔ hasEdge 236 j.1 k.1 = true := h1.symm.trans h2
    exact hk (Bool.eq_iff_iff.mpr hiff)
  -- Express RHS as sum over `Σ (e : Q) (f : Q), {S ∈ powersetCard 5 | ...}`:
  let GoodS (e f : Sym2 V) : Finset (Finset V) :=
    (Finset.univ : Finset V).powersetCard 5 |>.filter (fun S =>
      (∀ x ∈ e, x ∈ S) ∧ (∀ y ∈ f, y ∈ S) ∧ (∀ x ∈ e, x ∉ f) ∧
      (∀ u ∈ S, (S.filter (fun v => G.Adj u v)).card = 2))
  have hrhs : (∑ e ∈ Q, ∑ f ∈ Q, (C_ef G e f : ℝ) * w e * w f) =
      ∑ e ∈ Q, ∑ f ∈ Q, ∑ _S ∈ GoodS e f, w e * w f := by
    apply Finset.sum_congr rfl; intro e _
    apply Finset.sum_congr rfl; intro f _
    rw [Finset.sum_const, nsmul_eq_mul]; unfold C_ef GoodS; ring
  rw [hrhs]
  -- Filter LHS to `ψ` with `IsInducedMap G 5 236 ψ ∧ s(ψ 0, ψ 3) ∈ Q ∧ s(ψ 1, ψ 2) ∈ Q`:
  let GoodPsi : Finset (Fin 5 → V) :=
    Finset.univ.filter (fun ψ => IsInducedMap G 5 236 ψ ∧ s(ψ 0, ψ 3) ∈ Q ∧ s(ψ 1, ψ 2) ∈ Q)
  have hlhs : (∑ ψ : Fin 5 → V, if IsInducedMap G 5 236 ψ then markW w ψ 3 * markW w ψ 2 else 0) =
      ∑ ψ ∈ GoodPsi, w s(ψ 0, ψ 3) * w s(ψ 1, ψ 2) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro ψ _
    rw [markW_eq (by decide) (by decide : 3 < sizeAt 5),
        markW_eq (by decide) (by decide : 2 < sizeAt 5)]
    dsimp only [pairEnd]
    by_cases him : IsInducedMap G 5 236 ψ
    · by_cases h1 : s(ψ 0, ψ 3) ∈ Q
      · by_cases h2 : s(ψ 1, ψ 2) ∈ Q
        · simp [him, h1, h2]
        · simp [him, h1, h2, hsupp _ h2]
      · simp [him, h1, hsupp _ h1]
    · simp [him]
  rw [hlhs]
  -- Reindex RHS into a single `Finset.sigma` sum:
  let TSet : Finset (Σ p : Sym2 V × Sym2 V, Finset V) :=
    (Q ×ˢ Q).sigma (fun p => GoodS p.1 p.2)
  have hrhs2 : (∑ e ∈ Q, ∑ f ∈ Q, ∑ _S ∈ GoodS e f, w e * w f) =
      ∑ t ∈ TSet, w t.1.1 * w t.1.2 := by
    rw [Finset.sum_sigma, Finset.sum_product]
  rw [hrhs2]
  -- Bijection `GoodPsi → TSet`: `ψ ↦ ⟨(s(ψ 0, ψ 3), s(ψ 1, ψ 2)), Finset.univ.image ψ⟩`!
  refine Finset.sum_bij
    (fun ψ _ => (⟨(s(ψ 0, ψ 3), s(ψ 1, ψ 2)), Finset.univ.image ψ⟩ : Σ p : Sym2 V × Sym2 V, Finset V))
    ?_ ?_ ?_ ?_
  · -- Maps into `TSet`:
    intro ψ hψ
    rw [Finset.mem_filter] at hψ
    rcases hψ with ⟨_, him, h03, h12⟩
    have hinj := him_inj ψ him
    rw [Finset.mem_sigma, Finset.mem_product]
    refine ⟨⟨h03, h12⟩, ?_⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ hinj]; decide⟩,
      ?_, ?_, ?_, ?_⟩
    · intro x hx; simp only [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_image_of_mem ψ (Finset.mem_univ _)
    · intro y hy; simp only [Sym2.mem_iff] at hy
      rcases hy with rfl | rfl <;> exact Finset.mem_image_of_mem ψ (Finset.mem_univ _)
    · intro x hx hy; simp only [Sym2.mem_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with heq | heq <;>
        exact absurd (hinj heq) (by decide)
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      have hfilt : ((Finset.univ.image ψ).filter (fun v => G.Adj (ψ i) v)) =
          (Finset.univ.filter (fun j : Fin 5 => hasEdge 236 i.1 j.1 = true)).image ψ := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨j, rfl⟩, hadj⟩
          exact ⟨j, (him i j).mp hadj, rfl⟩
        · rintro ⟨j, he, rfl⟩
          exact ⟨⟨j, rfl⟩, (him i j).mpr he⟩
      rw [hfilt, Finset.card_image_of_injective _ hinj, h236_deg i]
  · -- Injectivity:
    intro ψ₁ hψ₁ ψ₂ hψ₂ heq
    rw [Finset.mem_filter] at hψ₁ hψ₂
    have hinj₁ := him_inj ψ₁ hψ₁.2.1
    have hinj₂ := him_inj ψ₂ hψ₂.2.1
    have he1 : s(ψ₁ 0, ψ₁ 3) = s(ψ₂ 0, ψ₂ 3) := congrArg (fun t => t.1.1) heq
    have he2 : s(ψ₁ 1, ψ₁ 2) = s(ψ₂ 1, ψ₂ 2) := congrArg (fun t => t.1.2) heq
    have hS : Finset.univ.image ψ₁ = Finset.univ.image ψ₂ := by
      have := congrArg Sigma.snd heq; simpa using this
    -- First: `ψ₁ 4 = ψ₂ 4` (unique element of `S` outside `e₁ ∪ e₂`):
    have h4 : ψ₁ 4 = ψ₂ 4 := by
      have hmem : ψ₁ 4 ∈ Finset.univ.image ψ₂ := hS ▸ Finset.mem_image_of_mem ψ₁ (Finset.mem_univ 4)
      rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
      have hk4 : k = 4 := by
        fin_cases k
        · exfalso
          change ψ₂ 0 = ψ₁ 4 at hk
          have : ψ₂ 0 ∈ s(ψ₁ 0, ψ₁ 3) := he1.symm ▸ Sym2.mem_mk_left _ _
          rw [hk] at this; simp only [Sym2.mem_iff] at this
          rcases this with h | h <;> exact absurd (hinj₁ h) (by decide)
        · exfalso
          change ψ₂ 1 = ψ₁ 4 at hk
          have : ψ₂ 1 ∈ s(ψ₁ 1, ψ₁ 2) := he2.symm ▸ Sym2.mem_mk_left _ _
          rw [hk] at this; simp only [Sym2.mem_iff] at this
          rcases this with h | h <;> exact absurd (hinj₁ h) (by decide)
        · exfalso
          change ψ₂ 2 = ψ₁ 4 at hk
          have : ψ₂ 2 ∈ s(ψ₁ 1, ψ₁ 2) := he2.symm ▸ Sym2.mem_mk_right _ _
          rw [hk] at this; simp only [Sym2.mem_iff] at this
          rcases this with h | h <;> exact absurd (hinj₁ h) (by decide)
        · exfalso
          change ψ₂ 3 = ψ₁ 4 at hk
          have : ψ₂ 3 ∈ s(ψ₁ 0, ψ₁ 3) := he1.symm ▸ Sym2.mem_mk_right _ _
          rw [hk] at this; simp only [Sym2.mem_iff] at this
          rcases this with h | h <;> exact absurd (hinj₁ h) (by decide)
        · rfl
      rw [← hk, hk4]
    -- Next: `ψ₁ 0 = ψ₂ 0` and `ψ₁ 3 = ψ₂ 3` (since `ψ 0 ~ ψ 4` and `¬ ψ 3 ~ ψ 4`):
    have h03 : ψ₁ 0 = ψ₂ 0 ∧ ψ₁ 3 = ψ₂ 3 := by
      rw [Sym2.eq_iff] at he1
      rcases he1 with ⟨h0, h3⟩ | ⟨h0, h3⟩
      · exact ⟨h0, h3⟩
      · exfalso
        have hadj : G.Adj (ψ₁ 0) (ψ₁ 4) := (hψ₁.2.1 0 4).mpr (by decide)
        rw [h0, h4] at hadj
        have := (hψ₂.2.1 3 4).mp hadj
        exact absurd this (by decide)
    -- Next: `ψ₁ 1 = ψ₂ 1` and `ψ₁ 2 = ψ₂ 2` (since `ψ 1 ~ ψ 4` and `¬ ψ 2 ~ ψ 4`):
    have h12 : ψ₁ 1 = ψ₂ 1 ∧ ψ₁ 2 = ψ₂ 2 := by
      rw [Sym2.eq_iff] at he2
      rcases he2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
      · exfalso
        have hadj : G.Adj (ψ₁ 1) (ψ₁ 4) := (hψ₁.2.1 1 4).mpr (by decide)
        rw [h1, h4] at hadj
        have := (hψ₂.2.1 2 4).mp hadj
        exact absurd this (by decide)
    ext i
    fin_cases i
    · exact h03.1
    · exact h12.1
    · exact h12.2
    · exact h03.2
    · exact h4
  · -- Surjectivity: every 2-regular 5-subset `S` containing disjoint edges `e, f ∈ Q` is an induced `C₅`!
    intro ⟨⟨e, f⟩, S⟩ ht
    rw [Finset.mem_sigma, Finset.mem_product] at ht
    rcases ht with ⟨⟨heQ, hfQ⟩, hS⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    rcases hS with ⟨⟨_, hScard⟩, heS, hfS, hdisj, hdeg2⟩
    induction e using Sym2.ind with | _ u v =>
    induction f using Sym2.ind with | _ x y =>
    have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp (hQ heQ)
    have hxy : G.Adj x y := SimpleGraph.mem_edgeFinset.mp (hQ hfQ)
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
      ext w
      constructor
      · intro hw
        by_cases h4 : w ∈ Four
        · simp only [Four, Finset.mem_insert, Finset.mem_singleton] at h4 ⊢; tauto
        · have : w ∈ S \ Four := Finset.mem_sdiff.mpr ⟨hw, h4⟩
          rw [hz_eq, Finset.mem_singleton] at this
          simp [this]
      · intro hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption
    -- Helper: count neighbors in `S = {u, v, x, y, z}` explicitly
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
    have hdu := hnbr_sum u huS
    have hdv := hnbr_sum v hvS
    have hdx := hnbr_sum x hxS
    have hdy := hnbr_sum y hyS
    have hdz := hnbr_sum z hzS
    -- Eliminate all self-loops & rewrite symmetric adjacencies to canonical pairs among `(u,v,x,y,z)`:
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
    -- Pure Boolean arithmetic on the 8 variables `(ux, uy, uz, vx, vy, vz, xz, yz)` forces EXACTLY 4 solutions!
    -- Build `ψ` in each of the 4 cases: `(p0, p3) ∈ {(u, v), (v, u)}` and `(p1, p2) ∈ {(x, y), (y, x)}`!
    have hbuild : ∀ (p0 p3 p1 p2 : V),
        s(p0, p3) = s(u, v) → s(p1, p2) = s(x, y) →
        G.Adj p0 p3 → G.Adj p3 p2 → G.Adj p2 p1 → G.Adj p1 z → G.Adj z p0 →
        ¬ G.Adj p0 p1 → ¬ G.Adj p0 p2 → ¬ G.Adj p1 p3 → ¬ G.Adj p2 z → ¬ G.Adj p3 z →
        ∃ ψ, ∃ (_ : ψ ∈ GoodPsi),
          (⟨(s(ψ 0, ψ 3), s(ψ 1, ψ 2)), Finset.univ.image ψ⟩ : Σ p : Sym2 V × Sym2 V, Finset V) =
            ⟨(s(u, v), s(x, y)), S⟩ := by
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
      have hmem : ψ ∈ GoodPsi := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, him, ?_, ?_⟩
        · simpa [ψ, he1] using heQ
        · simpa [ψ, he2] using hfQ
      have himg : Finset.univ.image ψ = S := by
        rw [hS_eq]
        ext w
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        have he1' := Sym2.eq_iff.mp he1
        have he2' := Sym2.eq_iff.mp he2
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
          · rcases he1' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨0, rfl⟩
            · exact ⟨3, rfl⟩
          · rcases he1' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨3, rfl⟩
            · exact ⟨0, rfl⟩
          · rcases he2' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
          · rcases he2' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨2, rfl⟩
            · exact ⟨1, rfl⟩
          · exact ⟨4, rfl⟩
      refine ⟨ψ, hmem, ?_⟩
      apply Sigma.ext
      · exact Prod.ext he1 he2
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
  · -- Function value matches:
    intro ψ _; rfl

end WithFintypeDecEq2

end MarkedX

end ErdosNesetril



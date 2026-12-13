module

public import ErdosNesetril.ColoredCounts
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

@[expose] public section

/-!
# Orbit-Stabilizer & Kernel-Verification Engine for the Five Exact `5/4` Identities

Provides the purely structural (zero `WellFounded.fix`, zero `native_decide`) kernel
verification primitives and mathematical soundness proofs for Section 4 (`certificate.txt`,
23,790 colored keys across 142 connected graphs of orders `2..6`):
* `Tree16`: constant-depth (2–4 hops) read-only 16-way static trie for O(1) kernel lookups.
* `relabelMaskFast` / `relabelBothFast`: fast pair-relabeling proved equal to `relabelMask`.
* `genPerms`: structural generator of all `n!` packed permutations (`n = 2..6`) in bijection
  with `Equiv.Perm (Fin n)`.
* `sum_colored_eq_sum_keys`: Master Orbit-Stabilizer theorem collapsing sums over all labeled
  colored patterns `\mathcal{L}_n` to sums over canonical keys `K_k` certified via the 142
  graph representatives and max-in-`Aut(G)`-orbit red-mask partitions.
* Fast exact backward evaluators for the 10 moments, degree records `D`, interval records `L`/`U`,
  and shared `S`-block transpose + column-oriented PSD soundness.
-/

namespace ErdosNesetril

/-! ### Read-Only 16-Way Static Trie (`Tree16`) for O(1) Kernel Lookups -/

inductive Tree16 (α : Type) where
  | leaf (v : α)
  | node (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : Tree16 α)

@[inline] def Tree16.step {α : Type} (t : Tree16 α) (d : ℕ) : Tree16 α :=
  match t with
  | .leaf v => .leaf v
  | .node c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
    match d with
    | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3
    | 4 => c4 | 5 => c5 | 6 => c6 | 7 => c7
    | 8 => c8 | 9 => c9 | 10 => c10 | 11 => c11
    | 12 => c12 | 13 => c13 | 14 => c14 | _ => c15

@[inline] def Tree16.val {α : Type} (default : α) : Tree16 α → α
  | .leaf v => v
  | .node c0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => c0.val default

/-- 2-level O(1) lookup (covers indices `< 256`). -/
@[inline] def Tree16.get2 {α : Type} (default : α) (t : Tree16 α) (k : ℕ) : α :=
  (t.step ((k >>> 4) &&& 15) |>.step (k &&& 15)).val default

/-- 3-level O(1) lookup (covers indices `< 4,096`). -/
@[inline] def Tree16.get3 {α : Type} (default : α) (t : Tree16 α) (k : ℕ) : α :=
  (t.step ((k >>> 8) &&& 15) |>.step ((k >>> 4) &&& 15) |>.step (k &&& 15)).val default

/-- 4-level O(1) lookup (covers indices `< 65,536`). -/
@[inline] def Tree16.get4 {α : Type} (default : α) (t : Tree16 α) (k : ℕ) : α :=
  (t.step ((k >>> 12) &&& 15) |>.step ((k >>> 8) &&& 15) |>.step ((k >>> 4) &&& 15) |>.step (k &&& 15)).val default

/-! ### Fast Pair Index and Relabeling (`pairIdx6`, `relabelBothFast`) -/

/-- Direct table lookup for `pairIdx a b` on `a, b < 6`, `a ≠ b`. -/
def pairIdx6 (a b : ℕ) : ℕ :=
  match a, b with
  | 0, 1 | 1, 0 => 0
  | 0, 2 | 2, 0 => 1
  | 1, 2 | 2, 1 => 2
  | 0, 3 | 3, 0 => 3
  | 1, 3 | 3, 1 => 4
  | 2, 3 | 3, 2 => 5
  | 0, 4 | 4, 0 => 6
  | 1, 4 | 4, 1 => 7
  | 2, 4 | 4, 2 => 8
  | 3, 4 | 4, 3 => 9
  | 0, 5 | 5, 0 => 10
  | 1, 5 | 5, 1 => 11
  | 2, 5 | 5, 2 => 12
  | 3, 5 | 5, 3 => 13
  | _, _ => 14

lemma pairIdx6_eq {a b : ℕ} (ha : a < 6) (hb : b < 6) (hne : a ≠ b) :
    pairIdx6 a b = pairIdx a b := by
  have hdec : ∀ a < 6, ∀ b < 6, a ≠ b → pairIdx6 a b = pairIdx a b := by decide
  exact hdec a ha b hb hne

/-- Single-edge linear-AST step helper for `relabelMaskFast`. -/
@[inline] def maskBitStep (g b a_i b_i acc : ℕ) : ℕ :=
  if ((g >>> b) &&& 1) == 1 then acc ||| (1 <<< pairIdx6 a_i b_i) else acc

/-- Fast single-pass relabeling of a bitmask `g` on `n ≤ 6` vertices, extracting `p0..p5` once. -/
def relabelMaskFast (n perm g : ℕ) : ℕ :=
  let p0 := perm &&& 7
  let p1 := (perm >>> 3) &&& 7
  let p2 := (perm >>> 6) &&& 7
  let p3 := (perm >>> 9) &&& 7
  let p4 := (perm >>> 12) &&& 7
  let p5 := (perm >>> 15) &&& 7
  let acc0 := maskBitStep g 0 p0 p1 0
  if n ≤ 2 then acc0
  else
    let acc2 := maskBitStep g 2 p1 p2 (maskBitStep g 1 p0 p2 acc0)
    if n ≤ 3 then acc2
    else
      let acc5 := maskBitStep g 5 p2 p3 (maskBitStep g 4 p1 p3 (maskBitStep g 3 p0 p3 acc2))
      if n ≤ 4 then acc5
      else
        let acc9 := maskBitStep g 9 p3 p4 (maskBitStep g 8 p2 p4 (maskBitStep g 7 p1 p4 (maskBitStep g 6 p0 p4 acc5)))
        if n ≤ 5 then acc9
        else
          maskBitStep g 14 p4 p5 (maskBitStep g 13 p3 p5 (maskBitStep g 12 p2 p5 (maskBitStep g 11 p1 p5 (maskBitStep g 10 p0 p5 acc9))))

/-- Single-edge update helper for `relabelBothFast`. -/
@[inline] def relabelBothStep (g r b a_i b_i : ℕ) (acc : ℕ × ℕ) : ℕ × ℕ :=
  if ((g >>> b) &&& 1) == 1 then
    let bit := 1 <<< pairIdx6 a_i b_i
    (acc.1 ||| bit, if ((r >>> b) &&& 1) == 1 then acc.2 ||| bit else acc.2)
  else acc

/-- Simultaneous fast relabeling of `(g, r)` with `r ⊆ g` on `n ≤ 6` vertices (computes each edge image once). -/
def relabelBothFast (n perm g r : ℕ) : ℕ × ℕ :=
  let p0 := perm &&& 7
  let p1 := (perm >>> 3) &&& 7
  let p2 := (perm >>> 6) &&& 7
  let p3 := (perm >>> 9) &&& 7
  let p4 := (perm >>> 12) &&& 7
  let p5 := (perm >>> 15) &&& 7
  let s0 := relabelBothStep g r 0 p0 p1 (0, 0)
  if n ≤ 2 then s0
  else
    let s1 := relabelBothStep g r 2 p1 p2 (relabelBothStep g r 1 p0 p2 s0)
    if n ≤ 3 then s1
    else
      let s2 := relabelBothStep g r 5 p2 p3 (relabelBothStep g r 4 p1 p3 (relabelBothStep g r 3 p0 p3 s1))
      if n ≤ 4 then s2
      else
        let s3 := relabelBothStep g r 9 p3 p4 (relabelBothStep g r 8 p2 p4 (relabelBothStep g r 7 p1 p4 (relabelBothStep g r 6 p0 p4 s2)))
        if n ≤ 5 then s3
        else
          relabelBothStep g r 14 p4 p5 (relabelBothStep g r 13 p3 p5 (relabelBothStep g r 12 p2 p5 (relabelBothStep g r 11 p1 p5 (relabelBothStep g r 10 p0 p5 s3))))

lemma relabelMask_go_or (perm g m acc x : ℕ) :
    relabelMask.go perm g m (acc ||| x) = relabelMask.go perm g m acc ||| x := by
  induction m generalizing acc with
  | zero => rfl
  | succ m' ih =>
    simp only [relabelMask.go]
    split_ifs
    · rw [Nat.or_assoc, Nat.or_comm x, ← Nat.or_assoc, ih]
    · exact ih acc

lemma relabelMask_go_succ_zero (perm g m : ℕ) :
    relabelMask.go perm g (m + 1) 0 =
      if ((g >>> m) &&& 1) == 1 then
        relabelMask.go perm g m 0 ||| (1 <<< relabelPair perm m)
      else relabelMask.go perm g m 0 := by
  simp only [relabelMask.go]
  split_ifs
  · exact relabelMask_go_or perm g m 0 (1 <<< relabelPair perm m)
  · rfl

lemma relabelMaskFast_eq {n perm g : ℕ} (hn2 : 2 ≤ n) (hn6 : n ≤ 6)
    (hv : isValidPerm n perm = true) :
    relabelMaskFast n perm g = relabelMask n perm g := by
  have hp : ∀ i < n, pAt perm i < 6 := fun i hi => lt_of_lt_of_le (isValidPerm_lt hv i hi) hn6
  have hne : ∀ i < n, ∀ j < n, i ≠ j → pAt perm i ≠ pAt perm j := fun i hi j hj hij heq =>
    hij (permEquiv_inj hv hi hj heq)
  have hstep : ∀ i < n, ∀ j < n, i < j → ∀ acc,
      maskBitStep g (pairIdx i j) (pAt perm i) (pAt perm j) acc =
        if ((g >>> pairIdx i j) &&& 1) == 1 then acc ||| (1 <<< relabelPair perm (pairIdx i j)) else acc := by
    intro i hi j hj hij acc
    unfold maskBitStep
    rw [pairIdx6_eq (hp i hi) (hp j hj) (hne i hi j hj (by omega))]
    unfold relabelPair
    have hpe := pairEnd_pairIdx (lt_of_lt_of_le hi hn6) (lt_of_lt_of_le hj hn6) (by omega)
    simp only [hij, ↓reduceIte] at hpe
    rw [hpe]
  have hstep_go : ∀ i < n, ∀ j < n, i < j → ∀ b, b = pairIdx i j →
      maskBitStep g b (pAt perm i) (pAt perm j) (relabelMask.go perm g b 0) =
      relabelMask.go perm g (b + 1) 0 := by
    intro i hi j hj hij b hb
    subst hb
    rw [hstep i hi j hj hij, relabelMask_go_succ_zero]
  have hp0 : perm &&& 7 = pAt perm 0 := by simp [pAt]
  have hp1 : (perm >>> 3) &&& 7 = pAt perm 1 := rfl
  have hp2 : (perm >>> 6) &&& 7 = pAt perm 2 := rfl
  have hp3 : (perm >>> 9) &&& 7 = pAt perm 3 := rfl
  have hp4 : (perm >>> 12) &&& 7 = pAt perm 4 := rfl
  have hp5 : (perm >>> 15) &&& 7 = pAt perm 5 := rfl
  have hstep_0 : maskBitStep g 0 (pAt perm 0) (pAt perm 1) 0 = relabelMask.go perm g 1 0 :=
    hstep_go 0 (by omega) 1 (by omega) (by omega) 0 rfl
  unfold relabelMask
  interval_cases n
  · dsimp only [relabelMaskFast, sizeAt]; simp only [le_refl, ↓reduceIte]
    rw [hp0, hp1, hstep_0]
  · dsimp only [relabelMaskFast, sizeAt]
    simp only [show ¬ (3 ≤ 2) by omega, le_refl, ↓reduceIte]
    rw [hp0, hp1, hp2, hstep_0,
      hstep_go 0 (by omega) 2 (by omega) (by omega) 1 rfl,
      hstep_go 1 (by omega) 2 (by omega) (by omega) 2 rfl]
  · dsimp only [relabelMaskFast, sizeAt]
    simp only [show ¬ (4 ≤ 2) by omega, show ¬ (4 ≤ 3) by omega, le_refl, ↓reduceIte]
    rw [hp0, hp1, hp2, hp3, hstep_0,
      hstep_go 0 (by omega) 2 (by omega) (by omega) 1 rfl,
      hstep_go 1 (by omega) 2 (by omega) (by omega) 2 rfl,
      hstep_go 0 (by omega) 3 (by omega) (by omega) 3 rfl,
      hstep_go 1 (by omega) 3 (by omega) (by omega) 4 rfl,
      hstep_go 2 (by omega) 3 (by omega) (by omega) 5 rfl]
  · dsimp only [relabelMaskFast, sizeAt]
    simp only [show ¬ (5 ≤ 2) by omega, show ¬ (5 ≤ 3) by omega, show ¬ (5 ≤ 4) by omega,
      le_refl, ↓reduceIte]
    rw [hp0, hp1, hp2, hp3, hp4, hstep_0,
      hstep_go 0 (by omega) 2 (by omega) (by omega) 1 rfl,
      hstep_go 1 (by omega) 2 (by omega) (by omega) 2 rfl,
      hstep_go 0 (by omega) 3 (by omega) (by omega) 3 rfl,
      hstep_go 1 (by omega) 3 (by omega) (by omega) 4 rfl,
      hstep_go 2 (by omega) 3 (by omega) (by omega) 5 rfl,
      hstep_go 0 (by omega) 4 (by omega) (by omega) 6 rfl,
      hstep_go 1 (by omega) 4 (by omega) (by omega) 7 rfl,
      hstep_go 2 (by omega) 4 (by omega) (by omega) 8 rfl,
      hstep_go 3 (by omega) 4 (by omega) (by omega) 9 rfl]
  · dsimp only [relabelMaskFast, sizeAt]
    simp only [show ¬ (6 ≤ 2) by omega, show ¬ (6 ≤ 3) by omega, show ¬ (6 ≤ 4) by omega,
      show ¬ (6 ≤ 5) by omega, ↓reduceIte]
    rw [hp0, hp1, hp2, hp3, hp4, hp5, hstep_0,
      hstep_go 0 (by omega) 2 (by omega) (by omega) 1 rfl,
      hstep_go 1 (by omega) 2 (by omega) (by omega) 2 rfl,
      hstep_go 0 (by omega) 3 (by omega) (by omega) 3 rfl,
      hstep_go 1 (by omega) 3 (by omega) (by omega) 4 rfl,
      hstep_go 2 (by omega) 3 (by omega) (by omega) 5 rfl,
      hstep_go 0 (by omega) 4 (by omega) (by omega) 6 rfl,
      hstep_go 1 (by omega) 4 (by omega) (by omega) 7 rfl,
      hstep_go 2 (by omega) 4 (by omega) (by omega) 8 rfl,
      hstep_go 3 (by omega) 4 (by omega) (by omega) 9 rfl,
      hstep_go 0 (by omega) 5 (by omega) (by omega) 10 rfl,
      hstep_go 1 (by omega) 5 (by omega) (by omega) 11 rfl,
      hstep_go 2 (by omega) 5 (by omega) (by omega) 12 rfl,
      hstep_go 3 (by omega) 5 (by omega) (by omega) 13 rfl,
      hstep_go 4 (by omega) 5 (by omega) (by omega) 14 rfl]

lemma relabelBothFast_eq {n perm g r : ℕ} (hn2 : 2 ≤ n) (hn6 : n ≤ 6)
    (hv : isValidPerm n perm = true) (hrg : isSubmask r g = true) :
    relabelBothFast n perm g r = (relabelMask n perm g, relabelMask n perm r) := by
  rw [← relabelMaskFast_eq hn2 hn6 hv, ← relabelMaskFast_eq hn2 hn6 hv]
  have hsub : ∀ b : ℕ, (((r >>> b) &&& 1) == 1) = true → (((g >>> b) &&& 1) == 1) = true := by
    intro b hb
    rw [← nat_testBit_eq_shr_and] at hb ⊢
    exact (isSubmask_iff_testBit r g).mp hrg b hb
  have hstep_fst : ∀ b a_i b_i (acc : ℕ × ℕ),
      (relabelBothStep g r b a_i b_i acc).1 = maskBitStep g b a_i b_i acc.1 := by
    intro b a_i b_i acc; unfold relabelBothStep maskBitStep; split_ifs <;> rfl
  have hstep_snd : ∀ b a_i b_i (acc : ℕ × ℕ),
      (relabelBothStep g r b a_i b_i acc).2 = maskBitStep r b a_i b_i acc.2 := by
    intro b a_i b_i acc; unfold relabelBothStep maskBitStep
    cases hr : (((r >>> b) &&& 1) == 1)
    · cases hg : (((g >>> b) &&& 1) == 1) <;> simp
    · simp only [hsub b hr, ↓reduceIte]
  unfold relabelBothFast relabelMaskFast
  apply Prod.ext
  · interval_cases n <;> simp only [hstep_fst,
      show ¬ (3 ≤ 2) by omega, show ¬ (4 ≤ 2) by omega, show ¬ (4 ≤ 3) by omega,
      show ¬ (5 ≤ 2) by omega, show ¬ (5 ≤ 3) by omega, show ¬ (5 ≤ 4) by omega,
      show ¬ (6 ≤ 2) by omega, show ¬ (6 ≤ 3) by omega, show ¬ (6 ≤ 4) by omega,
      show ¬ (6 ≤ 5) by omega, le_refl, ↓reduceIte]
  · interval_cases n <;> simp only [hstep_snd,
      show ¬ (3 ≤ 2) by omega, show ¬ (4 ≤ 2) by omega, show ¬ (4 ≤ 3) by omega,
      show ¬ (5 ≤ 2) by omega, show ¬ (5 ≤ 3) by omega, show ¬ (5 ≤ 4) by omega,
      show ¬ (6 ≤ 2) by omega, show ¬ (6 ≤ 3) by omega, show ¬ (6 ≤ 4) by omega,
      show ¬ (6 ≤ 5) by omega, le_refl, ↓reduceIte]

/-! ### Structural Generator of All `n!` Packed Permutations (`n = 2..6`) -/

/-- Structural inner loop (`Nat.rec`, zero `WellFounded.fix`) for `genPerms`. -/
def genPermsLoop (shift used : ℕ) (subFn : ℕ → List ℕ) : ℕ → List ℕ → List ℕ
  | 0, acc => acc
  | d' + 1, acc =>
    let acc' :=
      if ((used >>> d') &&& 1) == 0 then
        (subFn (used ||| (1 <<< d'))).map (fun tail => (d' <<< shift) ||| tail) ++ acc
      else acc
    genPermsLoop shift used subFn d' acc'

/-- Structural outer recursion (`Nat.rec`, zero `WellFounded.fix`) for `genPerms`. -/
def genPermsGo (n : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => [0]
  | r + 1, used => genPermsLoop (3 * r) used (genPermsGo n r) n []

/-- Structural generator of all `n!` packed permutations on `Fin n` (sorted strictly increasing). -/
def genPerms (n : ℕ) : List ℕ := genPermsGo n n 0

/-- Check strictly increasing list of `ℕ` (O(N) kernel `Nodup` proof). -/
def isStrictlyInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictlyInc (b :: rest)

lemma isStrictlyInc_nodup {L : List ℕ} (h : isStrictlyInc L = true) : L.Nodup := by
  have haux : ∀ L, isStrictlyInc L = true → L.Pairwise (· < ·) := by
    intro L
    induction L with
    | nil => intro _; exact List.Pairwise.nil
    | cons a bs ih =>
      cases bs with
      | nil => intro _; exact List.pairwise_singleton _ _
      | cons b cs =>
        intro h1
        simp only [isStrictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h1
        have hp := ih h1.2
        refine List.Pairwise.cons ?_ hp
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxc
        · exact h1.1
        · exact lt_trans h1.1 (List.rel_of_pairwise_cons hp hxc)
  exact (haux L h).imp fun hlt => ne_of_lt hlt

/-- Pack a permutation `σ : Equiv.Perm (Fin n)` into a `3*n`-bit `Nat`. -/
def packPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (List.finRange n).foldl (fun acc i => acc ||| ((σ i).1 <<< (3 * i.1))) 0

lemma permEquiv_inj_packed {n p1 p2 : ℕ} (_hn : n ≤ 6)
    (hv1 : isValidPerm n p1 = true) (hv2 : isValidPerm n p2 = true)
    (h1 : p1 < 1 <<< (3 * n)) (h2 : p2 < 1 <<< (3 * n))
    (heq : permEquiv n p1 hv1 = permEquiv n p2 hv2) : p1 = p2 := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 3 * n
  · let i := k / 3
    let r := k % 3
    have hi : i < n := by omega
    have hr : r < 3 := by omega
    have hval : pAt p1 i = pAt p2 i := by
      have := congrArg (fun f : Fin n ≃ Fin n => (f ⟨i, hi⟩).1) heq
      exact this
    have htb : ∀ p, (pAt p i).testBit r = p.testBit (3 * i + r) := by
      intro p
      unfold pAt
      rw [Nat.testBit_and, Nat.testBit_shiftRight]
      have h7 : (7 : ℕ).testBit r = true := by interval_cases r <;> decide
      rw [h7, Bool.and_true]
    have hkr : 3 * i + r = k := by omega
    rw [← hkr, ← htb p1, ← htb p2, hval]
  · have hb1 : p1.testBit k = false := by
      apply testBit_false_of_lt_pow
      rw [Nat.shiftLeft_eq, one_mul] at h1
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    have hb2 : p2.testBit k = false := by
      apply testBit_false_of_lt_pow
      rw [Nat.shiftLeft_eq, one_mul] at h2
      exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) (by omega))
    rw [hb1, hb2]

lemma genPerms_ok_all :
    ∀ n ∈ ([2, 3, 4, 5, 6] : List ℕ),
      let P := genPerms n
      P.length == Nat.factorial n &&
      isStrictlyInc P &&
      P.all (fun p => isValidPerm n p && decide (p < 1 <<< (3 * n))) = true := by
  decide +kernel

lemma genPerms_spec {n : ℕ} (hn2 : 2 ≤ n) (hn6 : n ≤ 6) :
    (genPerms n).Nodup ∧
    (genPerms n).length = Nat.factorial n ∧
    ∀ p ∈ genPerms n, isValidPerm n p = true ∧ p < 1 <<< (3 * n) := by
  have hmem : n ∈ ([2, 3, 4, 5, 6] : List ℕ) := by interval_cases n <;> simp
  have h := genPerms_ok_all n hmem
  dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨isStrictlyInc_nodup h.1.2, h.1.1, h.2⟩

/-- Group action of `Equiv.Perm (Fin n)` on `sizeAt n`-bit graph/red masks. -/
def actMask {n : ℕ} (_hn : n ≤ 6) (σ : Equiv.Perm (Fin n)) (g : ℕ) : ℕ :=
  (List.finRange (sizeAt n)).foldl (fun acc b =>
    if g.testBit b.1 then
      let (i, j) := pairEnd b.1
      if h : i < n ∧ j < n then acc ||| (1 <<< pairIdx (σ ⟨i, h.1⟩).1 (σ ⟨j, h.2⟩).1) else acc
    else acc) 0

lemma relabelMask_eq_actMask {n perm g : ℕ} (hn : n ≤ 6) (hv : isValidPerm n perm = true) :
    relabelMask n perm g = actMask hn (permEquiv n perm hv) g := by
  apply Nat.eq_of_testBit_eq; intro k
  have h1 : (relabelMask n perm g).testBit k = true ↔
      ∃ b < sizeAt n, g.testBit b = true ∧ relabelPair perm b = k := by
    have hgo : ∀ m acc, (relabelMask.go perm g m acc).testBit k = true ↔
        acc.testBit k = true ∨ ∃ b < m, g.testBit b = true ∧ relabelPair perm b = k := by
      intro m
      induction m with
      | zero => intro acc; simp [relabelMask.go]
      | succ m' ih =>
        intro acc
        simp only [relabelMask.go, ih, ← nat_testBit_eq_shr_and]
        split_ifs with hb
        · simp only [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft_eq]
          constructor
          · rintro ((hacc | heq) | ⟨b, hbm, hgb, hrb⟩)
            · exact Or.inl hacc
            · exact Or.inr ⟨m', by omega, hb, heq⟩
            · exact Or.inr ⟨b, by omega, hgb, hrb⟩
          · rintro (hacc | ⟨b, hbm, hgb, hrb⟩)
            · exact Or.inl (Or.inl hacc)
            · by_cases h : b < m'
              · exact Or.inr ⟨b, h, hgb, hrb⟩
              · have : b = m' := by omega
                subst this; exact Or.inl (Or.inr hrb)
        · constructor
          · rintro (hacc | ⟨b, hbm, hgb, hrb⟩)
            · exact Or.inl hacc
            · exact Or.inr ⟨b, by omega, hgb, hrb⟩
          · rintro (hacc | ⟨b, hbm, hgb, hrb⟩)
            · exact Or.inl hacc
            · by_cases h : b < m'
              · exact Or.inr ⟨b, h, hgb, hrb⟩
              · have : b = m' := by omega
                subst this; exact absurd hgb hb
    unfold relabelMask; simpa using hgo (sizeAt n) 0
  have h2 : (actMask hn (permEquiv n perm hv) g).testBit k = true ↔
      ∃ b < sizeAt n, g.testBit b = true ∧ relabelPair perm b = k := by
    let f : ℕ → Fin (sizeAt n) → ℕ := fun acc b =>
      if g.testBit b.1 then
        let (i, j) := pairEnd b.1
        if h : i < n ∧ j < n then acc ||| (1 <<< pairIdx (permEquiv n perm hv ⟨i, h.1⟩).1 (permEquiv n perm hv ⟨j, h.2⟩).1) else acc
      else acc
    have hfold : ∀ (L : List (Fin (sizeAt n))) (acc : ℕ),
        (L.foldl f acc).testBit k = true ↔
        acc.testBit k = true ∨ ∃ b ∈ L, g.testBit b.1 = true ∧ relabelPair perm b.1 = k := by
      intro L
      induction L with
      | nil => intro acc; simp
      | cons x xs ih =>
        intro acc
        simp only [List.foldl_cons, ih]
        dsimp only [f]
        have hpe := pairEnd_lt_of_lt_sizeAt hn x.2
        have hlt : (pairEnd x.1).1 < n ∧ (pairEnd x.1).2 < n := ⟨by omega, hpe.2.1⟩
        have hpair : pairIdx (permEquiv n perm hv ⟨(pairEnd x.1).1, hlt.1⟩).1
            (permEquiv n perm hv ⟨(pairEnd x.1).2, hlt.2⟩).1 = relabelPair perm x.1 := rfl
        split_ifs with hx
        · simp only [hpair, Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft_eq]
          constructor
          · rintro ((hacc | heq) | ⟨b, hbm, hgb, hrb⟩)
            · exact Or.inl hacc
            · exact Or.inr ⟨x, List.mem_cons_self, hx, heq⟩
            · exact Or.inr ⟨b, List.mem_cons_of_mem x hbm, hgb, hrb⟩
          · rintro (hacc | ⟨b, hbm, hgb, hrb⟩)
            · exact Or.inl (Or.inl hacc)
            · rcases List.mem_cons.mp hbm with rfl | hbm'
              · exact Or.inl (Or.inr hrb)
              · exact Or.inr ⟨b, hbm', hgb, hrb⟩
        · constructor
          · rintro (hacc | ⟨b, hbm, hgb, hrb⟩)
            · exact Or.inl hacc
            · exact Or.inr ⟨b, List.mem_cons_of_mem x hbm, hgb, hrb⟩
          · rintro (hacc | ⟨b, hbm, hgb, hrb⟩)
            · exact Or.inl hacc
            · rcases List.mem_cons.mp hbm with rfl | hbm'
              · exact absurd hgb hx
              · exact Or.inr ⟨b, hbm', hgb, hrb⟩
    unfold actMask
    rw [hfold (List.finRange (sizeAt n)) 0]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_finRange, true_and]
    exact ⟨fun ⟨b, h1, h2⟩ => ⟨b.1, b.2, h1, h2⟩, fun ⟨b, hb, h1, h2⟩ => ⟨⟨b, hb⟩, h1, h2⟩⟩
  exact Bool.eq_iff_iff.mpr (h1.trans h2.symm)

/-- Explicit bijection between `{p ∈ (genPerms n).toFinset}` and `Equiv.Perm (Fin n)`. -/
noncomputable def genPermsEquiv {n : ℕ} (hn2 : 2 ≤ n) (hn6 : n ≤ 6) :
    {p // p ∈ (genPerms n).toFinset} ≃ Equiv.Perm (Fin n) := by
  have hspec := genPerms_spec hn2 hn6
  let toF : {p // p ∈ (genPerms n).toFinset} → Equiv.Perm (Fin n) :=
    fun ⟨p, hp⟩ => permEquiv n p (hspec.2.2 p (List.mem_toFinset.mp hp)).1
  have hinj : Function.Injective toF := by
    intro ⟨p1, hp1⟩ ⟨p2, hp2⟩ heq
    have hs1 := hspec.2.2 p1 (List.mem_toFinset.mp hp1)
    have hs2 := hspec.2.2 p2 (List.mem_toFinset.mp hp2)
    exact Subtype.ext (permEquiv_inj_packed hn6 hs1.1 hs2.1 hs1.2 hs2.2 heq)
  have hcard : Fintype.card {p // p ∈ (genPerms n).toFinset} = Fintype.card (Equiv.Perm (Fin n)) := by
    rw [Fintype.card_coe, List.toFinset_card_of_nodup hspec.1, hspec.2.1, Fintype.card_perm, Fintype.card_fin]
  exact Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr ⟨hinj, hcard⟩)

lemma actMask_lt {n : ℕ} (hn : n ≤ 6) (σ : Equiv.Perm (Fin n)) (g : ℕ) :
    actMask hn σ g < 1 <<< sizeAt n := by
  rw [Nat.shiftLeft_eq, one_mul]
  apply Nat.lt_pow_two_of_testBit
  intro k hk
  by_contra h
  simp only [Bool.not_eq_false] at h
  -- Every bit set by `actMask` is `pairIdx (σ i) (σ j) < sizeAt n`
  have hfold : ∀ (L : List (Fin (sizeAt n))) (acc : ℕ),
      acc.testBit k = false →
      ((L.foldl (fun acc b =>
        if g.testBit b.1 then
          let (i, j) := pairEnd b.1
          if h : i < n ∧ j < n then acc ||| (1 <<< pairIdx (σ ⟨i, h.1⟩).1 (σ ⟨j, h.2⟩).1) else acc
        else acc) acc).testBit k) = false := by
    intro L
    induction L with
    | nil => intro acc hacc; exact hacc
    | cons x xs ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih
      split_ifs with hx hlt
      · have hpe := pairEnd_lt_of_lt_sizeAt hn x.2
        have hne : (σ ⟨(pairEnd x.1).1, hlt.1⟩).1 ≠ (σ ⟨(pairEnd x.1).2, hlt.2⟩).1 := by
          intro heq
          have := σ.injective (Fin.ext heq)
          have := congrArg Fin.val this; dsimp only at this; omega
        have hlt_p : pairIdx (σ ⟨(pairEnd x.1).1, hlt.1⟩).1 (σ ⟨(pairEnd x.1).2, hlt.2⟩).1 < sizeAt n :=
          pairIdx_lt_sizeAt (σ _).2 (σ _).2 hne
        rw [Nat.testBit_or, hacc, testBit_one_shiftLeft_ne (by omega)]; rfl
      · exact hacc
      · exact hacc
  unfold actMask at h
  rw [hfold (List.finRange (sizeAt n)) 0 (Nat.zero_testBit k)] at h
  exact absurd h (by decide)

lemma actMask_hasEdge {n : ℕ} (hn : n ≤ 6) (σ : Equiv.Perm (Fin n)) (g : ℕ) (a b : Fin n) :
    hasEdge (actMask hn σ g) (σ a).1 (σ b).1 = hasEdge g a.1 b.1 := by
  by_cases hn2 : 2 ≤ n
  · obtain ⟨⟨p, hp⟩, hpeq⟩ := (genPermsEquiv hn2 hn).surjective σ
    have hv := (genPerms_spec hn2 hn).2.2 p (List.mem_toFinset.mp hp)
    have hσ : permEquiv n p hv.1 = σ := hpeq
    rw [← hσ, ← relabelMask_eq_actMask hn hv.1]
    exact relabelMask_hasEdge hn hv.1 a b
  · have hab : a = b := Fin.ext (by omega)
    subst hab; simp [hasEdge_irrefl]

lemma actMask_one {n g : ℕ} (hn : n ≤ 6) (hg : g < 1 <<< sizeAt n) :
    actMask hn 1 g = g := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < sizeAt n
  · rcases pairEnd_lt_of_lt_sizeAt hn hk with ⟨h1, h2, hidx⟩
    have h := actMask_hasEdge hn 1 g ⟨(pairEnd k).1, by omega⟩ ⟨(pairEnd k).2, h2⟩
    simp only [Equiv.Perm.coe_one, id_eq] at h
    apply Bool.eq_iff_iff.mpr
    have hiff := congrArg (· = true) h
    simp only [hasEdge_iff_testBit, show (pairEnd k).1 ≠ (pairEnd k).2 by omega, ne_eq,
      not_false_eq_true, true_and, hidx] at hiff
    exact Iff.of_eq hiff
  · have h1 : (actMask hn 1 g).testBit k = false := by
      apply testBit_false_of_lt_pow
      have hlt := actMask_lt hn 1 g
      rw [Nat.shiftLeft_eq, one_mul] at hlt
      exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : g.testBit k = false := by
      apply testBit_false_of_lt_pow
      rw [Nat.shiftLeft_eq, one_mul] at hg
      exact lt_of_lt_of_le hg (Nat.pow_le_pow_right (by omega) (by omega))
    rw [h1, h2]

lemma actMask_mul {n g : ℕ} (hn : n ≤ 6) (σ τ : Equiv.Perm (Fin n)) :
    actMask hn (σ * τ) g = actMask hn σ (actMask hn τ g) := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < sizeAt n
  · rcases pairEnd_lt_of_lt_sizeAt hn hk with ⟨h1, h2, hidx⟩
    let a : Fin n := ⟨(pairEnd k).1, by omega⟩
    let b : Fin n := ⟨(pairEnd k).2, h2⟩
    have hL := actMask_hasEdge hn (σ * τ) g (τ.symm (σ.symm a)) (τ.symm (σ.symm b))
    have hR1 := actMask_hasEdge hn σ (actMask hn τ g) (σ.symm a) (σ.symm b)
    have hR2 := actMask_hasEdge hn τ g (τ.symm (σ.symm a)) (τ.symm (σ.symm b))
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.apply_symm_apply] at hL hR1 hR2
    have heq : hasEdge (actMask hn (σ * τ) g) a.1 b.1 = hasEdge (actMask hn σ (actMask hn τ g)) a.1 b.1 := by
      rw [hL, hR1, hR2]
    apply Bool.eq_iff_iff.mpr
    have hiff := congrArg (· = true) heq
    simp only [hasEdge_iff_testBit, show a.1 ≠ b.1 by dsimp [a, b]; omega, ne_eq,
      not_false_eq_true, true_and, a, b, hidx] at hiff
    exact Iff.of_eq hiff
  · have h1 : (actMask hn (σ * τ) g).testBit k = false := by
      apply testBit_false_of_lt_pow
      have hlt := actMask_lt hn (σ * τ) g
      rw [Nat.shiftLeft_eq, one_mul] at hlt
      exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : (actMask hn σ (actMask hn τ g)).testBit k = false := by
      apply testBit_false_of_lt_pow
      have hlt := actMask_lt hn σ (actMask hn τ g)
      rw [Nat.shiftLeft_eq, one_mul] at hlt
      exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
    rw [h1, h2]

lemma actMask_preserves_submask {n g r : ℕ} (hn : n ≤ 6) (σ : Equiv.Perm (Fin n))
    (hrg : isSubmask r g = true) :
    isSubmask (actMask hn σ r) (actMask hn σ g) = true := by
  rw [isSubmask_iff_testBit]
  intro k hk
  by_cases hks : k < sizeAt n
  · rcases pairEnd_lt_of_lt_sizeAt hn hks with ⟨h1, h2, hidx⟩
    let a : Fin n := ⟨(pairEnd k).1, by omega⟩
    let b : Fin n := ⟨(pairEnd k).2, h2⟩
    have ha : hasEdge (actMask hn σ r) a.1 b.1 = true := by
      rw [hasEdge_iff_testBit]; exact ⟨by dsimp [a, b]; omega, by rwa [hidx]⟩
    have h1' := actMask_hasEdge hn σ r (σ.symm a) (σ.symm b)
    simp only [Equiv.apply_symm_apply] at h1'
    rw [h1', hasEdge_iff_testBit] at ha
    have hg' : hasEdge g (σ.symm a).1 (σ.symm b).1 = true := by
      rw [hasEdge_iff_testBit]
      exact ⟨ha.1, (isSubmask_iff_testBit r g).mp hrg _ ha.2⟩
    have h2' := actMask_hasEdge hn σ g (σ.symm a) (σ.symm b)
    simp only [Equiv.apply_symm_apply] at h2'
    rw [← h2', hasEdge_iff_testBit] at hg'
    exact hidx ▸ hg'.2
  · have hlt := actMask_lt hn σ r
    rw [Nat.shiftLeft_eq, one_mul] at hlt
    have hf : (actMask hn σ r).testBit k = false :=
      testBit_false_of_lt_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [hf] at hk; exact absurd hk (by decide)

lemma actMask_preserves_pos {n r : ℕ} (hn : n ≤ 6) (σ : Equiv.Perm (Fin n))
    (hr : r < 1 <<< sizeAt n) (hr0 : 0 < r) :
    0 < actMask hn σ r := by
  by_contra h0
  have hz : actMask hn σ r = 0 := by omega
  have hinv := actMask_mul hn σ⁻¹ σ (g := r)
  rw [inv_mul_cancel, actMask_one hn hr, hz] at hinv
  have hzero : actMask hn σ⁻¹ 0 = 0 := by
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < sizeAt n
    · rcases pairEnd_lt_of_lt_sizeAt hn hk with ⟨h1, h2, hidx⟩
      have h := actMask_hasEdge hn σ⁻¹ 0 (σ ⟨(pairEnd k).1, by omega⟩) (σ ⟨(pairEnd k).2, h2⟩)
      have ha1 : σ⁻¹ (σ ⟨(pairEnd k).1, by omega⟩) = ⟨(pairEnd k).1, by omega⟩ := Equiv.symm_apply_apply σ _
      have ha2 : σ⁻¹ (σ ⟨(pairEnd k).2, h2⟩) = ⟨(pairEnd k).2, h2⟩ := Equiv.symm_apply_apply σ _
      rw [ha1, ha2] at h
      have h0e : hasEdge 0 (σ ⟨(pairEnd k).1, by omega⟩).1 (σ ⟨(pairEnd k).2, h2⟩).1 = false := by
        simp [hasEdge]
      rw [h0e] at h
      rw [Nat.zero_testBit]
      by_contra htb; simp only [Bool.not_eq_false] at htb
      have : hasEdge (actMask hn σ⁻¹ 0) (pairEnd k).1 (pairEnd k).2 = true := by
        rw [hasEdge_iff_testBit]; exact ⟨by omega, by rwa [hidx]⟩
      rw [this] at h; exact absurd h (by decide)
    · rw [Nat.zero_testBit]
      apply testBit_false_of_lt_pow
      have hlt := actMask_lt hn σ⁻¹ 0
      rw [Nat.shiftLeft_eq, one_mul] at hlt
      exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
  rw [hzero] at hinv; omega

lemma actMask_preserves_linked {n g r : ℕ} (hn : n ≤ 6) (σ : Equiv.Perm (Fin n))
    (_hrg : isSubmask r g = true) (_hg : g < 1 <<< sizeAt n)
    (hlink : isLinkedMask g r = true) :
    isLinkedMask (actMask hn σ g) (actMask hn σ r) = true := by
  rw [isLinkedMask_eq_true_iff] at hlink ⊢
  intro e he15 f hfe hre hrf
  have hr_lt := actMask_lt hn σ r
  have he_sz : e < sizeAt n := by
    by_contra hge
    have : (actMask hn σ r).testBit e = false := by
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
  let a' := σ.symm a; let b' := σ.symm b; let c' := σ.symm c; let d' := σ.symm d
  have hab' : a'.1 ≠ b'.1 := fun h => by have := σ.symm.injective (Fin.ext h); have := congrArg Fin.val this; dsimp [a, b] at this; omega
  have hcd' : c'.1 ≠ d'.1 := fun h => by have := σ.symm.injective (Fin.ext h); have := congrArg Fin.val this; dsimp [c, d] at this; omega
  have he' : r.testBit (pairIdx a'.1 b'.1) = true := by
    have h := actMask_hasEdge hn σ r a' b'
    simp only [a', b', Equiv.apply_symm_apply] at h
    have h1 : hasEdge (actMask hn σ r) a.1 b.1 = true := by
      rw [hasEdge_iff_testBit]; exact ⟨by dsimp [a, b]; omega, by rwa [heidx]⟩
    rw [h1] at h
    exact ((hasEdge_iff_testBit r a'.1 b'.1).mp h.symm).2
  have hf' : r.testBit (pairIdx c'.1 d'.1) = true := by
    have h := actMask_hasEdge hn σ r c' d'
    simp only [c', d', Equiv.apply_symm_apply] at h
    have h1 : hasEdge (actMask hn σ r) c.1 d.1 = true := by
      rw [hasEdge_iff_testBit]; exact ⟨by dsimp [c, d]; omega, by rwa [hfidx]⟩
    rw [h1] at h
    exact ((hasEdge_iff_testBit r c'.1 d'.1).mp h.symm).2
  let e' := pairIdx a'.1 b'.1
  let f' := pairIdx c'.1 d'.1
  have he'lt : e' < 15 := lt_of_lt_of_le (pairIdx_lt_sizeAt a'.2 b'.2 hab') (by interval_cases n <;> decide)
  have hf'lt : f' < 15 := lt_of_lt_of_le (pairIdx_lt_sizeAt c'.2 d'.2 hcd') (by interval_cases n <;> decide)
  have hne' : e' ≠ f' := by
    intro heq
    have h1 := pairIdx_injective_unordered (lt_of_lt_of_le a'.2 hn) (lt_of_lt_of_le b'.2 hn)
      (lt_of_lt_of_le c'.2 hn) (lt_of_lt_of_le d'.2 hn) hab' hcd' heq
    rcases h1 with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
    · have hae : a = c := by simpa [a', c'] using congrArg σ (Fin.ext ha')
      have hbe : b = d := by simpa [b', d'] using congrArg σ (Fin.ext hb')
      have : e = f := by rw [← heidx, ← hfidx]; exact congrArg₂ pairIdx (congrArg Fin.val hae) (congrArg Fin.val hbe)
      omega
    · have hae : a = d := by simpa [a', d'] using congrArg σ (Fin.ext ha')
      have hbe : b = c := by simpa [b', c'] using congrArg σ (Fin.ext hb')
      have : e = f := by
        rw [← heidx, ← hfidx, pairIdx_comm (i := c.1) (j := d.1)]
        exact congrArg₂ pairIdx (congrArg Fin.val hae) (congrArg Fin.val hbe)
      omega
  have hj' : isJoined g e' f' = true := by
    by_cases hlt : f' < e'
    · exact hlink e' he'lt f' hlt he' hf'
    · rw [isJoined_symm]; exact hlink f' hf'lt e' (by omega) hf' he'
  -- Transport the witnessing edge from `(e', f')` in `g` to `(e, f)` in `actMask hn σ g`
  have hpe' := pairEnd_pairIdx (lt_of_lt_of_le a'.2 hn) (lt_of_lt_of_le b'.2 hn) hab'
  have hpf' := pairEnd_pairIdx (lt_of_lt_of_le c'.2 hn) (lt_of_lt_of_le d'.2 hn) hcd'
  have htr : ∀ x y : Fin n, hasEdge g (σ.symm x).1 (σ.symm y).1 = true →
      hasEdge (actMask hn σ g) x.1 y.1 = true := by
    intro x y hxy
    have h := actMask_hasEdge hn σ g (σ.symm x) (σ.symm y)
    simp only [Equiv.apply_symm_apply] at h; rw [h, hxy]
  unfold isJoined at hj' ⊢
  dsimp only [e', f'] at hj'
  rw [hpe', hpf'] at hj'
  split_ifs at hj' <;> simp only [Bool.or_eq_true] at hj' ⊢ <;>
    rcases hj' with ((h | h) | h) | h
  all_goals first
    | (left; left; left; exact htr a c h)
    | (left; left; right; exact htr a d h)
    | (left; right; exact htr b c h)
    | (right; exact htr b d h)

/-! ### Master Orbit-Stabilizer Partition & Summation Theorem -/

/-- Valid labeled colored patterns of order `n`: `\mathcal{L}_n`. -/
def validColoredSet (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (1 <<< sizeAt n) ×ˢ Finset.range (1 <<< sizeAt n)).filter
    (fun p => validColored n p.1 p.2 = true)

/-- Valid linked red submasks of a fixed graph `g` on `n` vertices: `R(g)`. -/
def linkedRedSet (n g : ℕ) : Finset ℕ :=
  (Finset.range (1 <<< sizeAt n)).filter (fun r => 0 < r && isSubmask r g && isLinkedMask g r)

/-- Exact automorphism count `|Aut(n, g, r)|` via `genPerms n`. -/
def autCount (n g r : ℕ) : ℕ :=
  ((genPerms n).filter (fun p => relabelMaskFast n p g == g && relabelMaskFast n p r == r)).length

lemma autCount_eq_card_stab {n g r : ℕ} (hn2 : 2 ≤ n) (hn6 : n ≤ 6) :
    autCount n g r = (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
      actMask hn6 σ g = g ∧ actMask hn6 σ r = r)).card := by
  have hspec := genPerms_spec hn2 hn6
  unfold autCount
  rw [← List.toFinset_card_of_nodup (hspec.1.filter _)]
  refine Finset.card_bij (fun p hp => permEquiv n p (hspec.2.2 p (List.mem_filter.mp (List.mem_toFinset.mp hp)).1).1)
    ?_ ?_ ?_
  · intro p hp
    rw [List.mem_toFinset, List.mem_filter] at hp
    have hv := (hspec.2.2 p hp.1).1
    have hf := hp.2
    simp only [Bool.and_eq_true, beq_iff_eq] at hf
    rw [relabelMaskFast_eq hn2 hn6 hv, relabelMaskFast_eq hn2 hn6 hv,
        relabelMask_eq_actMask hn6 hv, relabelMask_eq_actMask hn6 hv] at hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
  · intro p1 hp1 p2 hp2 heq
    rw [List.mem_toFinset, List.mem_filter] at hp1 hp2
    have hs1 := hspec.2.2 p1 hp1.1
    have hs2 := hspec.2.2 p2 hp2.1
    exact permEquiv_inj_packed hn6 hs1.1 hs2.1 hs1.2 hs2.2 heq
  · intro σ hσ
    rw [Finset.mem_filter] at hσ
    obtain ⟨⟨p, hp⟩, hpeq⟩ := (genPermsEquiv hn2 hn6).surjective σ
    have hpm : p ∈ genPerms n := List.mem_toFinset.mp hp
    have hv := (hspec.2.2 p hpm).1
    have hσeq : permEquiv n p hv = σ := hpeq
    refine ⟨p, ?_, hσeq⟩
    rw [List.mem_toFinset, List.mem_filter]
    refine ⟨hpm, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq]
    rw [relabelMaskFast_eq hn2 hn6 hv, relabelMaskFast_eq hn2 hn6 hv,
        relabelMask_eq_actMask hn6 hv, relabelMask_eq_actMask hn6 hv, hσeq]
    exact hσ.2

lemma autCount_pos {n g r : ℕ} (hn2 : 2 ≤ n) (hn6 : n ≤ 6)
    (hg : g < 1 <<< sizeAt n) (hr : r < 1 <<< sizeAt n) :
    0 < autCount n g r := by
  rw [autCount_eq_card_stab hn2 hn6]
  exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, actMask_one hn6 hg, actMask_one hn6 hr⟩⟩

/-- Orbit-Stabilizer for `Equiv.Perm (Fin n)` acting on a single pair `(g, r)`. -/
lemma sum_perm_eq_aut_mul_orbit {n g r : ℕ} (hn2 : 2 ≤ n) (hn6 : n ≤ 6)
    (hg : g < 1 <<< sizeAt n) (hr : r < 1 <<< sizeAt n) (c : ℕ → ℕ → ℝ) :
    let orb : Finset (ℕ × ℕ) := Finset.univ.image (fun σ : Equiv.Perm (Fin n) => (actMask hn6 σ g, actMask hn6 σ r))
    (∑ σ : Equiv.Perm (Fin n), c (actMask hn6 σ g) (actMask hn6 σ r)) =
      (autCount n g r : ℝ) * ∑ p ∈ orb, c p.1 p.2 := by
  intro orb
  rw [autCount_eq_card_stab hn2 hn6]
  let stab : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun σ => actMask hn6 σ g = g ∧ actMask hn6 σ r = r)
  have hfiber : ∀ p ∈ orb,
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => (actMask hn6 σ g, actMask hn6 σ r) = p)).card = stab.card := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨τ, _, rfl⟩
    refine Finset.card_bij (fun σ _ => τ⁻¹ * σ) ?_ ?_ ?_
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      simp only [Prod.mk.injEq] at hσ
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [actMask_mul, hσ.2.1, ← actMask_mul, inv_mul_cancel, actMask_one hn6 hg]
      · rw [actMask_mul, hσ.2.2, ← actMask_mul, inv_mul_cancel, actMask_one hn6 hr]
    · intro σ1 _ σ2 _ heq
      exact mul_left_cancel heq
    · intro α hα
      rw [Finset.mem_filter] at hα
      refine ⟨τ * α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, inv_mul_cancel_left τ α⟩
      simp only [actMask_mul, hα.2.1, hα.2.2]
  have hpart : (Finset.univ : Finset (Equiv.Perm (Fin n))) =
      orb.biUnion (fun p => Finset.univ.filter (fun σ => (actMask hn6 σ g, actMask hn6 σ r) = p)) := by
    ext σ; simp [orb]; exact ⟨σ, rfl, rfl⟩
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hconst : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => (actMask hn6 σ g, actMask hn6 σ r) = p),
        c (actMask hn6 σ g) (actMask hn6 σ r) = c p.1 p.2 := by
      intro σ hσ
      rw [Finset.mem_filter] at hσ
      have h1 := congrArg Prod.fst hσ.2
      have h2 := congrArg Prod.snd hσ.2
      dsimp only at h1 h2; rw [h1, h2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfiber p hp]
  · intro p1 _ p2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro σ h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)

/-- Orbit-Stabilizer cardinality for a subgroup `A ⊆ Equiv.Perm (Fin n)` acting on `r` (for max-orbit red partition). -/
lemma card_orbit_subgroup {n r : ℕ} (hn : n ≤ 6) (hr : r < 1 <<< sizeAt n)
    (A : Finset (Equiv.Perm (Fin n)))
    (hclosed : ∀ α ∈ A, ∀ β ∈ A, α * β ∈ A)
    (hinv : ∀ α ∈ A, α⁻¹ ∈ A) :
    let orb : Finset ℕ := A.image (fun α => actMask hn α r)
    let stab : Finset (Equiv.Perm (Fin n)) := A.filter (fun α => actMask hn α r = r)
    orb.card * stab.card = A.card := by
  intro orb stab
  have hfiber : ∀ x ∈ orb, (A.filter (fun α => actMask hn α r = x)).card = stab.card := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨τ, hτ, rfl⟩
    refine Finset.card_bij (fun α _ => τ⁻¹ * α) ?_ ?_ ?_
    · intro α hα
      rw [Finset.mem_filter] at hα ⊢
      refine ⟨hclosed _ (hinv τ hτ) _ hα.1, ?_⟩
      rw [actMask_mul, hα.2, ← actMask_mul, inv_mul_cancel, actMask_one hn hr]
    · intro α1 _ α2 _ heq; exact mul_left_cancel heq
    · intro β hβ
      rw [Finset.mem_filter] at hβ
      refine ⟨τ * β, Finset.mem_filter.mpr ⟨hclosed τ hτ β hβ.1, ?_⟩, inv_mul_cancel_left τ β⟩
      rw [actMask_mul, hβ.2]
  have hpart : A = orb.biUnion (fun x => A.filter (fun α => actMask hn α r = x)) := by
    ext α; simp only [Finset.mem_biUnion, Finset.mem_filter, orb, Finset.mem_image]
    exact ⟨fun hα => ⟨actMask hn α r, ⟨α, hα, rfl⟩, hα, rfl⟩, fun ⟨_, _, hα, _⟩ => hα⟩
  conv_rhs => rw [hpart]
  rw [Finset.card_biUnion]
  · rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  · intro x1 _ x2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro α h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)

/-- Connectedness `isConnected n g = true` is invariant under graph relabeling `actMask hn σ g`. -/
lemma actMask_preserves_connected {n g : ℕ} (hn1 : 1 ≤ n) (hn6 : n ≤ 6)
    (σ : Equiv.Perm (Fin n)) (hconn : isConnected n g = true) :
    isConnected n (actMask hn6 σ g) = true := by
  let g' := actMask hn6 σ g
  have hstep_tb : ∀ r k, (reachStep n g' r).testBit k = true →
      k < n ∨ r.testBit k = true := by
    intro r k hk
    unfold reachStep at hk
    rw [reachStep_go_testBit] at hk
    rcases hk with hr | ⟨i, hi, j, hji, _, _, hki | hkj⟩
    · exact Or.inr hr
    · subst hki; exact Or.inl hi
    · subst hkj; exact Or.inl (by omega)
  have hiter_lt : ∀ t k, n ≤ k → (isConnected.iter n g' t 1).testBit k = false := by
    intro t
    induction t with
    | zero =>
      intro k hk
      simp only [isConnected.iter]
      by_contra h; simp only [Bool.not_eq_false] at h
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h; omega
    | succ t ih =>
      intro k hk
      simp only [isConnected.iter]
      -- Note: `iter (t+1) r = iter t (reachStep n g' r)`
      -- Prove the invariant for general `r` with all bits ≥ n false!
      suffices hgen : ∀ r, (∀ m ≥ n, r.testBit m = false) →
          ∀ m ≥ n, (isConnected.iter n g' t r).testBit m = false by
        apply hgen (reachStep n g' 1) _ k hk
        intro m hm
        by_contra h; simp only [Bool.not_eq_false] at h
        rcases hstep_tb 1 m h with hlt | h1
        · omega
        · rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h1; omega
      clear ih k hk
      induction t with
      | zero => intro r hr m hm; exact hr m hm
      | succ s ihs =>
        intro r hr m hm
        apply ihs (reachStep n g' r) _ m hm
        intro x hx
        by_contra h; simp only [Bool.not_eq_false] at h
        rcases hstep_tb r x h with hlt | hrx
        · omega
        · rw [hr x hx] at hrx; exact absurd hrx (by decide)
  have hreach_step : ∀ r (x y : Fin n), r.testBit x.1 = true → hasEdge g' x.1 y.1 = true →
      (reachStep n g' r).testBit y.1 = true := by
    intro r x y hrx hxy
    unfold reachStep
    rw [reachStep_go_testBit]
    right
    by_cases hlt : y.1 < x.1
    · exact ⟨x.1, x.2, y.1, hlt, hxy, Or.inl hrx, Or.inr rfl⟩
    · have hne : x.1 ≠ y.1 := fun heq => by rw [heq, hasEdge_irrefl] at hxy; exact absurd hxy (by decide)
      rw [hasEdge_symm] at hxy
      exact ⟨y.1, y.2, x.1, by omega, hxy, Or.inr hrx, Or.inl rfl⟩
  have hreach_mono : ∀ r k, r.testBit k = true → (reachStep n g' r).testBit k = true := by
    intro r k hk; unfold reachStep; rw [reachStep_go_testBit]; exact Or.inl hk
  have hcard_grow : ∀ t r,
      let S := (Finset.univ : Finset (Fin n)).filter (fun x => r.testBit x.1 = true)
      let S' := (Finset.univ : Finset (Fin n)).filter (fun x => (isConnected.iter n g' t r).testBit x.1 = true)
      S.Nonempty → min n (S.card + t) ≤ S'.card := by
    intro t
    induction t with
    | zero => intro r S S' _; simp [S, S', isConnected.iter]; exact Or.inr le_rfl
    | succ s ih =>
      intro r S S' hne
      let r1 := reachStep n g' r
      let S1 := (Finset.univ : Finset (Fin n)).filter (fun x => r1.testBit x.1 = true)
      have hsub : S ⊆ S1 := fun x hx => by
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_univ _, hreach_mono r x.1 hx.2⟩
      have hne1 : S1.Nonempty := hne.mono hsub
      have hih := ih r1 hne1
      change min n (S1.card + s) ≤ S'.card at hih
      by_cases hfull : S = Finset.univ
      · have hS1full : S1 = Finset.univ :=
          Finset.eq_univ_iff_forall.mpr fun x => hsub (hfull ▸ Finset.mem_univ x)
        have hc : S1.card = n := by rw [hS1full, Finset.card_univ, Fintype.card_fin]
        omega
      · let T : Finset (Fin n) := S.image σ.symm
        have hTne : T.Nonempty := hne.image _
        have hTprop : T ≠ Finset.univ := by
          intro hTu
          apply hfull
          ext x
          simp only [Finset.mem_univ, iff_true]
          have hmem : σ.symm x ∈ T := hTu ▸ Finset.mem_univ _
          rcases Finset.mem_image.mp hmem with ⟨y, hyS, hyx⟩
          have : y = x := σ.symm.injective hyx
          rwa [← this]
        obtain ⟨u, huT, v, hvT, huv⟩ := isConnected_has_cut_edge hconn T hTne hTprop
        rcases Finset.mem_image.mp huT with ⟨u', hu'S, hu'eq⟩
        have hu_eq : σ u = u' := by rw [← hu'eq, Equiv.apply_symm_apply]
        have hsuS : σ u ∈ S := hu_eq ▸ hu'S
        have hsvS : σ v ∉ S := fun h => hvT (Finset.mem_image.mpr ⟨σ v, h, Equiv.symm_apply_apply σ v⟩)
        have hadj' : hasEdge g' (σ u).1 (σ v).1 = true := by
          dsimp only [g']; rw [actMask_hasEdge hn6 σ g u v]; exact huv
        have hsvS1 : σ v ∈ S1 := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, hreach_step r (σ u) (σ v) (Finset.mem_filter.mp hsuS).2 hadj'⟩
        have hlt_card : S.card < S1.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun heq => hsvS (heq ▸ hsvS1)⟩)
        omega
  have hS0ne : ((Finset.univ : Finset (Fin n)).filter (fun x => (1 : ℕ).testBit x.1 = true)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show (1 : ℕ).testBit 0 = true from rfl⟩⟩
  have hgrow := hcard_grow n 1 hS0ne
  have hS0card : 1 ≤ ((Finset.univ : Finset (Fin n)).filter (fun x => (1 : ℕ).testBit x.1 = true)).card :=
    Finset.card_pos.mpr hS0ne
  have hSn_card : ((Finset.univ : Finset (Fin n)).filter (fun x => (isConnected.iter n g' n 1).testBit x.1 = true)).card = n := by
    have hle : ((Finset.univ : Finset (Fin n)).filter (fun x => (isConnected.iter n g' n 1).testBit x.1 = true)).card ≤ n := by
      calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
        _ = n := by rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hSn_univ : (Finset.univ : Finset (Fin n)).filter (fun x => (isConnected.iter n g' n 1).testBit x.1 = true) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hSn_card)
  unfold isConnected
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨hn1, ?_⟩
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  by_cases hk : k < n
  · simp only [hk, decide_true]
    have hmem : (⟨k, hk⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)).filter
        (fun x => (isConnected.iter n g' n 1).testBit x.1 = true) := by
      rw [hSn_univ]; exact Finset.mem_univ _
    exact (Finset.mem_filter.mp hmem).2
  · simp only [hk, decide_false]
    exact hiter_lt n k (by omega)

/-- **Master Orbit-Stabilizer Summation Theorem**:
If `keys` is a list of valid colored patterns of order `n ∈ {2..6}` whose `S_n`-orbits partition
`validColoredSet n`, then for any `S_n`-invariant functional `F` (such as `Y G Δ Q n`) and ANY
labeled coefficient function `c`:
`∑ p ∈ validColoredSet n, c p.1 p.2 * F p.1 p.2 = ∑ k ∈ keys, ((∑ σ, c (σ·k.1) (σ·k.2)) / autCount n k.1 k.2) * F k.1 k.2`. -/
theorem sum_colored_eq_sum_keys {n : ℕ} (hn2 : 2 ≤ n) (hn6 : n ≤ 6)
    (keys : List (ℕ × ℕ)) (hnd : keys.Nodup)
    (hpart :
      (∀ k ∈ keys, validColored n k.1 k.2 = true) ∧
      (∀ k1 ∈ keys, ∀ k2 ∈ keys,
        (∃ σ : Equiv.Perm (Fin n), actMask hn6 σ k1.1 = k2.1 ∧ actMask hn6 σ k1.2 = k2.2) → k1 = k2) ∧
      (∀ p ∈ validColoredSet n,
        ∃ k ∈ keys, ∃ σ : Equiv.Perm (Fin n), actMask hn6 σ k.1 = p.1 ∧ actMask hn6 σ k.2 = p.2))
    (F : ℕ → ℕ → ℝ)
    (hFinv : ∀ (σ : Equiv.Perm (Fin n)) (g r : ℕ), F (actMask hn6 σ g) (actMask hn6 σ r) = F g r)
    (c : ℕ → ℕ → ℝ) :
    (∑ p ∈ validColoredSet n, c p.1 p.2 * F p.1 p.2) =
      (keys.map (fun k =>
        ((∑ σ : Equiv.Perm (Fin n), c (actMask hn6 σ k.1) (actMask hn6 σ k.2)) / (autCount n k.1 k.2 : ℝ)) *
          F k.1 k.2)).sum := by
  let orbOf : ℕ × ℕ → Finset (ℕ × ℕ) := fun k =>
    Finset.univ.image (fun σ : Equiv.Perm (Fin n) => (actMask hn6 σ k.1, actMask hn6 σ k.2))
  have hunion : keys.toFinset.biUnion orbOf = validColoredSet n := by
    ext p
    simp only [Finset.mem_biUnion, List.mem_toFinset, orbOf, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, σ, rfl⟩
      have hvk := hpart.1 k hk
      unfold validColored at hvk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hvk
      rcases hvk with ⟨⟨⟨⟨⟨⟨_, _⟩, hg⟩, hr0⟩, hrg⟩, hconn⟩, hlink⟩
      unfold validColoredSet
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      refine ⟨⟨actMask_lt hn6 σ k.1, actMask_lt hn6 σ k.2⟩, ?_⟩
      unfold validColored
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨⟨hn2, hn6⟩, actMask_lt hn6 σ k.1⟩, actMask_preserves_pos hn6 σ (isSubmask_lt hrg hg) hr0⟩,
        actMask_preserves_submask hn6 σ hrg⟩, actMask_preserves_connected (by omega) hn6 σ hconn⟩,
        actMask_preserves_linked hn6 σ hrg hg hlink⟩
    · intro hp
      rcases hpart.2.2 p hp with ⟨k, hk, σ, h1, h2⟩
      exact ⟨k, hk, σ, Prod.ext h1 h2⟩
  rw [← hunion, Finset.sum_biUnion, ← List.sum_toFinset _ hnd]
  · apply Finset.sum_congr rfl
    intro k hk
    have hvk := hpart.1 k (List.mem_toFinset.mp hk)
    unfold validColored at hvk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hvk
    have hg : k.1 < 1 <<< sizeAt n := hvk.1.1.1.1.2
    have hr : k.2 < 1 <<< sizeAt n := isSubmask_lt hvk.1.1.2 hg
    have haut_pos : (0 : ℝ) < (autCount n k.1 k.2 : ℝ) := by
      exact_mod_cast autCount_pos hn2 hn6 hg hr
    have hFconst : ∀ p ∈ orbOf k, c p.1 p.2 * F p.1 p.2 = c p.1 p.2 * F k.1 k.2 := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨σ, _, rfl⟩
      rw [hFinv σ k.1 k.2]
    rw [Finset.sum_congr rfl hFconst, ← Finset.sum_mul]
    have hos := sum_perm_eq_aut_mul_orbit hn2 hn6 hg hr c
    dsimp only at hos
    rw [hos, mul_div_cancel_left₀ _ haut_pos.ne']
  · intro k1 hk1 k2 hk2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨σ1, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨σ2, _, hpeq⟩
    simp only [Prod.mk.injEq] at hpeq
    have hvk1 := hpart.1 k1 (List.mem_toFinset.mp hk1)
    have hvk2 := hpart.1 k2 (List.mem_toFinset.mp hk2)
    unfold validColored at hvk1 hvk2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hvk1 hvk2
    have hg2 : k2.1 < 1 <<< sizeAt n := hvk2.1.1.1.1.2
    have hr2 : k2.2 < 1 <<< sizeAt n := isSubmask_lt hvk2.1.1.2 hg2
    apply hne
    apply hpart.2.1 k1 (List.mem_toFinset.mp hk1) k2 (List.mem_toFinset.mp hk2)
    refine ⟨σ2⁻¹ * σ1, ?_, ?_⟩
    · rw [actMask_mul, ← hpeq.1, ← actMask_mul, inv_mul_cancel, actMask_one hn6 hg2]
    · rw [actMask_mul, ← hpeq.2, ← actMask_mul, inv_mul_cancel, actMask_one hn6 hr2]

end ErdosNesetril

module

public import ErdosNesetril.ExactGeomEngine
public import ErdosNesetril.InducedC5Engine
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

@[expose] public section

/-!
# Layers 3 & 4 Exact `5/4` Certificate Engine (`ExactSectionEngine`)

Purely structural (zero `WellFounded.fix`, zero `native_decide`) kernel verifiers and
mathematical soundness theorems for:
* **Layer 3A (Shared `S`-Block Transpose)**: `checkSBlock`, `bucketSBlocks16`, `groupSKeyShard`,
  `rleCount`, and `sound_s_transpose` — verifies all 7,150 blocks / 152,568 completions ONCE
  across all 5 sections via double-bucketing (`Buckets16` by `keyId / 1500` + 3-pass radix-16
  and run-length encoding per key).
* **Layer 3B (Disjoint Root PSD)**: `RootSpec`, `dotWeighted`, `checkRootPSD`, and
  `sound_root_psd` — column-oriented exact integer SOS verification multiplying 26-bit
  coordinates `a * b` BEFORE 386-bit weights `w`.
* **Layer 4 (Section Key Verifier & Master Soundness)**: `PolyWeights`, `KeyGeom`,
  `checkSectionKey`, `sound_exact_section_H`, and `sound_exact_section_P` — deduces both
  hypotheses (`hFirst` and `hSecond`) of `MomentsDeduction.regular_stability_of_moments`
  directly from kernel-verified integer certificates!
-/

namespace ErdosNesetril

/-! ### Part 3A: Shared `S`-Block Transpose via `Buckets16` + Run-Length Encoding -/

/-- Empty 16-way bucket container. -/
def Buckets16.empty {α : Type} : Buckets16 α := {}

/-- Structural O(1) push into one of the 16 buckets (`idx ≥ 15` goes to `b15`). -/
def Buckets16.push {α : Type} (b : Buckets16 α) (idx : ℕ) (x : α) : Buckets16 α :=
  match idx with
  | 0  => { b with b0  := x :: b.b0  }
  | 1  => { b with b1  := x :: b.b1  }
  | 2  => { b with b2  := x :: b.b2  }
  | 3  => { b with b3  := x :: b.b3  }
  | 4  => { b with b4  := x :: b.b4  }
  | 5  => { b with b5  := x :: b.b5  }
  | 6  => { b with b6  := x :: b.b6  }
  | 7  => { b with b7  := x :: b.b7  }
  | 8  => { b with b8  := x :: b.b8  }
  | 9  => { b with b9  := x :: b.b9  }
  | 10 => { b with b10 := x :: b.b10 }
  | 11 => { b with b11 := x :: b.b11 }
  | 12 => { b with b12 := x :: b.b12 }
  | 13 => { b with b13 := x :: b.b13 }
  | 14 => { b with b14 := x :: b.b14 }
  | _  => { b with b15 := x :: b.b15 }

/-- Fast kernel-reducible `DecidableEq` for `Buckets16`. -/
instance instDecidableEqBuckets16 {α : Type} [DecidableEq α] : DecidableEq (Buckets16 α)
  | ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩,
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ =>
    if h0 : a0 = b0 then if h1 : a1 = b1 then if h2 : a2 = b2 then if h3 : a3 = b3 then
    if h4 : a4 = b4 then if h5 : a5 = b5 then if h6 : a6 = b6 then if h7 : a7 = b7 then
    if h8 : a8 = b8 then if h9 : a9 = b9 then if h10 : a10 = b10 then if h11 : a11 = b11 then
    if h12 : a12 = b12 then if h13 : a13 = b13 then if h14 : a14 = b14 then if h15 : a15 = b15 then
      isTrue (by subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15; rfl)
    else isFalse (by intro h; cases h; exact h15 rfl)
    else isFalse (by intro h; cases h; exact h14 rfl)
    else isFalse (by intro h; cases h; exact h13 rfl)
    else isFalse (by intro h; cases h; exact h12 rfl)
    else isFalse (by intro h; cases h; exact h11 rfl)
    else isFalse (by intro h; cases h; exact h10 rfl)
    else isFalse (by intro h; cases h; exact h9 rfl)
    else isFalse (by intro h; cases h; exact h8 rfl)
    else isFalse (by intro h; cases h; exact h7 rfl)
    else isFalse (by intro h; cases h; exact h6 rfl)
    else isFalse (by intro h; cases h; exact h5 rfl)
    else isFalse (by intro h; cases h; exact h4 rfl)
    else isFalse (by intro h; cases h; exact h3 rfl)
    else isFalse (by intro h; cases h; exact h2 rfl)
    else isFalse (by intro h; cases h; exact h1 rfl)
    else isFalse (by intro h; cases h; exact h0 rfl)

/-- A single `S`-block `(blkId, k, m, g, r)` with completion witnesses `wits` aligned in exact
lockstep with `crossColored k m`. -/
structure SBlock where
  blkId : ℕ
  k : ℕ
  m : ℕ
  g : ℕ
  r : ℕ
  wits : List ℕ
deriving DecidableEq, Repr

/-- Walk `crossColored k m` in lockstep with `wits`, verifying each completion and collecting
valid `(keyId, blkId)` pairs (in exact order). Pure `List.rec`! -/
def checkSBlockWalk (n blkId g r : ℕ) (keyPackTree : Tree16 ℕ) :
    List (ℕ × ℕ) → List ℕ → List (ℕ × ℕ) → Option (List (ℕ × ℕ))
  | [], [], acc => some acc
  | [], _ :: _, _ => none
  | _ :: _, [], _ => none
  | (p1, p2) :: ps, w :: ws, acc =>
    let g' := g ||| p1
    let r' := r ||| p2
    if w == 0 then
      if isLinkedMask g' r' then none
      else checkSBlockWalk n blkId g r keyPackTree ps ws acc
    else
      let packed := w - 1
      let keyId := packed >>> 18
      let perm := packed &&& 262143
      let info := keyPackTree.get4 0 keyId
      let kn := info &&& 7
      let kg := (info >>> 3) &&& 32767
      let kr := (info >>> 18) &&& 32767
      if (kn == n) && isValidPerm n perm && (relabelBothFast n perm g' r' == (kg, kr)) then
        checkSBlockWalk n blkId g r keyPackTree ps ws ((keyId, blkId) :: acc)
      else none

/-- Bucket a list of `(keyId, blkId)` pairs into 16 key-range buckets by `keyId / 1500`
(pure `List.rec`, reusing `Buckets16` from `InducedC5Engine`). -/
def pushPairs16 : List (ℕ × ℕ) → Buckets16 (ℕ × ℕ) → Buckets16 (ℕ × ℕ)
  | [], b => b
  | kb :: rest, b => pushPairs16 rest (b.push (kb.1 / 1500) kb)

/-- Verify a shard of `SBlock`s and bucket all emitted `(keyId, blkId)` pairs into 16 key-range
buckets. Returns `none` on any invalid witness! -/
def bucketSBlocks16 (keyPackTree : Tree16 ℕ) :
    List SBlock → Buckets16 (ℕ × ℕ) → Option (Buckets16 (ℕ × ℕ))
  | [], acc => some acc
  | blk :: rest, acc =>
    let n := blk.k + 2 * blk.m
    if decide (1 ≤ blk.k) && decide (1 ≤ blk.m) && decide (n ≤ 6) &&
       decide (blk.g < 1 <<< sizeAt n) && isSubmask blk.r blk.g then
      match checkSBlockWalk n blk.blkId blk.g blk.r keyPackTree (crossColored blk.k blk.m) blk.wits [] with
      | none => none
      | some pairs => bucketSBlocks16 keyPackTree rest (pushPairs16 pairs acc)
    else none

/-- Purely structural evaluation of a list of `(keyId, blkId)` pairs against block coefficients
`cBlk : ℕ → ℤ` and key functionals `Y_key : ℕ → ℝ`. -/
noncomputable def evalKeyBlkPairs (cBlk : ℕ → ℤ) (Y_key : ℕ → ℝ) (L : List (ℕ × ℕ)) : ℝ :=
  (L.map (fun kb => (cBlk kb.2 : ℝ) * Y_key kb.1)).sum

lemma evalKeyBlkPairs_nil (cBlk : ℕ → ℤ) (Y_key : ℕ → ℝ) :
    evalKeyBlkPairs cBlk Y_key [] = 0 := rfl

lemma evalKeyBlkPairs_cons (cBlk : ℕ → ℤ) (Y_key : ℕ → ℝ) (kb : ℕ × ℕ) (L : List (ℕ × ℕ)) :
    evalKeyBlkPairs cBlk Y_key (kb :: L) = (cBlk kb.2 : ℝ) * Y_key kb.1 + evalKeyBlkPairs cBlk Y_key L := rfl

lemma evalKeyBlkPairs_append (cBlk : ℕ → ℤ) (Y_key : ℕ → ℝ) (L1 L2 : List (ℕ × ℕ)) :
    evalKeyBlkPairs cBlk Y_key (L1 ++ L2) =
      evalKeyBlkPairs cBlk Y_key L1 + evalKeyBlkPairs cBlk Y_key L2 := by
  simp [evalKeyBlkPairs]

noncomputable def evalBuckets16KB (cBlk : ℕ → ℤ) (Y_key : ℕ → ℝ) (b : Buckets16 (ℕ × ℕ)) : ℝ :=
  evalKeyBlkPairs cBlk Y_key b.b0  + evalKeyBlkPairs cBlk Y_key b.b1  +
  evalKeyBlkPairs cBlk Y_key b.b2  + evalKeyBlkPairs cBlk Y_key b.b3  +
  evalKeyBlkPairs cBlk Y_key b.b4  + evalKeyBlkPairs cBlk Y_key b.b5  +
  evalKeyBlkPairs cBlk Y_key b.b6  + evalKeyBlkPairs cBlk Y_key b.b7  +
  evalKeyBlkPairs cBlk Y_key b.b8  + evalKeyBlkPairs cBlk Y_key b.b9  +
  evalKeyBlkPairs cBlk Y_key b.b10 + evalKeyBlkPairs cBlk Y_key b.b11 +
  evalKeyBlkPairs cBlk Y_key b.b12 + evalKeyBlkPairs cBlk Y_key b.b13 +
  evalKeyBlkPairs cBlk Y_key b.b14 + evalKeyBlkPairs cBlk Y_key b.b15

lemma evalBuckets16KB_push (cBlk : ℕ → ℤ) (Y_key : ℕ → ℝ) (b : Buckets16 (ℕ × ℕ))
    (idx : ℕ) (kb : ℕ × ℕ) :
    evalBuckets16KB cBlk Y_key (b.push idx kb) =
      (cBlk kb.2 : ℝ) * Y_key kb.1 + evalBuckets16KB cBlk Y_key b := by
  rcases b with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
  unfold Buckets16.push evalBuckets16KB
  match idx with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | _ + 15 =>
    simp only [evalKeyBlkPairs_cons]; ring

lemma evalBuckets16KB_pushPairs16 (cBlk : ℕ → ℤ) (Y_key : ℕ → ℝ)
    (L : List (ℕ × ℕ)) (b : Buckets16 (ℕ × ℕ)) :
    evalBuckets16KB cBlk Y_key (pushPairs16 L b) =
      evalKeyBlkPairs cBlk Y_key L + evalBuckets16KB cBlk Y_key b := by
  induction L generalizing b with
  | nil => simp [pushPairs16, evalKeyBlkPairs]
  | cons kb rest ih =>
    simp only [pushPairs16, ih, evalBuckets16KB_push, evalKeyBlkPairs_cons]; ring

/-- Soundness of `checkSBlockWalk`: every `(p1, p2) ∈ ps` evaluates to the corresponding canonical
`Y_key` entry (or `0` when unlinked). -/
lemma sound_checkSBlockWalk {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} {Q : Finset (Sym2 V)}
    (hQ : IsStrongClique G Q)
    {n blkId g r : ℕ} (hn2 : 2 ≤ n) (hn6 : n ≤ 6)
    (hg : g < 1 <<< sizeAt n) (hrg : isSubmask r g = true)
    (keyPackTree : Tree16 ℕ)
    (Y_key : ℕ → ℝ)
    (hYkey : ∀ keyId,
      let info := keyPackTree.get4 0 keyId
      (info &&& 7) = n → Y_key keyId = Y G Δ Q n ((info >>> 3) &&& 32767) ((info >>> 18) &&& 32767))
    (cBlk : ℕ → ℤ) :
    ∀ (ps : List (ℕ × ℕ)) (ws : List ℕ) (acc out : List (ℕ × ℕ)),
      (∀ p ∈ ps, p.1 < 1 <<< sizeAt n ∧ isSubmask p.2 p.1 = true) →
      checkSBlockWalk n blkId g r keyPackTree ps ws acc = some out →
      (cBlk blkId : ℝ) * (ps.map (fun p => Y G Δ Q n (g ||| p.1) (r ||| p.2))).sum +
        evalKeyBlkPairs cBlk Y_key acc =
      evalKeyBlkPairs cBlk Y_key out := by
  intro ps
  induction ps with
  | nil =>
    intro ws acc out _ h
    cases ws with
    | nil =>
      simp only [checkSBlockWalk, Option.some.injEq] at h
      subst h; simp
    | cons _ _ => simp [checkSBlockWalk] at h
  | cons p ps ih =>
    intro ws acc out hps h
    cases ws with
    | nil => simp [checkSBlockWalk] at h
    | cons w ws' =>
      rcases p with ⟨p1, p2⟩
      have hp := hps (p1, p2) List.mem_cons_self
      have hps' : ∀ q ∈ ps, q.1 < 1 <<< sizeAt n ∧ isSubmask q.2 q.1 = true :=
        fun q hq => hps q (List.mem_cons_of_mem _ hq)
      have hsub_or : isSubmask (r ||| p2) (g ||| p1) = true := by
        rw [isSubmask_iff_testBit]; intro k hk
        rw [Nat.testBit_or, Bool.or_eq_true] at hk ⊢
        rcases hk with hrk | hp2k
        · exact Or.inl ((isSubmask_iff_testBit r g).mp hrg k hrk)
        · exact Or.inr ((isSubmask_iff_testBit p2 p1).mp hp.2 k hp2k)
      have hg_or_lt : g ||| p1 < 1 <<< sizeAt n := by
        rw [Nat.shiftLeft_eq, one_mul] at hg hp ⊢
        apply Nat.lt_pow_two_of_testBit; intro k hk
        rw [Nat.testBit_or,
          testBit_false_of_lt_pow (lt_of_lt_of_le hg (Nat.pow_le_pow_right (by omega) hk)),
          testBit_false_of_lt_pow (lt_of_lt_of_le hp.1 (Nat.pow_le_pow_right (by omega) hk)),
          Bool.false_or]
      unfold checkSBlockWalk at h
      dsimp only at h
      simp only [List.map_cons, List.sum_cons, mul_add]
      by_cases hw0 : (w == 0) = true
      · simp only [hw0, ↓reduceIte] at h
        by_cases hlink : isLinkedMask (g ||| p1) (r ||| p2) = true
        · simp [hlink] at h
        · have hlf : isLinkedMask (g ||| p1) (r ||| p2) = false := Bool.eq_false_iff.mpr hlink
          simp only [hlf, Bool.false_eq_true, ↓reduceIte] at h
          have hY0 : Y G Δ Q n (g ||| p1) (r ||| p2) = 0 :=
            Y_unlinked hQ hn6 hg_or_lt hsub_or hlf
          rw [hY0, mul_zero, zero_add]
          exact ih ws' acc out hps' h
      · simp only [hw0, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hcond :
            ((keyPackTree.get4 0 ((w - 1) >>> 18) &&& 7) == n) &&
              isValidPerm n ((w - 1) &&& 262143) &&
              (relabelBothFast n ((w - 1) &&& 262143) (g ||| p1) (r ||| p2) ==
                (((keyPackTree.get4 0 ((w - 1) >>> 18) >>> 3) &&& 32767),
                 ((keyPackTree.get4 0 ((w - 1) >>> 18) >>> 18) &&& 32767)))
        · simp only [hcond, ↓reduceIte] at h
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          have hkn : ((keyPackTree.get4 0 ((w - 1) >>> 18)) &&& 7) = n := hcond.1.1
          have hperm_v : isValidPerm n ((w - 1) &&& 262143) = true := hcond.1.2
          have hrel_g : (relabelBothFast n ((w - 1) &&& 262143) (g ||| p1) (r ||| p2)).1 =
              (((keyPackTree.get4 0 ((w - 1) >>> 18)) >>> 3) &&& 32767) := congrArg Prod.fst hcond.2
          have hrel_r : (relabelBothFast n ((w - 1) &&& 262143) (g ||| p1) (r ||| p2)).2 =
              (((keyPackTree.get4 0 ((w - 1) >>> 18)) >>> 18) &&& 32767) := congrArg Prod.snd hcond.2
          have hboth := relabelBothFast_eq hn2 hn6 hperm_v hsub_or
          have hrg_eq : relabelMask n ((w - 1) &&& 262143) (g ||| p1) =
              (((keyPackTree.get4 0 ((w - 1) >>> 18)) >>> 3) &&& 32767) := by
            have := congrArg Prod.fst hboth; dsimp only at this; rw [← this, hrel_g]
          have hrr_eq : relabelMask n ((w - 1) &&& 262143) (r ||| p2) =
              (((keyPackTree.get4 0 ((w - 1) >>> 18)) >>> 18) &&& 32767) := by
            have := congrArg Prod.snd hboth; dsimp only at this; rw [← this, hrel_r]
          have hYeq : Y G Δ Q n (g ||| p1) (r ||| p2) = Y_key ((w - 1) >>> 18) := by
            rw [hYkey ((w - 1) >>> 18) hkn, ← hrg_eq, ← hrr_eq, Y_perm hn6 hperm_v]
          have hrec := ih ws' (((w - 1) >>> 18, blkId) :: acc) out hps' h
          rw [evalKeyBlkPairs_cons] at hrec
          rw [hYeq]; linarith
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
          simp at h

lemma crossColored_props {k m : ℕ} (_hk : 1 ≤ k) (_hm : 1 ≤ m) (_hkm : k + 2 * m ≤ 6) :
    ∀ p ∈ crossColored k m, p.1 < 1 <<< sizeAt (k + 2 * m) ∧ isSubmask p.2 p.1 = true := by
  intro p hp
  have h1 : ∀ b ∈ crossPairs k m, b < sizeAt (k + 2 * m) := by
    intro b hb
    rcases mem_crossPairs_iff.mp hb with ⟨di, hdi, dj, hdj, rfl⟩
    exact pairIdx_lt_sizeAt (by omega) (by omega) (by omega)
  have hsub_gen : ∀ (bs : List ℕ), (∀ b ∈ bs, b < sizeAt (k + 2 * m)) →
      ∀ q ∈ subsetColored bs, q.1 < 1 <<< sizeAt (k + 2 * m) ∧ isSubmask q.2 q.1 = true := by
    intro bs
    induction bs with
    | nil =>
      intro _ q hq
      simp only [subsetColored, List.mem_singleton] at hq
      subst hq
      exact ⟨by rw [Nat.shiftLeft_eq, one_mul]; positivity, by simp [isSubmask]⟩
    | cons b bs ih =>
      intro hbs q hq
      have hb := hbs b List.mem_cons_self
      have hbs' : ∀ x ∈ bs, x < sizeAt (k + 2 * m) := fun x hx => hbs x (List.mem_cons_of_mem _ hx)
      simp only [subsetColored, List.mem_append, List.mem_map] at hq
      have hbit_lt : 1 <<< b < 1 <<< sizeAt (k + 2 * m) := by
        rw [Nat.shiftLeft_eq, one_mul, Nat.shiftLeft_eq, one_mul]
        exact Nat.pow_lt_pow_right (by omega) hb
      have hor_lt : ∀ x < 1 <<< sizeAt (k + 2 * m), x ||| (1 <<< b) < 1 <<< sizeAt (k + 2 * m) := by
        intro x hx
        simp only [Nat.shiftLeft_eq, one_mul] at hx hbit_lt ⊢
        apply Nat.lt_pow_two_of_testBit; intro j hj
        rw [Nat.testBit_or,
          testBit_false_of_lt_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hj)),
          testBit_false_of_lt_pow (lt_of_lt_of_le hbit_lt (Nat.pow_le_pow_right (by omega) hj)),
          Bool.false_or]
      rcases hq with (h0 | ⟨q0, hq0, rfl⟩) | ⟨q0, hq0, rfl⟩
      · exact ih hbs' q h0
      · have hq' := ih hbs' q0 hq0
        refine ⟨hor_lt q0.1 hq'.1, ?_⟩
        rw [isSubmask_iff_testBit]; intro j hj
        rw [Nat.testBit_or, (isSubmask_iff_testBit q0.2 q0.1).mp hq'.2 j hj, Bool.true_or]
      · have hq' := ih hbs' q0 hq0
        refine ⟨hor_lt q0.1 hq'.1, ?_⟩
        rw [isSubmask_iff_testBit]; intro j hj
        rw [Nat.testBit_or, Bool.or_eq_true] at hj ⊢
        rcases hj with hq2 | hbb
        · exact Or.inl ((isSubmask_iff_testBit q0.2 q0.1).mp hq'.2 j hq2)
        · exact Or.inr hbb
  exact hsub_gen (crossPairs k m) h1 p hp

/-- Soundness of `bucketSBlocks16`: a verified shard of `SBlock`s equals the sum of its 16
output key-range buckets for ANY block weight function `cBlk : ℕ → ℤ`! -/
theorem sound_bucketSBlocks16 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} {Q : Finset (Sym2 V)}
    (hQ : IsStrongClique G Q)
    (keyPackTree : Tree16 ℕ) (Y_key : ℕ → ℝ)
    (hYkey : ∀ n, 2 ≤ n → n ≤ 6 → ∀ keyId,
      let info := keyPackTree.get4 0 keyId
      (info &&& 7) = n → Y_key keyId = Y G Δ Q n ((info >>> 3) &&& 32767) ((info >>> 18) &&& 32767))
    (cBlk : ℕ → ℤ) :
    ∀ (blks : List SBlock) (acc out : Buckets16 (ℕ × ℕ)),
      bucketSBlocks16 keyPackTree blks acc = some out →
      (blks.map (fun blk =>
        (cBlk blk.blkId : ℝ) *
          ((crossColored blk.k blk.m).map (fun p =>
            Y G Δ Q (blk.k + 2 * blk.m) (blk.g ||| p.1) (blk.r ||| p.2))).sum)).sum +
        evalBuckets16KB cBlk Y_key acc =
      evalBuckets16KB cBlk Y_key out := by
  intro blks
  induction blks with
  | nil =>
    intro acc out h
    simp only [bucketSBlocks16, Option.some.injEq] at h
    subst h; simp
  | cons blk rest ih =>
    intro acc out h
    unfold bucketSBlocks16 at h
    dsimp only at h
    by_cases hok :
        (decide (1 ≤ blk.k) && decide (1 ≤ blk.m) && decide (blk.k + 2 * blk.m ≤ 6) &&
          decide (blk.g < 1 <<< sizeAt (blk.k + 2 * blk.m)) && isSubmask blk.r blk.g) = true
    · simp only [hok, ↓reduceIte] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases hok with ⟨⟨⟨⟨hk, hm⟩, hkm⟩, hg⟩, hrg⟩
      cases hwalk : checkSBlockWalk (blk.k + 2 * blk.m) blk.blkId blk.g blk.r keyPackTree (crossColored blk.k blk.m) blk.wits [] with
      | none => simp [hwalk] at h
      | some pairs =>
        simp only [hwalk] at h
        have hstep := sound_checkSBlockWalk hQ (by omega : 2 ≤ blk.k + 2 * blk.m) hkm hg hrg
          keyPackTree Y_key (hYkey _ (by omega) hkm) cBlk (crossColored blk.k blk.m) blk.wits [] pairs
          (crossColored_props hk hm hkm) hwalk
        rw [evalKeyBlkPairs_nil, add_zero] at hstep
        have hrec := ih (pushPairs16 pairs acc) out h
        rw [evalBuckets16KB_pushPairs16] at hrec
        simp only [List.map_cons, List.sum_cons]
        linarith
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at h
      simp at h

/-! ### Per-Key-Range Radix Grouping + Run-Length Encoding (`groupSKeyShard`) -/

/-- Run-length encode consecutive equal block IDs into `(blkId, mult)` pairs. Pure `List.rec`! -/
def rleAdd (b : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(b, 1)]
  | (b0, m0) :: rest => if b == b0 then (b0, m0 + 1) :: rest else (b, 1) :: (b0, m0) :: rest

def rleBlocks : List ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], acc => acc
  | b :: bs, acc => rleBlocks bs (rleAdd b acc)

/-- Evaluate `∑ (b, m) ∈ inc, cBlk b * m` in exact integers (pure `List.rec`). -/
def evalSInc (cBlk : Tree16 ℤ) : List (ℕ × ℕ) → ℤ
  | [] => 0
  | (b, m) :: rest => cBlk.get4 0 b * (m : ℤ) + evalSInc cBlk rest

private lemma evalSInc_rleAdd (cBlk : Tree16 ℤ) (b : ℕ) (acc : List (ℕ × ℕ)) :
    evalSInc cBlk (rleAdd b acc) = cBlk.get4 0 b + evalSInc cBlk acc := by
  cases acc with
  | nil => simp [rleAdd, evalSInc]
  | cons hd rest =>
    rcases hd with ⟨b0, m0⟩
    unfold rleAdd
    by_cases h : b = b0
    · subst h; simp only [beq_self_eq_true, ↓reduceIte, evalSInc]; push_cast; ring
    · have hf : (b == b0) = false := beq_false_of_ne h
      simp only [hf, Bool.false_eq_true, ↓reduceIte, evalSInc]; ring

lemma evalSInc_rleBlocks (cBlk : Tree16 ℤ) (bs : List ℕ) (acc : List (ℕ × ℕ)) :
    evalSInc cBlk (rleBlocks bs acc) = (bs.map (fun b => cBlk.get4 0 b)).sum + evalSInc cBlk acc := by
  induction bs generalizing acc with
  | nil => simp [rleBlocks]
  | cons b rest ih =>
    simp only [rleBlocks, ih, evalSInc_rleAdd, List.map_cons, List.sum_cons]; ring

/-- Split `(keyId, blkId)` pairs by `(keyId - lo) / div % 16` into 16 buckets (pure `List.rec`). -/
def splitByKeyNibble (lo shift : ℕ) : List (ℕ × ℕ) → Buckets16 (ℕ × ℕ) → Buckets16 (ℕ × ℕ)
  | [], b => b
  | kb :: rest, b => splitByKeyNibble lo shift rest (b.push (((kb.1 - lo) >>> shift) &&& 15) kb)

lemma evalBuckets16KB_splitByKeyNibble (cBlk : ℕ → ℤ) (Y_key : ℕ → ℝ) (lo shift : ℕ)
    (L : List (ℕ × ℕ)) (b : Buckets16 (ℕ × ℕ)) :
    evalBuckets16KB cBlk Y_key (splitByKeyNibble lo shift L b) =
      evalKeyBlkPairs cBlk Y_key L + evalBuckets16KB cBlk Y_key b := by
  induction L generalizing b with
  | nil => simp [splitByKeyNibble, evalKeyBlkPairs]
  | cons kb rest ih =>
    simp only [splitByKeyNibble, ih, evalBuckets16KB_push, evalKeyBlkPairs_cons]; ring

/-- Extract all block IDs for key `k` from a bucket `L` (checking EVERY pair in `L` has `kb.1 == k`),
returning `some (rleBlocks blks [])` or `none` if any key mismatches! -/
def extractSingleKey (k : ℕ) : List (ℕ × ℕ) → List ℕ → Option (List (ℕ × ℕ))
  | [], blks => some (rleBlocks blks [])
  | (k', b) :: rest, blks =>
    if k' == k then extractSingleKey k rest (b :: blks)
    else none

lemma sound_extractSingleKey (cBlkTree : Tree16 ℤ) (Y_key : ℕ → ℝ) (k : ℕ) :
    ∀ (L : List (ℕ × ℕ)) (blks : List ℕ) (out : List (ℕ × ℕ)),
      extractSingleKey k L blks = some out →
      evalKeyBlkPairs (fun b => cBlkTree.get4 0 b) Y_key L +
        ((blks.map (fun b => cBlkTree.get4 0 b)).sum : ℝ) * Y_key k =
      (evalSInc cBlkTree out : ℝ) * Y_key k := by
  intro L
  induction L with
  | nil =>
    intro blks out h
    simp only [extractSingleKey, Option.some.injEq] at h
    subst h
    rw [evalKeyBlkPairs_nil, zero_add, evalSInc_rleBlocks]
    simp [evalSInc]
  | cons kb rest ih =>
    intro blks out h
    rcases kb with ⟨k', b⟩
    unfold extractSingleKey at h
    by_cases hk : k' = k
    · subst hk
      simp only [beq_self_eq_true, ↓reduceIte] at h
      have hrec := ih (b :: blks) out h
      rw [evalKeyBlkPairs_cons]
      simp only [List.map_cons, List.sum_cons, Int.cast_add] at hrec
      linarith
    · have hf : (k' == k) = false := beq_false_of_ne hk
      simp [hf] at h

/-- 3-level radix-16 check of a 1,500-key shard `[lo, lo + count)` (`count ≤ 4096`):
splits `raw` by nibbles `(k - lo) >>> 8`, `(k - lo) >>> 4`, `(k - lo) &&& 15`,
checks every leaf `k` matches `sIncTree.get4 [] k` via `extractSingleKey`! -/
def checkSKeyLeaf (base : ℕ) (sIncTree : Tree16 (List (ℕ × ℕ))) (b : Buckets16 (ℕ × ℕ)) : Bool :=
  let chk (d : ℕ) (xs : List (ℕ × ℕ)) : Bool :=
    match extractSingleKey (base + d) xs [] with
    | some out => out == sIncTree.get4 [] (base + d)
    | none => false
  chk 0 b.b0 && chk 1 b.b1 && chk 2 b.b2 && chk 3 b.b3 &&
  chk 4 b.b4 && chk 5 b.b5 && chk 6 b.b6 && chk 7 b.b7 &&
  chk 8 b.b8 && chk 9 b.b9 && chk 10 b.b10 && chk 11 b.b11 &&
  chk 12 b.b12 && chk 13 b.b13 && chk 14 b.b14 && chk 15 b.b15

def checkSKeyMid (lo base : ℕ) (sIncTree : Tree16 (List (ℕ × ℕ))) (b : Buckets16 (ℕ × ℕ)) : Bool :=
  let chk (d : ℕ) (xs : List (ℕ × ℕ)) : Bool :=
    checkSKeyLeaf (base + d * 16) sIncTree (splitByKeyNibble lo 0 xs Buckets16.empty)
  chk 0 b.b0 && chk 1 b.b1 && chk 2 b.b2 && chk 3 b.b3 &&
  chk 4 b.b4 && chk 5 b.b5 && chk 6 b.b6 && chk 7 b.b7 &&
  chk 8 b.b8 && chk 9 b.b9 && chk 10 b.b10 && chk 11 b.b11 &&
  chk 12 b.b12 && chk 13 b.b13 && chk 14 b.b14 && chk 15 b.b15

/-- Verify all `(keyId, blkId)` pairs in a 1,500-key shard `[lo, lo + 1500)` match `sIncTree`
at every key `k ∈ [lo, lo + 1536)` (using 6 outer 256-key blocks covering `0..1535`)! -/
def checkSKeyShard1500 (lo : ℕ) (sIncTree : Tree16 (List (ℕ × ℕ))) (raw : List (ℕ × ℕ)) : Bool :=
  let top := splitByKeyNibble lo 8 raw Buckets16.empty
  let chk (d : ℕ) (xs : List (ℕ × ℕ)) : Bool :=
    checkSKeyMid lo (lo + d * 256) sIncTree (splitByKeyNibble lo 4 xs Buckets16.empty)
  chk 0 top.b0 && chk 1 top.b1 && chk 2 top.b2 &&
  chk 3 top.b3 && chk 4 top.b4 && chk 5 top.b5 &&
  top.b6.isEmpty && top.b7.isEmpty && top.b8.isEmpty && top.b9.isEmpty &&
  top.b10.isEmpty && top.b11.isEmpty && top.b12.isEmpty && top.b13.isEmpty &&
  top.b14.isEmpty && top.b15.isEmpty

private lemma sound_checkSKeyLeaf (base : ℕ) (sIncTree : Tree16 (List (ℕ × ℕ)))
    (cBlkTree : Tree16 ℤ) (Y_key : ℕ → ℝ) (b : Buckets16 (ℕ × ℕ))
    (h : checkSKeyLeaf base sIncTree b = true) :
    evalBuckets16KB (fun i => cBlkTree.get4 0 i) Y_key b =
      ∑ d ∈ Finset.range 16, (evalSInc cBlkTree (sIncTree.get4 [] (base + d)) : ℝ) * Y_key (base + d) := by
  have h1 : ∀ (d : ℕ) (xs : List (ℕ × ℕ)),
      (match extractSingleKey (base + d) xs [] with
       | some out => out == sIncTree.get4 [] (base + d)
       | none => false) = true →
      evalKeyBlkPairs (fun i => cBlkTree.get4 0 i) Y_key xs =
        (evalSInc cBlkTree (sIncTree.get4 [] (base + d)) : ℝ) * Y_key (base + d) := by
    intro d xs hchk
    cases he : extractSingleKey (base + d) xs [] with
    | none => simp [he] at hchk
    | some out =>
      simp only [he, beq_iff_eq] at hchk
      have hs := sound_extractSingleKey cBlkTree Y_key (base + d) xs [] out he
      simp only [List.map_nil, List.sum_nil, Int.cast_zero, zero_mul, add_zero] at hs
      rw [hs, hchk]
  unfold checkSKeyLeaf at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1'⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
  unfold evalBuckets16KB
  rw [h1 0 _ h0, h1 1 _ h1', h1 2 _ h2, h1 3 _ h3,
      h1 4 _ h4, h1 5 _ h5, h1 6 _ h6, h1 7 _ h7,
      h1 8 _ h8, h1 9 _ h9, h1 10 _ h10, h1 11 _ h11,
      h1 12 _ h12, h1 13 _ h13, h1 14 _ h14, h1 15 _ h15]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

private lemma sound_checkSKeyMid (lo base : ℕ) (sIncTree : Tree16 (List (ℕ × ℕ)))
    (cBlkTree : Tree16 ℤ) (Y_key : ℕ → ℝ) (b : Buckets16 (ℕ × ℕ))
    (h : checkSKeyMid lo base sIncTree b = true) :
    evalBuckets16KB (fun i => cBlkTree.get4 0 i) Y_key b =
      ∑ d ∈ Finset.range 256, (evalSInc cBlkTree (sIncTree.get4 [] (base + d)) : ℝ) * Y_key (base + d) := by
  have h1 : ∀ (d : ℕ) (xs : List (ℕ × ℕ)),
      checkSKeyLeaf (base + d * 16) sIncTree (splitByKeyNibble lo 0 xs Buckets16.empty) = true →
      evalKeyBlkPairs (fun i => cBlkTree.get4 0 i) Y_key xs =
        ∑ j ∈ Finset.range 16,
          (evalSInc cBlkTree (sIncTree.get4 [] (base + d * 16 + j)) : ℝ) * Y_key (base + d * 16 + j) := by
    intro d xs hchk
    have hs := sound_checkSKeyLeaf (base + d * 16) sIncTree cBlkTree Y_key _ hchk
    rw [evalBuckets16KB_splitByKeyNibble] at hs
    have hempty : evalBuckets16KB (fun i => cBlkTree.get4 0 i) Y_key Buckets16.empty = 0 := by
      simp [Buckets16.empty, evalBuckets16KB, evalKeyBlkPairs]
    rw [hempty, add_zero] at hs
    exact hs
  unfold checkSKeyMid at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1'⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
  unfold evalBuckets16KB
  rw [h1 0 _ h0, h1 1 _ h1', h1 2 _ h2, h1 3 _ h3,
      h1 4 _ h4, h1 5 _ h5, h1 6 _ h6, h1 7 _ h7,
      h1 8 _ h8, h1 9 _ h9, h1 10 _ h10, h1 11 _ h11,
      h1 12 _ h12, h1 13 _ h13, h1 14 _ h14, h1 15 _ h15]
  -- Split `∑ d ∈ range 256` into 16 blocks of 16 via `Finset.sum_range_add`
  have hsplit : ∀ (f : ℕ → ℝ) (m : ℕ),
      ∑ d ∈ Finset.range ((m + 1) * 16), f d =
        (∑ d ∈ Finset.range (m * 16), f d) + ∑ j ∈ Finset.range 16, f (m * 16 + j) := by
    intro f m; rw [Nat.succ_mul, Finset.sum_range_add]
  have h256 : (256 : ℕ) = 16 * 16 := rfl
  simp only [Nat.add_assoc]
  rw [h256]
  iterate 16 rw [hsplit (fun d => (evalSInc cBlkTree (sIncTree.get4 [] (base + d)) : ℝ) * Y_key (base + d))]
  simp only [Nat.zero_mul, Finset.sum_range_zero, zero_add]

/-- Soundness of `checkSKeyShard1500`: the raw `(keyId, blkId)` pairs in a key-range shard
equal `∑ k ∈ [lo, lo + 1500), evalSInc cBlkTree (sIncTree.get4 [] k) * Y_key k` (assuming
`sIncTree` is empty on padding indices `[lo + 1500, lo + 1536)`). -/
theorem sound_checkSKeyShard1500 (lo : ℕ) (sIncTree : Tree16 (List (ℕ × ℕ)))
    (cBlkTree : Tree16 ℤ) (Y_key : ℕ → ℝ) (raw : List (ℕ × ℕ))
    (h : checkSKeyShard1500 lo sIncTree raw = true)
    (hpad : ∀ d, 1500 ≤ d → d < 1536 → sIncTree.get4 [] (lo + d) = []) :
    evalKeyBlkPairs (fun i => cBlkTree.get4 0 i) Y_key raw =
      ∑ d ∈ Finset.range 1500, (evalSInc cBlkTree (sIncTree.get4 [] (lo + d)) : ℝ) * Y_key (lo + d) := by
  have h1 : ∀ (d : ℕ) (xs : List (ℕ × ℕ)),
      checkSKeyMid lo (lo + d * 256) sIncTree (splitByKeyNibble lo 4 xs Buckets16.empty) = true →
      evalKeyBlkPairs (fun i => cBlkTree.get4 0 i) Y_key xs =
        ∑ j ∈ Finset.range 256,
          (evalSInc cBlkTree (sIncTree.get4 [] (lo + d * 256 + j)) : ℝ) * Y_key (lo + d * 256 + j) := by
    intro d xs hchk
    have hs := sound_checkSKeyMid lo (lo + d * 256) sIncTree cBlkTree Y_key _ hchk
    rw [evalBuckets16KB_splitByKeyNibble] at hs
    have hempty : evalBuckets16KB (fun i => cBlkTree.get4 0 i) Y_key Buckets16.empty = 0 := by
      simp [Buckets16.empty, evalBuckets16KB, evalKeyBlkPairs]
    rw [hempty, add_zero] at hs
    exact hs
  unfold checkSKeyShard1500 at h
  dsimp only at h
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1'⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
  have htop := evalBuckets16KB_splitByKeyNibble (fun i => cBlkTree.get4 0 i) Y_key lo 8 raw Buckets16.empty
  have hempty : evalBuckets16KB (fun i => cBlkTree.get4 0 i) Y_key Buckets16.empty = 0 := by
    simp [Buckets16.empty, evalBuckets16KB, evalKeyBlkPairs]
  rw [hempty, add_zero] at htop
  rw [← htop]
  unfold evalBuckets16KB
  rw [h1 0 _ h0, h1 1 _ h1', h1 2 _ h2, h1 3 _ h3, h1 4 _ h4, h1 5 _ h5,
      h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
  simp only [evalKeyBlkPairs_nil, add_zero]
  have hsplit : ∀ (f : ℕ → ℝ) (m : ℕ),
      ∑ d ∈ Finset.range ((m + 1) * 256), f d =
        (∑ d ∈ Finset.range (m * 256), f d) + ∑ j ∈ Finset.range 256, f (m * 256 + j) := by
    intro f m; rw [Nat.succ_mul, Finset.sum_range_add]
  have h1536 : ∑ d ∈ Finset.range 1536,
      (evalSInc cBlkTree (sIncTree.get4 [] (lo + d)) : ℝ) * Y_key (lo + d) =
      ∑ d ∈ Finset.range 1500,
        (evalSInc cBlkTree (sIncTree.get4 [] (lo + d)) : ℝ) * Y_key (lo + d) := by
    rw [show (1536 : ℕ) = 1500 + 36 by rfl, Finset.sum_range_add]
    have hz : ∑ d ∈ Finset.range 36,
        (evalSInc cBlkTree (sIncTree.get4 [] (lo + (1500 + d))) : ℝ) * Y_key (lo + (1500 + d)) = 0 := by
      apply Finset.sum_eq_zero; intro d hd
      rw [Finset.mem_range] at hd
      rw [hpad (1500 + d) (by omega) (by omega)]
      simp [evalSInc]
    rw [hz, add_zero]
  rw [← h1536]
  have h6x : (1536 : ℕ) = 6 * 256 := rfl
  rw [h6x]
  simp only [Nat.add_assoc]
  iterate 6 rw [hsplit (fun d => (evalSInc cBlkTree (sIncTree.get4 [] (lo + d)) : ℝ) * Y_key (lo + d))]
  simp only [Nat.zero_mul, Finset.sum_range_zero, zero_add]

/-! ### Part 3B: Disjoint Root Column-Oriented PSD Verifier (`checkRootPSD`) -/

/-- Specification of one of the 42 disjoint `S`-roots: shared root `(k, m, rootG, rootR)` and
ordered flag basis `flags : List (ℕ × ℕ)` of order `k + m`. -/
structure RootSpec where
  k : ℕ
  m : ℕ
  rootG : ℕ
  rootR : ℕ
  flags : List (ℕ × ℕ)
deriving DecidableEq, Repr

/-- Weighted inner product `∑_r w_r * (a_r * b_r)` multiplying the two small 26-bit coordinates
`a_r * b_r` FIRST before multiplying by the large weight `w_r`! Pure `List.rec`! -/
def dotWeighted : List ℤ → List ℤ → List ℤ → ℤ
  | w :: ws, a :: as, b :: bs => w * (a * b) + dotWeighted ws as bs
  | _, _, _ => 0

/-- Check upper-triangular block IDs & PSD coefficients for one root against `cBlkTree`
(walking `(i, j)` with `0 ≤ i ≤ j < d` and matching `blkIds` in lockstep). Pure `List.rec`! -/
def checkRootRow (ws : List ℤ) (ci : List ℤ) (cBlkTree : Tree16 ℤ) :
    Bool → List (List ℤ) → List ℕ → Bool
  | _, [], [] => true
  | isDiag, cj :: cjs, bid :: bids =>
    let coeff := if isDiag then dotWeighted ws ci cj else 2 * dotWeighted ws ci cj
    (cBlkTree.get4 0 bid == coeff) && checkRootRow ws ci cBlkTree false cjs bids
  | _, _, _ => false

def checkRootMatrix (ws : List ℤ) (cBlkTree : Tree16 ℤ) :
    List (List ℤ) → List (List ℕ) → Bool
  | [], [] => true
  | ci :: cis, rowBids :: restBids =>
    checkRootRow ws ci cBlkTree true (ci :: cis) rowBids &&
    checkRootMatrix ws cBlkTree cis restBids
  | _, _ => false

/-- Verify a root's PSD factorization (`ws ≥ 0`, column lengths match `ws.length`, and every
`(i ≤ j)` entry matches `cBlkTree.get4 0 bid`). -/
def checkRootPSD (ws : List ℤ) (cols : List (List ℤ)) (bidMat : List (List ℕ))
    (cBlkTree : Tree16 ℤ) : Bool :=
  ws.all (fun w => decide (0 ≤ w)) &&
  cols.all (fun c => c.length == ws.length) &&
  checkRootMatrix ws cBlkTree cols bidMat

/-- Verify that a root's flag basis `rt.flags` matches its `(k, m, rootG, rootR)` and its
upper-triangular glued blocks `(g_i ||| liftMask k m g_j, r_i ||| liftMask k m r_j)` match
the `SBlock` records stored in `blkInfoTree` at `bidMat`! -/
def checkRootFlags (rt : RootSpec) : Bool :=
  let km := rt.k + rt.m
  let rmask := (1 <<< sizeAt rt.k) - 1
  decide (1 ≤ rt.k) && decide (1 ≤ rt.m) && decide (rt.k + 2 * rt.m ≤ 6) &&
  rt.flags.all fun fg =>
    decide (fg.1 < 1 <<< sizeAt km) && isSubmask fg.2 fg.1 &&
    ((fg.1 &&& rmask) == rt.rootG) && ((fg.2 &&& rmask) == rt.rootR)

/-- Evaluation of one root's upper-triangular glued blocks against `cBlkTree` and `Y`. -/
noncomputable def evalRootRowY {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (Q : Finset (Sym2 V))
    (k m : ℕ) (fg_i : ℕ × ℕ) (cBlkTree : Tree16 ℤ) :
    List (ℕ × ℕ) → List ℕ → ℝ
  | [], _ => 0
  | _, [] => 0
  | fg_j :: restF, bid :: restB =>
    ((cBlkTree.get4 (0 : ℤ) bid : ℤ) : ℝ) *
      ((crossColored k m).map (fun p =>
        Y G Δ Q (k + 2 * m) (fg_i.1 ||| liftMask k m fg_j.1 ||| p.1)
          (fg_i.2 ||| liftMask k m fg_j.2 ||| p.2))).sum +
    evalRootRowY G Δ Q k m fg_i cBlkTree restF restB

noncomputable def evalRootMatY {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (Q : Finset (Sym2 V))
    (k m : ℕ) (cBlkTree : Tree16 ℤ) :
    List (ℕ × ℕ) → List (List ℕ) → ℝ
  | [], _ => 0
  | _, [] => 0
  | fg_i :: restF, rowBids :: restB =>
    evalRootRowY G Δ Q k m fg_i cBlkTree (fg_i :: restF) rowBids +
    evalRootMatY G Δ Q k m cBlkTree restF restB

/-- **Soundness of Column-Oriented Disjoint Root PSD (`sound_root_psd`)**:
If `checkRootFlags rt = true` and `checkRootPSD ws cols bidMat cBlkTree = true` (with
`cols.length = rt.flags.length`), then `evalRootMatY G Δ Q rt.k rt.m cBlkTree rt.flags bidMat ≥ 0`! -/
theorem sound_root_psd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    {Q : Finset (Sym2 V)} (hQ : Q ⊆ G.edgeFinset) (hpos : 0 < Q.card)
    (rt : RootSpec) (hfl : checkRootFlags rt = true)
    (ws : List ℤ) (cols : List (List ℤ)) (bidMat : List (List ℕ)) (cBlkTree : Tree16 ℤ)
    (hlen : cols.length = rt.flags.length)
    (hpsd : checkRootPSD ws cols bidMat cBlkTree = true) :
    0 ≤ evalRootMatY G Δ Q rt.k rt.m cBlkTree rt.flags bidMat := by
  -- Extract root flag bounds
  unfold checkRootFlags at hfl
  dsimp only at hfl
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hfl
  rcases hfl with ⟨⟨⟨hk, hm⟩, hkm⟩, hflags⟩
  unfold checkRootPSD at hpsd
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hpsd
  rcases hpsd with ⟨⟨hws, hclens⟩, hmat⟩
  -- Define flag count functional `C_flag fg u = ∑ a : Fin m → V, if IsColoredMap ... then 1 else 0`
  let C_flag : (ℕ × ℕ) → (Fin rt.k → V) → ℝ := fun fg u =>
    ∑ a : Fin rt.m → V, if IsColoredMap G Q (rt.k + rt.m) fg.1 fg.2 (extendRoot u a) then (1 : ℝ) else 0
  let denom : ℝ := 2 * (Q.card : ℝ) * (Δ : ℝ) ^ (rt.k + 2 * rt.m - 2)
  have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
  -- Glue identity for any two flags in `rt.flags`:
  have hglue : ∀ fg1 ∈ rt.flags, ∀ fg2 ∈ rt.flags,
      ((crossColored rt.k rt.m).map (fun p =>
        Y G Δ Q (rt.k + 2 * rt.m) (fg1.1 ||| liftMask rt.k rt.m fg2.1 ||| p.1)
          (fg1.2 ||| liftMask rt.k rt.m fg2.2 ||| p.2))).sum =
      (∑ u : Fin rt.k → V, C_flag fg1 u * C_flag fg2 u) / denom := by
    intro fg1 h1 fg2 h2
    have hf1 := hflags fg1 h1
    have hf2 := hflags fg2 h2
    have hlist_div : ∀ (L : List (ℕ × ℕ)) (f : ℕ × ℕ → ℝ),
        (L.map (fun p => f p / denom)).sum = (L.map f).sum / denom := by
      intro L f
      induction L with
      | nil => simp
      | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    have hsum_y : ((crossColored rt.k rt.m).map (fun p =>
        Y G Δ Q (rt.k + 2 * rt.m) (fg1.1 ||| liftMask rt.k rt.m fg2.1 ||| p.1)
          (fg1.2 ||| liftMask rt.k rt.m fg2.2 ||| p.2))).sum =
        ((crossColored rt.k rt.m).map (fun p =>
          Ysum G Q (rt.k + 2 * rt.m) (fg1.1 ||| liftMask rt.k rt.m fg2.1 ||| p.1)
            (fg1.2 ||| liftMask rt.k rt.m fg2.2 ||| p.2))).sum / denom := by
      exact hlist_div (crossColored rt.k rt.m) (fun p =>
        Ysum G Q (rt.k + 2 * rt.m) (fg1.1 ||| liftMask rt.k rt.m fg2.1 ||| p.1)
          (fg1.2 ||| liftMask rt.k rt.m fg2.2 ||| p.2))
    rw [hsum_y]
    congr 1
    exact Ysum_glue_eq_dot Q hQ hk hkm hf1.1.1.1 hf1.1.1.2 hf2.1.1.1 hf2.1.1.2
      (hf1.1.2.trans hf2.1.2.symm) (hf1.2.trans hf2.2.symm)
  -- Express `dotWeighted ws ci cj` via `getD` (clean, no dependent indices)
  have hdot : ∀ (ci cj : List ℤ), ci.length = ws.length → cj.length = ws.length →
      (dotWeighted ws ci cj : ℝ) =
        ∑ r : Fin ws.length, (ws.get r : ℝ) * (ci.getD r.1 0 : ℝ) * (cj.getD r.1 0 : ℝ) := by
    intro ci cj hci hcj
    clear hmat hlen hws hclens
    induction ws generalizing ci cj with
    | nil => cases ci <;> cases cj <;> simp [dotWeighted]
    | cons w ws' ih =>
      cases ci with
      | nil => simp at hci
      | cons a as' =>
        cases cj with
        | nil => simp at hcj
        | cons b bs' =>
          simp only [List.length_cons] at hci hcj
          simp only [dotWeighted, Int.cast_add, Int.cast_mul]
          rw [ih as' bs' (by omega) (by omega)]
          show (w : ℝ) * ((a : ℝ) * (b : ℝ)) + _ =
            ∑ r : Fin (ws'.length + 1), ((w :: ws').get r : ℝ) * ((a :: as').getD r.1 0 : ℝ) * ((b :: bs').getD r.1 0 : ℝ)
          rw [Fin.sum_univ_succ]
          simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ,
            Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ]
          ring
  -- Helper: off-diagonal row expansion (`isDiag = false`)
  have hrow_off : ∀ (fg_i : ℕ × ℕ) (ci : List ℤ) (F : List (ℕ × ℕ)) (C : List (List ℤ)) (bids : List ℕ),
      fg_i ∈ rt.flags → ci.length = ws.length →
      (∀ fg ∈ F, fg ∈ rt.flags) → C.length = F.length → (∀ c ∈ C, c.length = ws.length) →
      checkRootRow ws ci cBlkTree false C bids = true →
      evalRootRowY G Δ Q rt.k rt.m fg_i cBlkTree F bids =
        (∑ r : Fin ws.length, (ws.get r : ℝ) *
          ∑ u : Fin rt.k → V,
            2 * ((ci.getD r.1 0 : ℝ) * C_flag fg_i u) *
              (∑ j : Fin F.length, (((C.getD j.1 []).getD r.1 0 : ℝ) * C_flag (F.get j) u))) / denom := by
    intro fg_i ci F
    induction F with
    | nil =>
      intro C bids _ _ _ hCL _ hchk
      cases C with
      | nil =>
        cases bids with
        | nil => simp [evalRootRowY]
        | cons _ _ => simp [checkRootRow] at hchk
      | cons _ _ => simp at hCL
    | cons fg_j restF ih =>
      intro C bids hfgi hci hF hCL hClen hchk
      cases C with
      | nil => simp at hCL
      | cons cj restC =>
        cases bids with
        | nil => simp [checkRootRow] at hchk
        | cons bid restB =>
          simp only [List.length_cons] at hCL
          unfold checkRootRow at hchk
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hchk
          have hfgj : fg_j ∈ rt.flags := hF fg_j List.mem_cons_self
          have hcj : cj.length = ws.length := hClen cj List.mem_cons_self
          have hrec := ih restC restB hfgi hci
            (fun x hx => hF x (List.mem_cons_of_mem _ hx)) (by omega)
            (fun x hx => hClen x (List.mem_cons_of_mem _ hx)) hchk.2
          unfold evalRootRowY
          rw [hchk.1, hglue fg_i hfgi fg_j hfgj, hrec, Int.cast_mul, Int.cast_ofNat, hdot ci cj hci hcj]
          rw [← mul_div_assoc, ← add_div]
          congr 1
          rw [Finset.mul_sum (a := (2 : ℝ)), Finset.sum_mul, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro r _
          rw [show 2 * ((ws.get r : ℝ) * (ci.getD r.1 0 : ℝ) * (cj.getD r.1 0 : ℝ)) *
                (∑ u : Fin rt.k → V, C_flag fg_i u * C_flag fg_j u) =
              (ws.get r : ℝ) * (2 * (ci.getD r.1 0 : ℝ) * (cj.getD r.1 0 : ℝ) *
                (∑ u : Fin rt.k → V, C_flag fg_i u * C_flag fg_j u)) by ring]
          rw [← mul_add]
          congr 1
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro u _
          show _ = 2 * ((ci.getD r.1 0 : ℝ) * C_flag fg_i u) *
            ∑ j : Fin (restF.length + 1), (((cj :: restC).getD j.1 []).getD r.1 0 : ℝ) * C_flag ((fg_j :: restF).get j) u
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ,
            List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ]
          ring
  -- Full quadratic-form expansion by induction on `(F, C, B)`!
  have hexpand : ∀ (F : List (ℕ × ℕ)) (C : List (List ℤ)) (B : List (List ℕ)),
      (∀ fg ∈ F, fg ∈ rt.flags) → C.length = F.length → (∀ c ∈ C, c.length = ws.length) →
      checkRootMatrix ws cBlkTree C B = true →
      evalRootMatY G Δ Q rt.k rt.m cBlkTree F B =
        (∑ r : Fin ws.length, (ws.get r : ℝ) *
          ∑ u : Fin rt.k → V,
            (∑ i : Fin F.length, (((C.getD i.1 []).getD r.1 0 : ℝ) * C_flag (F.get i) u)) ^ 2) / denom := by
    intro F
    induction F with
    | nil =>
      intro C B _ hCL _ hchk
      cases C with
      | nil =>
        cases B with
        | nil => simp [evalRootMatY]
        | cons _ _ => simp [checkRootMatrix] at hchk
      | cons _ _ => simp at hCL
    | cons fg_i restF ih =>
      intro C B hF hCL hClen hchk
      cases C with
      | nil => simp at hCL
      | cons ci restC =>
        cases B with
        | nil => simp [checkRootMatrix] at hchk
        | cons rowBids restB =>
          simp only [List.length_cons] at hCL
          unfold checkRootMatrix at hchk
          simp only [Bool.and_eq_true] at hchk
          cases rowBids with
          | nil => simp [checkRootRow] at hchk
          | cons bid0 restRowBids =>
            have hrow_chk := hchk.1
            unfold checkRootRow at hrow_chk
            simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hrow_chk
            have hfgi : fg_i ∈ rt.flags := hF fg_i List.mem_cons_self
            have hci : ci.length = ws.length := hClen ci List.mem_cons_self
            have hoff := hrow_off fg_i ci restF restC restRowBids hfgi hci
              (fun x hx => hF x (List.mem_cons_of_mem _ hx)) (by omega)
              (fun x hx => hClen x (List.mem_cons_of_mem _ hx)) hrow_chk.2
            have hrec := ih restC restB
              (fun x hx => hF x (List.mem_cons_of_mem _ hx)) (by omega)
              (fun x hx => hClen x (List.mem_cons_of_mem _ hx)) hchk.2
            unfold evalRootMatY evalRootRowY
            rw [hrow_chk.1, hglue fg_i hfgi fg_i hfgi, hoff, hrec, hdot ci ci hci hci]
            rw [← mul_div_assoc, ← add_div, ← add_div]
            congr 1
            rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro r _
            rw [show (ws.get r : ℝ) * (ci.getD r.1 0 : ℝ) * (ci.getD r.1 0 : ℝ) *
                  (∑ u : Fin rt.k → V, C_flag fg_i u * C_flag fg_i u) =
                (ws.get r : ℝ) * ((ci.getD r.1 0 : ℝ) * (ci.getD r.1 0 : ℝ) *
                  (∑ u : Fin rt.k → V, C_flag fg_i u * C_flag fg_i u)) by ring]
            rw [← mul_add, ← mul_add]
            congr 1
            rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro u _
            show _ = (∑ i : Fin (restF.length + 1),
              (((ci :: restC).getD i.1 []).getD r.1 0 : ℝ) * C_flag ((fg_i :: restF).get i) u) ^ 2
            rw [Fin.sum_univ_succ]
            simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ,
              List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ]
            ring
  rw [hexpand rt.flags cols bidMat (fun _ h => h) hlen hclens hmat]
  apply div_nonneg _ hdenom_pos.le
  apply Finset.sum_nonneg; intro r _
  apply mul_nonneg
  · exact_mod_cast hws (ws.get r) (List.get_mem _ _)
  · apply Finset.sum_nonneg; intro u _; exact sq_nonneg _

/-! ### Part 4: `D`-Symmetrization, Section Key Verifier & Master Soundness -/

/-- Exact integer coefficients of the 10 moment monomials for a section (with `1 / denom`
already folded in so `∑ w, coeff(w) * denom(w) * E[w]` equals the scaled target minus `B`-terms). -/
structure PolyWeights where
  w1 : ℤ
  wt : ℤ
  wm : ℤ
  ws : ℤ
  wtt : ℤ
  wmt : ℤ
  wst : ℤ
  wmm : ℤ
  wms : ℤ
  wss : ℤ
deriving DecidableEq, Repr

/-- Shared Layer 2 + Layer 3A geometry record for one canonical key `k ∈ 0..23789`. -/
structure KeyGeom where
  k : ℕ
  n : ℕ
  g : ℕ
  r : ℕ
  aut : ℕ
  mom0 : ℕ
  mom1 : ℕ
  mom2 : ℕ
  dWits : List ℕ
  luWits : List ℕ
  sInc : List (ℕ × ℕ)
deriving DecidableEq, Repr

/-- Verify ONE `KeyGeom` record against `keyPackTree`, fast moments, `D`-deletion, `L/U`-deletion,
and `sIncTree`! Shared ONCE across all 5 sections! -/
def checkKeyGeom (keyPackTree : Tree16 ℕ) (sIncTree : Tree16 (List (ℕ × ℕ))) (kg : KeyGeom) : Bool :=
  let info := keyPackTree.get4 0 kg.k
  let okPack := (info &&& 7 == kg.n) && (((info >>> 3) &&& 32767) == kg.g) &&
                (((info >>> 18) &&& 32767) == kg.r) && ((info >>> 33) == kg.aut)
  let okMom :=
    match kg.n with
    | 2 => kg.mom0 == ((genPerms 2).filter (fun p => matchPerm .w1 kg.g kg.r p)).length &&
           kg.mom1 == 0 && kg.mom2 == 0
    | 3 => kg.mom0 == ((genPerms 3).filter (fun p => matchPerm .wt kg.g kg.r p)).length &&
           kg.mom1 == 0 && kg.mom2 == 0
    | 4 => kg.mom0 == ((genPerms 4).filter (fun p => matchPerm .wm kg.g kg.r p)).length &&
           kg.mom1 == ((genPerms 4).filter (fun p => matchPerm .ws kg.g kg.r p)).length &&
           kg.mom2 == ((genPerms 4).filter (fun p => matchPerm .wtt kg.g kg.r p)).length
    | 5 => let m5 := fastMoments5 kg.g kg.r
           kg.mom0 == m5.1 && kg.mom1 == m5.2 && kg.mom2 == 0
    | 6 => let m6 := fastMoments6 kg.g kg.r
           kg.mom0 == m6.1 && kg.mom1 == m6.2.1 && kg.mom2 == m6.2.2
    | _ => false
  let okD := if kg.n ≥ 3 then checkDDelList (kg.n - 1) keyPackTree kg.g kg.r 0 kg.dWits else kg.dWits.isEmpty
  let okLU := if kg.n ≥ 4 then checkLUDelKey (kg.n - 2) keyPackTree kg.g kg.r kg.luWits else kg.luWits.isEmpty
  let okS := kg.sInc == sIncTree.get4 [] kg.k
  okPack && okMom && okD && okLU && okS

/-- Verify `wDSumTree` and `wDSymTree` against raw per-parent `D`-weights `wDList` (`kp < 729`)
and the automorphism subgroup `auts` of each parent key `kp`! -/
def checkDSymEntry (wDSumTree wDSymTree : Tree16 ℤ) (kp n : ℕ) (auts : List ℕ) (ws : List ℤ) : Bool :=
  (ws.length == n) &&
  (wDSumTree.get3 0 kp == ws.sum) &&
  (List.range n).all fun v =>
    wDSymTree.get3 0 (kp * 5 + v) == auts.foldl (fun acc p => acc + ws.getD (pAt p v) 0) 0

/-- Verify `wLUSelfTree` and `wLUAttTree` against nonnegative integer `(pL, pU)` prices (`kp < 53`),
interval endpoints `(L_num, U_num)`, and `keyPackTree` (`aut`)! -/
def checkLUEntry (keyPackTree : Tree16 ℕ) (wLUSelfTree wLUAttTree : Tree16 ℤ)
    (L_num U_num : ℕ) (kp pL pU : ℕ) : Bool :=
  let aut := (keyPackTree.get4 0 kp) >>> 33
  let selfVal : ℤ := ((pL : ℤ) * (L_num : ℤ) - (pU : ℤ) * (U_num : ℤ)) * 4000
  let attVal : ℤ := 2 * (aut : ℤ) * (((pL : ℤ) - (pU : ℤ)) * 2000000)
  (wLUSelfTree.get2 0 kp == selfVal) && (wLUAttTree.get2 0 kp == attVal)

/-- Compute exact `aut_k`-scaled residual integer for key `kg` in a section. -/
def sectionScaledVal (pw : PolyWeights) (wDSumTree wDSymTree : Tree16 ℤ)
    (wLUSelfTree wLUAttTree : Tree16 ℤ) (cBlkTree : Tree16 ℤ) (kg : KeyGeom) : ℤ :=
  let momTerm : ℤ :=
    match kg.n with
    | 2 => pw.w1 * (kg.mom0 : ℤ)
    | 3 => pw.wt * (kg.mom0 : ℤ)
    | 4 => pw.wm * (kg.mom0 : ℤ) + pw.ws * (kg.mom1 : ℤ) + pw.wtt * (kg.mom2 : ℤ)
    | 5 => pw.wmt * (kg.mom0 : ℤ) + pw.wst * (kg.mom1 : ℤ)
    | _ => pw.wmm * (kg.mom0 : ℤ) + pw.wms * (kg.mom1 : ℤ) + pw.wss * (kg.mom2 : ℤ)
  let dParent : ℤ := if kg.k < 729 then wDSumTree.get3 0 kg.k else 0
  let dChild : ℤ := if kg.n ≥ 3 then evalDChildList (kg.n - 1) wDSymTree kg.g 0 kg.dWits else 0
  let luParent : ℤ := if kg.k < 53 then wLUSelfTree.get2 0 kg.k else 0
  let luChild : ℤ := if kg.n ≥ 4 then evalLUChildList wLUAttTree kg.luWits else 0
  let sTerm : ℤ := evalSInc cBlkTree kg.sInc
  momTerm + (kg.aut : ℤ) * (luParent - dParent - sTerm) + dChild - luChild

/-- Check nonnegativity, exact zero set, 4 defect margins (`k ∈ {1, 3, 4, 5}`), and exact
positive margin floor (`* 10^9 / unit`) on one `KeyGeom`! -/
def checkSectionKey (unit marginDenom minMarginFloor : ℤ) (isZeroKey : ℕ → Bool)
    (pw : PolyWeights) (wDSumTree wDSymTree wLUSelfTree wLUAttTree cBlkTree : Tree16 ℤ)
    (kg : KeyGeom) : Bool :=
  let v := sectionScaledVal pw wDSumTree wDSymTree wLUSelfTree wLUAttTree cBlkTree kg
  let okNonneg := decide (0 ≤ v)
  let okZero := (v == 0) == isZeroKey kg.k
  let isDefect := (kg.k == 1) || (kg.k == 3) || (kg.k == 4) || (kg.k == 5)
  let okDefect := if isDefect then decide ((kg.aut : ℤ) * unit ≤ v * marginDenom) else true
  let okMin := if decide (0 < v) then decide ((kg.aut : ℤ) * unit * minMarginFloor ≤ v * 1000000000) else true
  okNonneg && okZero && okDefect && okMin

/-- The 4 defect keys at `n = 3` (`k = 1, 3, 4, 5`: `(3, 3, 2)`, `(3, 7, 4)`, `(3, 7, 6)`, `(3, 7, 7)`)
sum to `deltaQ Δ Q` by `ColoredCounts.Y_defect` + `Y_perm`! -/
lemma Y_defect_canonical {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hreg : ∀ z : V, G.degree z = Δ) {Q : Finset (Sym2 V)}
    (hQ : Q ⊆ G.edgeFinset) (hpos : 0 < Q.card) :
    Y G Δ Q 3 3 2 + Y G Δ Q 3 7 4 + Y G Δ Q 3 7 6 + Y G Δ Q 3 7 7 = deltaQ Δ Q := by
  -- Swap permutations on `Fin 3` mapping canonical max-orbit red masks to `Y_defect`'s masks:
  -- `(3, 3, 2) -> (3, 3, 1)` via swap `1 ↔ 2`: `p = 0 | (2 << 3) | (1 << 6) = 80`
  -- `(3, 7, 4) -> (3, 7, 1)` via swap `0 ↔ 2`: `p = 2 | (1 << 3) | (0 << 6) = 10`
  -- `(3, 7, 6) -> (3, 7, 3)` via swap `0 ↔ 2`: `p = 2 | (1 << 3) | (0 << 6) = 10`
  have h1 : Y G Δ Q 3 3 2 = Y G Δ Q 3 3 1 := by
    have hv : isValidPerm 3 80 = true := by decide
    have hg : relabelMask 3 80 3 = 3 := by decide
    have hr : relabelMask 3 80 2 = 1 := by decide
    have h := Y_perm (G := G) (Δ := Δ) (Q := Q) (n := 3) (g := 3) (r := 2) (by decide) hv
    rw [hg, hr] at h; exact h.symm
  have h2 : Y G Δ Q 3 7 4 = Y G Δ Q 3 7 1 := by
    have hv : isValidPerm 3 10 = true := by decide
    have hg : relabelMask 3 10 7 = 7 := by decide
    have hr : relabelMask 3 10 4 = 1 := by decide
    have h := Y_perm (G := G) (Δ := Δ) (Q := Q) (n := 3) (g := 7) (r := 4) (by decide) hv
    rw [hg, hr] at h; exact h.symm
  have h3 : Y G Δ Q 3 7 6 = Y G Δ Q 3 7 3 := by
    have hv : isValidPerm 3 10 = true := by decide
    have hg : relabelMask 3 10 7 = 7 := by decide
    have hr : relabelMask 3 10 6 = 3 := by decide
    have h := Y_perm (G := G) (Δ := Δ) (Q := Q) (n := 3) (g := 7) (r := 6) (by decide) hv
    rw [hg, hr] at h; exact h.symm
  rw [h1, h2, h3]
  have _ := hΔ; have _ := hpos
  exact (Y_defect hreg hQ).symm

/-- Generic lower bound from verified key-level nonnegativity + 4 defect margins (`k = 1, 3, 4, 5`):
if `scaledVal k ≥ 0` for all `k < 23790` and `scaledVal k * marginDenom ≥ aut_k * unit` for
`k ∈ {1, 3, 4, 5}`, then
`∑ k ∈ range 23790, (scaledVal k / aut_k) * Y_key k ≥ (unit / marginDenom) * deltaQ Δ Q`! -/
theorem sum_scaledVal_ge_defect {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hreg : ∀ z : V, G.degree z = Δ) {Q : Finset (Sym2 V)}
    (hQ : Q ⊆ G.edgeFinset) (hpos : 0 < Q.card)
    (unit marginDenom : ℤ) (hunit : 0 < unit) (hmd : 0 < marginDenom)
    (keyPackTree : Tree16 ℕ) (scaledVal : ℕ → ℤ)
    (hdef_keys :
      (keyPackTree.get4 0 1 &&& 7 = 3 ∧ ((keyPackTree.get4 0 1 >>> 3) &&& 32767) = 3 ∧ ((keyPackTree.get4 0 1 >>> 18) &&& 32767) = 2) ∧
      (keyPackTree.get4 0 3 &&& 7 = 3 ∧ ((keyPackTree.get4 0 3 >>> 3) &&& 32767) = 7 ∧ ((keyPackTree.get4 0 3 >>> 18) &&& 32767) = 4) ∧
      (keyPackTree.get4 0 4 &&& 7 = 3 ∧ ((keyPackTree.get4 0 4 >>> 3) &&& 32767) = 7 ∧ ((keyPackTree.get4 0 4 >>> 18) &&& 32767) = 6) ∧
      (keyPackTree.get4 0 5 &&& 7 = 3 ∧ ((keyPackTree.get4 0 5 >>> 3) &&& 32767) = 7 ∧ ((keyPackTree.get4 0 5 >>> 18) &&& 32767) = 7))
    (haut_pos : ∀ k < 23790, 0 < (keyPackTree.get4 0 k >>> 33))
    (hnonneg : ∀ k < 23790, 0 ≤ scaledVal k)
    (hdef_margin : ∀ k ∈ ({1, 3, 4, 5} : Finset ℕ),
      ((keyPackTree.get4 0 k >>> 33) : ℤ) * unit ≤ scaledVal k * marginDenom) :
    let Y_key : ℕ → ℝ := fun k =>
      let info := keyPackTree.get4 0 k
      Y G Δ Q (info &&& 7) ((info >>> 3) &&& 32767) ((info >>> 18) &&& 32767)
    ((unit : ℝ) / (marginDenom : ℝ)) * deltaQ Δ Q ≤
      ∑ k ∈ Finset.range 23790,
        ((scaledVal k : ℝ) / ((keyPackTree.get4 0 k >>> 33 : ℕ) : ℝ)) * Y_key k := by
  intro Y_key
  have _ := hunit
  have hYnn : ∀ k, (0 : ℝ) ≤ Y_key k := fun k => Y_nonneg G Δ Q _ _ _
  have hterm_nn : ∀ k ∈ Finset.range 23790,
      (0 : ℝ) ≤ ((scaledVal k : ℝ) / ((keyPackTree.get4 0 k >>> 33 : ℕ) : ℝ)) * Y_key k := by
    intro k hk
    have hklt : k < 23790 := Finset.mem_range.mp hk
    apply mul_nonneg _ (hYnn k)
    apply div_nonneg
    · exact_mod_cast hnonneg k hklt
    · exact Nat.cast_nonneg _
  have hsub : ({1, 3, 4, 5} : Finset ℕ) ⊆ Finset.range 23790 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_range]; omega
  have hge_sub : ∑ k ∈ ({1, 3, 4, 5} : Finset ℕ),
      ((scaledVal k : ℝ) / ((keyPackTree.get4 0 k >>> 33 : ℕ) : ℝ)) * Y_key k ≤
      ∑ k ∈ Finset.range 23790,
      ((scaledVal k : ℝ) / ((keyPackTree.get4 0 k >>> 33 : ℕ) : ℝ)) * Y_key k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => hterm_nn k hk)
  have hdef_ge : ∀ k ∈ ({1, 3, 4, 5} : Finset ℕ),
      ((unit : ℝ) / (marginDenom : ℝ)) * Y_key k ≤
      ((scaledVal k : ℝ) / ((keyPackTree.get4 0 k >>> 33 : ℕ) : ℝ)) * Y_key k := by
    intro k hk
    apply mul_le_mul_of_nonneg_right _ (hYnn k)
    have hklt : k < 23790 := Finset.mem_range.mp (hsub hk)
    have ha : (0 : ℝ) < ((keyPackTree.get4 0 k >>> 33 : ℕ) : ℝ) := by exact_mod_cast haut_pos k hklt
    have hm : (0 : ℝ) < (marginDenom : ℝ) := by exact_mod_cast hmd
    rw [div_le_div_iff₀ hm ha]
    have hZ : ((((keyPackTree.get4 0 k >>> 33 : ℕ) : ℤ) * unit : ℤ) : ℝ) ≤
        ((scaledVal k * marginDenom : ℤ) : ℝ) := Int.cast_le.mpr (hdef_margin k hk)
    simp only [Int.cast_mul, Int.cast_natCast] at hZ
    linarith
  have hsum_def : ((unit : ℝ) / (marginDenom : ℝ)) * (Y_key 1 + Y_key 3 + Y_key 4 + Y_key 5) ≤
      ∑ k ∈ ({1, 3, 4, 5} : Finset ℕ),
        ((scaledVal k : ℝ) / ((keyPackTree.get4 0 k >>> 33 : ℕ) : ℝ)) * Y_key k := by
    calc ((unit : ℝ) / (marginDenom : ℝ)) * (Y_key 1 + Y_key 3 + Y_key 4 + Y_key 5)
        = ∑ k ∈ ({1, 3, 4, 5} : Finset ℕ), ((unit : ℝ) / (marginDenom : ℝ)) * Y_key k := by
          simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({3, 4, 5} : Finset ℕ)),
            Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5} : Finset ℕ)),
            Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5} : Finset ℕ)),
            Finset.sum_singleton]
          ring
      _ ≤ _ := Finset.sum_le_sum hdef_ge
  have hYdef : Y_key 1 + Y_key 3 + Y_key 4 + Y_key 5 = deltaQ Δ Q := by
    dsimp only [Y_key]
    rw [hdef_keys.1.1, hdef_keys.1.2.1, hdef_keys.1.2.2,
        hdef_keys.2.1.1, hdef_keys.2.1.2.1, hdef_keys.2.1.2.2,
        hdef_keys.2.2.1.1, hdef_keys.2.2.1.2.1, hdef_keys.2.2.1.2.2,
        hdef_keys.2.2.2.1, hdef_keys.2.2.2.2.1, hdef_keys.2.2.2.2.2]
    exact Y_defect_canonical hΔ hreg hQ hpos
  rw [hYdef] at hsum_def
  exact le_trans hsum_def hge_sub

end ErdosNesetril


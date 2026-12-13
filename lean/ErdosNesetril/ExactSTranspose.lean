module

public import ErdosNesetril.ExactRoots
public import ErdosNesetril.ExactSKey_0
public import ErdosNesetril.ExactSKey_1
public import ErdosNesetril.ExactSKey_2
public import ErdosNesetril.ExactSKey_3
public import ErdosNesetril.ExactSKey_4
public import ErdosNesetril.ExactSKey_5
public import ErdosNesetril.ExactSKey_6
public import ErdosNesetril.ExactSKey_7
public import ErdosNesetril.ExactSKey_8
public import ErdosNesetril.ExactSKey_9
public import ErdosNesetril.ExactSKey_10
public import ErdosNesetril.ExactSKey_11
public import ErdosNesetril.ExactSKey_12
public import ErdosNesetril.ExactSKey_13
public import ErdosNesetril.ExactSKey_14
public import ErdosNesetril.ExactSKey_15
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

@[expose] public section

/-!
# Shared Layer 3A Transpose Theorem (`ExactSTranspose`)

Combines `ExactRoots`, all 16 `ExactSBlock_0..15` shards, and all 16 `ExactSKey_0..15`
shards into the single shared transpose identity `sound_all_s_transpose` used by all
five sections `H, P1, P2, P3, P4`!
-/

namespace ErdosNesetril

/-- Unified shared `sInc` lookup across the 16 key-range shards (`k ∈ 0..23789`). -/
def sIncAt (k : ℕ) : List (ℕ × ℕ) :=
  match k / 1500 with
  | 0  => sIncTree_r0.get4 [] k
  | 1  => sIncTree_r1.get4 [] k
  | 2  => sIncTree_r2.get4 [] k
  | 3  => sIncTree_r3.get4 [] k
  | 4  => sIncTree_r4.get4 [] k
  | 5  => sIncTree_r5.get4 [] k
  | 6  => sIncTree_r6.get4 [] k
  | 7  => sIncTree_r7.get4 [] k
  | 8  => sIncTree_r8.get4 [] k
  | 9  => sIncTree_r9.get4 [] k
  | 10 => sIncTree_r10.get4 [] k
  | 11 => sIncTree_r11.get4 [] k
  | 12 => sIncTree_r12.get4 [] k
  | 13 => sIncTree_r13.get4 [] k
  | 14 => sIncTree_r14.get4 [] k
  | _  => sIncTree_r15.get4 [] k

def allSBlocks : List SBlock :=
  sblks_0 ++ sblks_1 ++ sblks_2 ++ sblks_3 ++ sblks_4 ++ sblks_5 ++ sblks_6 ++ sblks_7 ++
  sblks_8 ++ sblks_9 ++ sblks_10 ++ sblks_11 ++ sblks_12 ++ sblks_13 ++ sblks_14 ++ sblks_15

set_option maxRecDepth 400000 in
lemma allSBlocks_eq_roots :
    allSBlocks.map (fun b => (b.blkId, b.k, b.m, b.g, b.r)) = allRootBlockSpecs := by
  decide +kernel

lemma sIncTree_r15_tail : ∀ d, 1290 ≤ d → d < 1500 → sIncTree_r15.get4 [] (22500 + d) = [] := by
  have h : (List.range 210).all (fun j => (sIncTree_r15.get4 [] (22500 + (1290 + j))).isEmpty) = true := by
    decide +kernel
  intro d hd1 hd2
  have hm := List.all_eq_true.mp h (d - 1290) (List.mem_range.mpr (by omega))
  rw [List.isEmpty_iff] at hm
  simpa [show 1290 + (d - 1290) = d by omega] using hm

private def shardCell : ℕ → ℕ → List (ℕ × ℕ)
  | 0,  0 => sbShardOut_0_r0  | 0,  1 => sbShardOut_0_r1  | 0,  2 => sbShardOut_0_r2  | 0,  3 => sbShardOut_0_r3
  | 0,  4 => sbShardOut_0_r4  | 0,  5 => sbShardOut_0_r5  | 0,  6 => sbShardOut_0_r6  | 0,  7 => sbShardOut_0_r7
  | 0,  8 => sbShardOut_0_r8  | 0,  9 => sbShardOut_0_r9  | 0, 10 => sbShardOut_0_r10 | 0, 11 => sbShardOut_0_r11
  | 0, 12 => sbShardOut_0_r12 | 0, 13 => sbShardOut_0_r13 | 0, 14 => sbShardOut_0_r14 | 0, _  => sbShardOut_0_r15
  | 1,  0 => sbShardOut_1_r0  | 1,  1 => sbShardOut_1_r1  | 1,  2 => sbShardOut_1_r2  | 1,  3 => sbShardOut_1_r3
  | 1,  4 => sbShardOut_1_r4  | 1,  5 => sbShardOut_1_r5  | 1,  6 => sbShardOut_1_r6  | 1,  7 => sbShardOut_1_r7
  | 1,  8 => sbShardOut_1_r8  | 1,  9 => sbShardOut_1_r9  | 1, 10 => sbShardOut_1_r10 | 1, 11 => sbShardOut_1_r11
  | 1, 12 => sbShardOut_1_r12 | 1, 13 => sbShardOut_1_r13 | 1, 14 => sbShardOut_1_r14 | 1, _  => sbShardOut_1_r15
  | 2,  0 => sbShardOut_2_r0  | 2,  1 => sbShardOut_2_r1  | 2,  2 => sbShardOut_2_r2  | 2,  3 => sbShardOut_2_r3
  | 2,  4 => sbShardOut_2_r4  | 2,  5 => sbShardOut_2_r5  | 2,  6 => sbShardOut_2_r6  | 2,  7 => sbShardOut_2_r7
  | 2,  8 => sbShardOut_2_r8  | 2,  9 => sbShardOut_2_r9  | 2, 10 => sbShardOut_2_r10 | 2, 11 => sbShardOut_2_r11
  | 2, 12 => sbShardOut_2_r12 | 2, 13 => sbShardOut_2_r13 | 2, 14 => sbShardOut_2_r14 | 2, _  => sbShardOut_2_r15
  | 3,  0 => sbShardOut_3_r0  | 3,  1 => sbShardOut_3_r1  | 3,  2 => sbShardOut_3_r2  | 3,  3 => sbShardOut_3_r3
  | 3,  4 => sbShardOut_3_r4  | 3,  5 => sbShardOut_3_r5  | 3,  6 => sbShardOut_3_r6  | 3,  7 => sbShardOut_3_r7
  | 3,  8 => sbShardOut_3_r8  | 3,  9 => sbShardOut_3_r9  | 3, 10 => sbShardOut_3_r10 | 3, 11 => sbShardOut_3_r11
  | 3, 12 => sbShardOut_3_r12 | 3, 13 => sbShardOut_3_r13 | 3, 14 => sbShardOut_3_r14 | 3, _  => sbShardOut_3_r15
  | 4,  0 => sbShardOut_4_r0  | 4,  1 => sbShardOut_4_r1  | 4,  2 => sbShardOut_4_r2  | 4,  3 => sbShardOut_4_r3
  | 4,  4 => sbShardOut_4_r4  | 4,  5 => sbShardOut_4_r5  | 4,  6 => sbShardOut_4_r6  | 4,  7 => sbShardOut_4_r7
  | 4,  8 => sbShardOut_4_r8  | 4,  9 => sbShardOut_4_r9  | 4, 10 => sbShardOut_4_r10 | 4, 11 => sbShardOut_4_r11
  | 4, 12 => sbShardOut_4_r12 | 4, 13 => sbShardOut_4_r13 | 4, 14 => sbShardOut_4_r14 | 4, _  => sbShardOut_4_r15
  | 5,  0 => sbShardOut_5_r0  | 5,  1 => sbShardOut_5_r1  | 5,  2 => sbShardOut_5_r2  | 5,  3 => sbShardOut_5_r3
  | 5,  4 => sbShardOut_5_r4  | 5,  5 => sbShardOut_5_r5  | 5,  6 => sbShardOut_5_r6  | 5,  7 => sbShardOut_5_r7
  | 5,  8 => sbShardOut_5_r8  | 5,  9 => sbShardOut_5_r9  | 5, 10 => sbShardOut_5_r10 | 5, 11 => sbShardOut_5_r11
  | 5, 12 => sbShardOut_5_r12 | 5, 13 => sbShardOut_5_r13 | 5, 14 => sbShardOut_5_r14 | 5, _  => sbShardOut_5_r15
  | 6,  0 => sbShardOut_6_r0  | 6,  1 => sbShardOut_6_r1  | 6,  2 => sbShardOut_6_r2  | 6,  3 => sbShardOut_6_r3
  | 6,  4 => sbShardOut_6_r4  | 6,  5 => sbShardOut_6_r5  | 6,  6 => sbShardOut_6_r6  | 6,  7 => sbShardOut_6_r7
  | 6,  8 => sbShardOut_6_r8  | 6,  9 => sbShardOut_6_r9  | 6, 10 => sbShardOut_6_r10 | 6, 11 => sbShardOut_6_r11
  | 6, 12 => sbShardOut_6_r12 | 6, 13 => sbShardOut_6_r13 | 6, 14 => sbShardOut_6_r14 | 6, _  => sbShardOut_6_r15
  | 7,  0 => sbShardOut_7_r0  | 7,  1 => sbShardOut_7_r1  | 7,  2 => sbShardOut_7_r2  | 7,  3 => sbShardOut_7_r3
  | 7,  4 => sbShardOut_7_r4  | 7,  5 => sbShardOut_7_r5  | 7,  6 => sbShardOut_7_r6  | 7,  7 => sbShardOut_7_r7
  | 7,  8 => sbShardOut_7_r8  | 7,  9 => sbShardOut_7_r9  | 7, 10 => sbShardOut_7_r10 | 7, 11 => sbShardOut_7_r11
  | 7, 12 => sbShardOut_7_r12 | 7, 13 => sbShardOut_7_r13 | 7, 14 => sbShardOut_7_r14 | 7, _  => sbShardOut_7_r15
  | 8,  0 => sbShardOut_8_r0  | 8,  1 => sbShardOut_8_r1  | 8,  2 => sbShardOut_8_r2  | 8,  3 => sbShardOut_8_r3
  | 8,  4 => sbShardOut_8_r4  | 8,  5 => sbShardOut_8_r5  | 8,  6 => sbShardOut_8_r6  | 8,  7 => sbShardOut_8_r7
  | 8,  8 => sbShardOut_8_r8  | 8,  9 => sbShardOut_8_r9  | 8, 10 => sbShardOut_8_r10 | 8, 11 => sbShardOut_8_r11
  | 8, 12 => sbShardOut_8_r12 | 8, 13 => sbShardOut_8_r13 | 8, 14 => sbShardOut_8_r14 | 8, _  => sbShardOut_8_r15
  | 9,  0 => sbShardOut_9_r0  | 9,  1 => sbShardOut_9_r1  | 9,  2 => sbShardOut_9_r2  | 9,  3 => sbShardOut_9_r3
  | 9,  4 => sbShardOut_9_r4  | 9,  5 => sbShardOut_9_r5  | 9,  6 => sbShardOut_9_r6  | 9,  7 => sbShardOut_9_r7
  | 9,  8 => sbShardOut_9_r8  | 9,  9 => sbShardOut_9_r9  | 9, 10 => sbShardOut_9_r10 | 9, 11 => sbShardOut_9_r11
  | 9, 12 => sbShardOut_9_r12 | 9, 13 => sbShardOut_9_r13 | 9, 14 => sbShardOut_9_r14 | 9, _  => sbShardOut_9_r15
  | 10,  0 => sbShardOut_10_r0  | 10,  1 => sbShardOut_10_r1  | 10,  2 => sbShardOut_10_r2  | 10,  3 => sbShardOut_10_r3
  | 10,  4 => sbShardOut_10_r4  | 10,  5 => sbShardOut_10_r5  | 10,  6 => sbShardOut_10_r6  | 10,  7 => sbShardOut_10_r7
  | 10,  8 => sbShardOut_10_r8  | 10,  9 => sbShardOut_10_r9  | 10, 10 => sbShardOut_10_r10 | 10, 11 => sbShardOut_10_r11
  | 10, 12 => sbShardOut_10_r12 | 10, 13 => sbShardOut_10_r13 | 10, 14 => sbShardOut_10_r14 | 10, _  => sbShardOut_10_r15
  | 11,  0 => sbShardOut_11_r0  | 11,  1 => sbShardOut_11_r1  | 11,  2 => sbShardOut_11_r2  | 11,  3 => sbShardOut_11_r3
  | 11,  4 => sbShardOut_11_r4  | 11,  5 => sbShardOut_11_r5  | 11,  6 => sbShardOut_11_r6  | 11,  7 => sbShardOut_11_r7
  | 11,  8 => sbShardOut_11_r8  | 11,  9 => sbShardOut_11_r9  | 11, 10 => sbShardOut_11_r10 | 11, 11 => sbShardOut_11_r11
  | 11, 12 => sbShardOut_11_r12 | 11, 13 => sbShardOut_11_r13 | 11, 14 => sbShardOut_11_r14 | 11, _  => sbShardOut_11_r15
  | 12,  0 => sbShardOut_12_r0  | 12,  1 => sbShardOut_12_r1  | 12,  2 => sbShardOut_12_r2  | 12,  3 => sbShardOut_12_r3
  | 12,  4 => sbShardOut_12_r4  | 12,  5 => sbShardOut_12_r5  | 12,  6 => sbShardOut_12_r6  | 12,  7 => sbShardOut_12_r7
  | 12,  8 => sbShardOut_12_r8  | 12,  9 => sbShardOut_12_r9  | 12, 10 => sbShardOut_12_r10 | 12, 11 => sbShardOut_12_r11
  | 12, 12 => sbShardOut_12_r12 | 12, 13 => sbShardOut_12_r13 | 12, 14 => sbShardOut_12_r14 | 12, _  => sbShardOut_12_r15
  | 13,  0 => sbShardOut_13_r0  | 13,  1 => sbShardOut_13_r1  | 13,  2 => sbShardOut_13_r2  | 13,  3 => sbShardOut_13_r3
  | 13,  4 => sbShardOut_13_r4  | 13,  5 => sbShardOut_13_r5  | 13,  6 => sbShardOut_13_r6  | 13,  7 => sbShardOut_13_r7
  | 13,  8 => sbShardOut_13_r8  | 13,  9 => sbShardOut_13_r9  | 13, 10 => sbShardOut_13_r10 | 13, 11 => sbShardOut_13_r11
  | 13, 12 => sbShardOut_13_r12 | 13, 13 => sbShardOut_13_r13 | 13, 14 => sbShardOut_13_r14 | 13, _  => sbShardOut_13_r15
  | 14,  0 => sbShardOut_14_r0  | 14,  1 => sbShardOut_14_r1  | 14,  2 => sbShardOut_14_r2  | 14,  3 => sbShardOut_14_r3
  | 14,  4 => sbShardOut_14_r4  | 14,  5 => sbShardOut_14_r5  | 14,  6 => sbShardOut_14_r6  | 14,  7 => sbShardOut_14_r7
  | 14,  8 => sbShardOut_14_r8  | 14,  9 => sbShardOut_14_r9  | 14, 10 => sbShardOut_14_r10 | 14, 11 => sbShardOut_14_r11
  | 14, 12 => sbShardOut_14_r12 | 14, 13 => sbShardOut_14_r13 | 14, 14 => sbShardOut_14_r14 | 14, _  => sbShardOut_14_r15
  | _,   0 => sbShardOut_15_r0  | _,   1 => sbShardOut_15_r1  | _,   2 => sbShardOut_15_r2  | _,   3 => sbShardOut_15_r3
  | _,   4 => sbShardOut_15_r4  | _,   5 => sbShardOut_15_r5  | _,   6 => sbShardOut_15_r6  | _,   7 => sbShardOut_15_r7
  | _,   8 => sbShardOut_15_r8  | _,   9 => sbShardOut_15_r9  | _,  10 => sbShardOut_15_r10 | _,  11 => sbShardOut_15_r11
  | _,  12 => sbShardOut_15_r12 | _,  13 => sbShardOut_15_r13 | _,  14 => sbShardOut_15_r14 | _,  _  => sbShardOut_15_r15

private lemma evalSBlockShard_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} {Q : Finset (Sym2 V)}
    (hQ : IsStrongClique G Q) (Y_key : ℕ → ℝ)
    (hYkey : ∀ n, 2 ≤ n → n ≤ 6 → ∀ keyId,
      let info := keyPackTree.get4 0 keyId
      (info &&& 7) = n → Y_key keyId = Y G Δ Q n ((info >>> 3) &&& 32767) ((info >>> 18) &&& 32767))
    (cBlk : ℕ → ℤ)
    (m0 m1 m2 m3 m4 m5 m6 m7 : List SBlock)
    (b0 b1 b2 b3 b4 b5 b6 b7 : Buckets16 (ℕ × ℕ))
    (h0 : bucketSBlocks16 keyPackTree m0 Buckets16.empty = some b0)
    (h1 : bucketSBlocks16 keyPackTree m1 Buckets16.empty = some b1)
    (h2 : bucketSBlocks16 keyPackTree m2 Buckets16.empty = some b2)
    (h3 : bucketSBlocks16 keyPackTree m3 Buckets16.empty = some b3)
    (h4 : bucketSBlocks16 keyPackTree m4 Buckets16.empty = some b4)
    (h5 : bucketSBlocks16 keyPackTree m5 Buckets16.empty = some b5)
    (h6 : bucketSBlocks16 keyPackTree m6 Buckets16.empty = some b6)
    (h7 : bucketSBlocks16 keyPackTree m7 Buckets16.empty = some b7) :
    ((m0 ++ m1 ++ m2 ++ m3 ++ m4 ++ m5 ++ m6 ++ m7).map (fun blk =>
      (cBlk blk.blkId : ℝ) *
        ((crossColored blk.k blk.m).map (fun p =>
          Y G Δ Q (blk.k + 2 * blk.m) (blk.g ||| p.1) (blk.r ||| p.2))).sum)).sum =
    evalKeyBlkPairs cBlk Y_key (b0.b0 ++ b1.b0 ++ b2.b0 ++ b3.b0 ++ b4.b0 ++ b5.b0 ++ b6.b0 ++ b7.b0) +
    evalKeyBlkPairs cBlk Y_key (b0.b1 ++ b1.b1 ++ b2.b1 ++ b3.b1 ++ b4.b1 ++ b5.b1 ++ b6.b1 ++ b7.b1) +
    evalKeyBlkPairs cBlk Y_key (b0.b2 ++ b1.b2 ++ b2.b2 ++ b3.b2 ++ b4.b2 ++ b5.b2 ++ b6.b2 ++ b7.b2) +
    evalKeyBlkPairs cBlk Y_key (b0.b3 ++ b1.b3 ++ b2.b3 ++ b3.b3 ++ b4.b3 ++ b5.b3 ++ b6.b3 ++ b7.b3) +
    evalKeyBlkPairs cBlk Y_key (b0.b4 ++ b1.b4 ++ b2.b4 ++ b3.b4 ++ b4.b4 ++ b5.b4 ++ b6.b4 ++ b7.b4) +
    evalKeyBlkPairs cBlk Y_key (b0.b5 ++ b1.b5 ++ b2.b5 ++ b3.b5 ++ b4.b5 ++ b5.b5 ++ b6.b5 ++ b7.b5) +
    evalKeyBlkPairs cBlk Y_key (b0.b6 ++ b1.b6 ++ b2.b6 ++ b3.b6 ++ b4.b6 ++ b5.b6 ++ b6.b6 ++ b7.b6) +
    evalKeyBlkPairs cBlk Y_key (b0.b7 ++ b1.b7 ++ b2.b7 ++ b3.b7 ++ b4.b7 ++ b5.b7 ++ b6.b7 ++ b7.b7) +
    evalKeyBlkPairs cBlk Y_key (b0.b8 ++ b1.b8 ++ b2.b8 ++ b3.b8 ++ b4.b8 ++ b5.b8 ++ b6.b8 ++ b7.b8) +
    evalKeyBlkPairs cBlk Y_key (b0.b9 ++ b1.b9 ++ b2.b9 ++ b3.b9 ++ b4.b9 ++ b5.b9 ++ b6.b9 ++ b7.b9) +
    evalKeyBlkPairs cBlk Y_key (b0.b10 ++ b1.b10 ++ b2.b10 ++ b3.b10 ++ b4.b10 ++ b5.b10 ++ b6.b10 ++ b7.b10) +
    evalKeyBlkPairs cBlk Y_key (b0.b11 ++ b1.b11 ++ b2.b11 ++ b3.b11 ++ b4.b11 ++ b5.b11 ++ b6.b11 ++ b7.b11) +
    evalKeyBlkPairs cBlk Y_key (b0.b12 ++ b1.b12 ++ b2.b12 ++ b3.b12 ++ b4.b12 ++ b5.b12 ++ b6.b12 ++ b7.b12) +
    evalKeyBlkPairs cBlk Y_key (b0.b13 ++ b1.b13 ++ b2.b13 ++ b3.b13 ++ b4.b13 ++ b5.b13 ++ b6.b13 ++ b7.b13) +
    evalKeyBlkPairs cBlk Y_key (b0.b14 ++ b1.b14 ++ b2.b14 ++ b3.b14 ++ b4.b14 ++ b5.b14 ++ b6.b14 ++ b7.b14) +
    evalKeyBlkPairs cBlk Y_key (b0.b15 ++ b1.b15 ++ b2.b15 ++ b3.b15 ++ b4.b15 ++ b5.b15 ++ b6.b15 ++ b7.b15) := by
  have hempty : evalBuckets16KB cBlk Y_key Buckets16.empty = 0 := by
    simp [Buckets16.empty, evalBuckets16KB, evalKeyBlkPairs]
  have s0 := sound_bucketSBlocks16 hQ keyPackTree Y_key hYkey cBlk m0 _ b0 h0
  have s1 := sound_bucketSBlocks16 hQ keyPackTree Y_key hYkey cBlk m1 _ b1 h1
  have s2 := sound_bucketSBlocks16 hQ keyPackTree Y_key hYkey cBlk m2 _ b2 h2
  have s3 := sound_bucketSBlocks16 hQ keyPackTree Y_key hYkey cBlk m3 _ b3 h3
  have s4 := sound_bucketSBlocks16 hQ keyPackTree Y_key hYkey cBlk m4 _ b4 h4
  have s5 := sound_bucketSBlocks16 hQ keyPackTree Y_key hYkey cBlk m5 _ b5 h5
  have s6 := sound_bucketSBlocks16 hQ keyPackTree Y_key hYkey cBlk m6 _ b6 h6
  have s7 := sound_bucketSBlocks16 hQ keyPackTree Y_key hYkey cBlk m7 _ b7 h7
  rw [hempty, add_zero] at s0 s1 s2 s3 s4 s5 s6 s7
  simp only [List.map_append, List.sum_append, s0, s1, s2, s3, s4, s5, s6, s7,
    evalBuckets16KB, evalKeyBlkPairs_append]
  ring

/-- **Master Shared Layer 3A Transpose Theorem**:
For ANY `cBlkTree : Tree16 ℤ` and ANY regular graph `(G, Δ, Q)`, the sum over all 42 disjoint
roots of `evalRootMatY` equals `∑ k ∈ Finset.range 23790, (evalSInc cBlkTree (sIncAt k) : ℝ) * Y_key k`! -/
theorem sound_all_s_transpose {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} {Q : Finset (Sym2 V)}
    (hQ : IsStrongClique G Q)
    (cBlkTree : Tree16 ℤ) :
    let Y_key : ℕ → ℝ := fun k =>
      let info := keyPackTree.get4 0 k
      Y G Δ Q (info &&& 7) ((info >>> 3) &&& 32767) ((info >>> 18) &&& 32767)
    (allRootsList.map (fun rb =>
      evalRootMatY G Δ Q rb.1.k rb.1.m cBlkTree rb.1.flags rb.2)).sum =
    ∑ k ∈ Finset.range 23790, (evalSInc cBlkTree (sIncAt k) : ℝ) * Y_key k := by
  intro Y_key
  have hYkey : ∀ n, 2 ≤ n → n ≤ 6 → ∀ keyId,
      let info := keyPackTree.get4 0 keyId
      (info &&& 7) = n → Y_key keyId = Y G Δ Q n ((info >>> 3) &&& 32767) ((info >>> 18) &&& 32767) := by
    intro n _ _ keyId; dsimp only [Y_key]; intro h; rw [h]
  -- Step 1: Rewrite LHS `allRootsList` sum to `allSBlocks` sum via `evalRootMatY_eq_sum_specs` + `allSBlocks_eq_roots`
  have hlhs : (allRootsList.map (fun rb =>
      evalRootMatY G Δ Q rb.1.k rb.1.m cBlkTree rb.1.flags rb.2)).sum =
      (allSBlocks.map (fun blk =>
        ((cBlkTree.get4 (0 : ℤ) blk.blkId : ℤ) : ℝ) *
          ((crossColored blk.k blk.m).map (fun p =>
            Y G Δ Q (blk.k + 2 * blk.m) (blk.g ||| p.1) (blk.r ||| p.2))).sum)).sum := by
    have h1 : (allRootsList.map (fun rb =>
        evalRootMatY G Δ Q rb.1.k rb.1.m cBlkTree rb.1.flags rb.2)).sum =
        (allRootBlockSpecs.map (fun t =>
          ((cBlkTree.get4 (0 : ℤ) t.1 : ℤ) : ℝ) *
            ((crossColored t.2.1 t.2.2.1).map (fun p =>
              Y G Δ Q (t.2.1 + 2 * t.2.2.1) (t.2.2.2.1 ||| p.1) (t.2.2.2.2 ||| p.2))).sum)).sum := by
      unfold allRootBlockSpecs
      have hsum_flatMap : ∀ {α β : Type} (L : List α) (g : α → List β) (f : β → ℝ),
          ((L.flatMap g).map f).sum = (L.map (fun x => ((g x).map f).sum)).sum := by
        intro α β L g f; induction L with
        | nil => simp
        | cons a t ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
      rw [hsum_flatMap allRootsList]
      congr 1; apply List.map_congr_left; intro rb _
      exact evalRootMatY_eq_sum_specs G Δ Q rb.1.k rb.1.m cBlkTree rb.1.flags rb.2
    rw [h1, ← allSBlocks_eq_roots, List.map_map]; rfl
  rw [hlhs]
  -- Step 2: Expand `allSBlocks` across all 16 shards and swap the 16×16 sum to `sKeyRaw_r0..15`!
  let cBlk : ℕ → ℤ := fun b => cBlkTree.get4 0 b
  have hs0  := evalSBlockShard_eq hQ Y_key hYkey cBlk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sblks_0_m0_ok sblks_0_m1_ok sblks_0_m2_ok sblks_0_m3_ok sblks_0_m4_ok sblks_0_m5_ok sblks_0_m6_ok sblks_0_m7_ok
  have hs1  := evalSBlockShard_eq hQ Y_key hYkey cBlk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sblks_1_m0_ok sblks_1_m1_ok sblks_1_m2_ok sblks_1_m3_ok sblks_1_m4_ok sblks_1_m5_ok sblks_1_m6_ok sblks_1_m7_ok
  have hs2  := evalSBlockShard_eq hQ Y_key hYkey cBlk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sblks_2_m0_ok sblks_2_m1_ok sblks_2_m2_ok sblks_2_m3_ok sblks_2_m4_ok sblks_2_m5_ok sblks_2_m6_ok sblks_2_m7_ok
  have hs3  := evalSBlockShard_eq hQ Y_key hYkey cBlk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sblks_3_m0_ok sblks_3_m1_ok sblks_3_m2_ok sblks_3_m3_ok sblks_3_m4_ok sblks_3_m5_ok sblks_3_m6_ok sblks_3_m7_ok
  have hs4  := evalSBlockShard_eq hQ Y_key hYkey cBlk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sblks_4_m0_ok sblks_4_m1_ok sblks_4_m2_ok sblks_4_m3_ok sblks_4_m4_ok sblks_4_m5_ok sblks_4_m6_ok sblks_4_m7_ok
  have hs5  := evalSBlockShard_eq hQ Y_key hYkey cBlk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sblks_5_m0_ok sblks_5_m1_ok sblks_5_m2_ok sblks_5_m3_ok sblks_5_m4_ok sblks_5_m5_ok sblks_5_m6_ok sblks_5_m7_ok
  have hs6  := evalSBlockShard_eq hQ Y_key hYkey cBlk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sblks_6_m0_ok sblks_6_m1_ok sblks_6_m2_ok sblks_6_m3_ok sblks_6_m4_ok sblks_6_m5_ok sblks_6_m6_ok sblks_6_m7_ok
  have hs7  := evalSBlockShard_eq hQ Y_key hYkey cBlk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sblks_7_m0_ok sblks_7_m1_ok sblks_7_m2_ok sblks_7_m3_ok sblks_7_m4_ok sblks_7_m5_ok sblks_7_m6_ok sblks_7_m7_ok
  have hs8  := evalSBlockShard_eq hQ Y_key hYkey cBlk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sblks_8_m0_ok sblks_8_m1_ok sblks_8_m2_ok sblks_8_m3_ok sblks_8_m4_ok sblks_8_m5_ok sblks_8_m6_ok sblks_8_m7_ok
  have hs9  := evalSBlockShard_eq hQ Y_key hYkey cBlk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sblks_9_m0_ok sblks_9_m1_ok sblks_9_m2_ok sblks_9_m3_ok sblks_9_m4_ok sblks_9_m5_ok sblks_9_m6_ok sblks_9_m7_ok
  have hs10 := evalSBlockShard_eq hQ Y_key hYkey cBlk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sblks_10_m0_ok sblks_10_m1_ok sblks_10_m2_ok sblks_10_m3_ok sblks_10_m4_ok sblks_10_m5_ok sblks_10_m6_ok sblks_10_m7_ok
  have hs11 := evalSBlockShard_eq hQ Y_key hYkey cBlk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sblks_11_m0_ok sblks_11_m1_ok sblks_11_m2_ok sblks_11_m3_ok sblks_11_m4_ok sblks_11_m5_ok sblks_11_m6_ok sblks_11_m7_ok
  have hs12 := evalSBlockShard_eq hQ Y_key hYkey cBlk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sblks_12_m0_ok sblks_12_m1_ok sblks_12_m2_ok sblks_12_m3_ok sblks_12_m4_ok sblks_12_m5_ok sblks_12_m6_ok sblks_12_m7_ok
  have hs13 := evalSBlockShard_eq hQ Y_key hYkey cBlk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sblks_13_m0_ok sblks_13_m1_ok sblks_13_m2_ok sblks_13_m3_ok sblks_13_m4_ok sblks_13_m5_ok sblks_13_m6_ok sblks_13_m7_ok
  have hs14 := evalSBlockShard_eq hQ Y_key hYkey cBlk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sblks_14_m0_ok sblks_14_m1_ok sblks_14_m2_ok sblks_14_m3_ok sblks_14_m4_ok sblks_14_m5_ok sblks_14_m6_ok sblks_14_m7_ok
  have hs15 := evalSBlockShard_eq hQ Y_key hYkey cBlk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sblks_15_m0_ok sblks_15_m1_ok sblks_15_m2_ok sblks_15_m3_ok sblks_15_m4_ok sblks_15_m5_ok sblks_15_m6_ok sblks_15_m7_ok
  -- Step 3: Apply `sound_checkSKeyShard1500` on all 16 key-range shards!
  have hk0  := sound_checkSKeyShard1500 0     sIncTree_r0  cBlkTree Y_key sKeyRaw_r0  sKeyShard_r0_ok  sIncTree_r0_pad
  have hk1  := sound_checkSKeyShard1500 1500  sIncTree_r1  cBlkTree Y_key sKeyRaw_r1  sKeyShard_r1_ok  sIncTree_r1_pad
  have hk2  := sound_checkSKeyShard1500 3000  sIncTree_r2  cBlkTree Y_key sKeyRaw_r2  sKeyShard_r2_ok  sIncTree_r2_pad
  have hk3  := sound_checkSKeyShard1500 4500  sIncTree_r3  cBlkTree Y_key sKeyRaw_r3  sKeyShard_r3_ok  sIncTree_r3_pad
  have hk4  := sound_checkSKeyShard1500 6000  sIncTree_r4  cBlkTree Y_key sKeyRaw_r4  sKeyShard_r4_ok  sIncTree_r4_pad
  have hk5  := sound_checkSKeyShard1500 7500  sIncTree_r5  cBlkTree Y_key sKeyRaw_r5  sKeyShard_r5_ok  sIncTree_r5_pad
  have hk6  := sound_checkSKeyShard1500 9000  sIncTree_r6  cBlkTree Y_key sKeyRaw_r6  sKeyShard_r6_ok  sIncTree_r6_pad
  have hk7  := sound_checkSKeyShard1500 10500 sIncTree_r7  cBlkTree Y_key sKeyRaw_r7  sKeyShard_r7_ok  sIncTree_r7_pad
  have hk8  := sound_checkSKeyShard1500 12000 sIncTree_r8  cBlkTree Y_key sKeyRaw_r8  sKeyShard_r8_ok  sIncTree_r8_pad
  have hk9  := sound_checkSKeyShard1500 13500 sIncTree_r9  cBlkTree Y_key sKeyRaw_r9  sKeyShard_r9_ok  sIncTree_r9_pad
  have hk10 := sound_checkSKeyShard1500 15000 sIncTree_r10 cBlkTree Y_key sKeyRaw_r10 sKeyShard_r10_ok sIncTree_r10_pad
  have hk11 := sound_checkSKeyShard1500 16500 sIncTree_r11 cBlkTree Y_key sKeyRaw_r11 sKeyShard_r11_ok sIncTree_r11_pad
  have hk12 := sound_checkSKeyShard1500 18000 sIncTree_r12 cBlkTree Y_key sKeyRaw_r12 sKeyShard_r12_ok sIncTree_r12_pad
  have hk13 := sound_checkSKeyShard1500 19500 sIncTree_r13 cBlkTree Y_key sKeyRaw_r13 sKeyShard_r13_ok sIncTree_r13_pad
  have hk14 := sound_checkSKeyShard1500 21000 sIncTree_r14 cBlkTree Y_key sKeyRaw_r14 sKeyShard_r14_ok sIncTree_r14_pad
  have hk15 := sound_checkSKeyShard1500 22500 sIncTree_r15 cBlkTree Y_key sKeyRaw_r15 sKeyShard_r15_ok sIncTree_r15_pad
  -- Step 4: Match `sIncTree_r{r}.get4 [] (1500*r + d) = sIncAt (1500*r + d)` for `d < 1500`
  have hmatch : ∀ (r : ℕ) (t : Tree16 (List (ℕ × ℕ))),
      (∀ d < 1500, sIncAt (1500 * r + d) = t.get4 [] (1500 * r + d)) →
      ∑ d ∈ Finset.range 1500, (evalSInc cBlkTree (t.get4 [] (1500 * r + d)) : ℝ) * Y_key (1500 * r + d) =
      ∑ d ∈ Finset.range 1500, (evalSInc cBlkTree (sIncAt (1500 * r + d)) : ℝ) * Y_key (1500 * r + d) := by
    intro r t ht; apply Finset.sum_congr rfl; intro d hd; rw [ht d (Finset.mem_range.mp hd)]
  have h15_trim : ∑ d ∈ Finset.range 1500, (evalSInc cBlkTree (sIncTree_r15.get4 [] (22500 + d)) : ℝ) * Y_key (22500 + d) =
      ∑ d ∈ Finset.range 1290, (evalSInc cBlkTree (sIncAt (22500 + d)) : ℝ) * Y_key (22500 + d) := by
    rw [show (1500 : ℕ) = 1290 + 210 by rfl, Finset.sum_range_add]
    have hz : ∑ d ∈ Finset.range 210, (evalSInc cBlkTree (sIncTree_r15.get4 [] (22500 + (1290 + d))) : ℝ) * Y_key (22500 + (1290 + d)) = 0 := by
      apply Finset.sum_eq_zero; intro d hd
      rw [sIncTree_r15_tail (1290 + d) (by omega) (by rw [Finset.mem_range] at hd; omega)]; simp [evalSInc]
    rw [hz, add_zero]
    apply Finset.sum_congr rfl; intro d hd
    have hdiv : (22500 + d) / 1500 = 15 := by rw [Finset.mem_range] at hd; omega
    simp only [sIncAt, hdiv]
  have htot :
      ((allSBlocks).map (fun blk =>
        ((cBlkTree.get4 (0 : ℤ) blk.blkId : ℤ) : ℝ) *
          ((crossColored blk.k blk.m).map (fun p =>
            Y G Δ Q (blk.k + 2 * blk.m) (blk.g ||| p.1) (blk.r ||| p.2))).sum)).sum =
      evalKeyBlkPairs cBlk Y_key sKeyRaw_r0 + evalKeyBlkPairs cBlk Y_key sKeyRaw_r1 +
      evalKeyBlkPairs cBlk Y_key sKeyRaw_r2 + evalKeyBlkPairs cBlk Y_key sKeyRaw_r3 +
      evalKeyBlkPairs cBlk Y_key sKeyRaw_r4 + evalKeyBlkPairs cBlk Y_key sKeyRaw_r5 +
      evalKeyBlkPairs cBlk Y_key sKeyRaw_r6 + evalKeyBlkPairs cBlk Y_key sKeyRaw_r7 +
      evalKeyBlkPairs cBlk Y_key sKeyRaw_r8 + evalKeyBlkPairs cBlk Y_key sKeyRaw_r9 +
      evalKeyBlkPairs cBlk Y_key sKeyRaw_r10 + evalKeyBlkPairs cBlk Y_key sKeyRaw_r11 +
      evalKeyBlkPairs cBlk Y_key sKeyRaw_r12 + evalKeyBlkPairs cBlk Y_key sKeyRaw_r13 +
      evalKeyBlkPairs cBlk Y_key sKeyRaw_r14 + evalKeyBlkPairs cBlk Y_key sKeyRaw_r15 := by
    unfold allSBlocks
    simp only [List.map_append, List.sum_append]
    unfold sblks_0 sblks_1 sblks_2 sblks_3 sblks_4 sblks_5 sblks_6 sblks_7
      sblks_8 sblks_9 sblks_10 sblks_11 sblks_12 sblks_13 sblks_14 sblks_15
    rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15]
    let M : ℕ → ℕ → ℝ := fun s r => evalKeyBlkPairs cBlk Y_key (shardCell s r)
    have hR : (∑ r ∈ Finset.range 16, ∑ s ∈ Finset.range 16, M s r) =
        evalKeyBlkPairs cBlk Y_key sKeyRaw_r0 + evalKeyBlkPairs cBlk Y_key sKeyRaw_r1 +
        evalKeyBlkPairs cBlk Y_key sKeyRaw_r2 + evalKeyBlkPairs cBlk Y_key sKeyRaw_r3 +
        evalKeyBlkPairs cBlk Y_key sKeyRaw_r4 + evalKeyBlkPairs cBlk Y_key sKeyRaw_r5 +
        evalKeyBlkPairs cBlk Y_key sKeyRaw_r6 + evalKeyBlkPairs cBlk Y_key sKeyRaw_r7 +
        evalKeyBlkPairs cBlk Y_key sKeyRaw_r8 + evalKeyBlkPairs cBlk Y_key sKeyRaw_r9 +
        evalKeyBlkPairs cBlk Y_key sKeyRaw_r10 + evalKeyBlkPairs cBlk Y_key sKeyRaw_r11 +
        evalKeyBlkPairs cBlk Y_key sKeyRaw_r12 + evalKeyBlkPairs cBlk Y_key sKeyRaw_r13 +
        evalKeyBlkPairs cBlk Y_key sKeyRaw_r14 + evalKeyBlkPairs cBlk Y_key sKeyRaw_r15 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        sKeyRaw_r0, sKeyRaw_r1, sKeyRaw_r2, sKeyRaw_r3, sKeyRaw_r4, sKeyRaw_r5, sKeyRaw_r6, sKeyRaw_r7,
        sKeyRaw_r8, sKeyRaw_r9, sKeyRaw_r10, sKeyRaw_r11, sKeyRaw_r12, sKeyRaw_r13, sKeyRaw_r14, sKeyRaw_r15,
        evalKeyBlkPairs_append]
      rfl
    have hL_full : (∑ s ∈ Finset.range 16, ∑ r ∈ Finset.range 16, M s r) =
        (M 0 0 + M 0 1 + M 0 2 + M 0 3 + M 0 4 + M 0 5 + M 0 6 + M 0 7 + M 0 8 + M 0 9 + M 0 10 + M 0 11 + M 0 12 + M 0 13 + M 0 14 + M 0 15) +
        (M 1 0 + M 1 1 + M 1 2 + M 1 3 + M 1 4 + M 1 5 + M 1 6 + M 1 7 + M 1 8 + M 1 9 + M 1 10 + M 1 11 + M 1 12 + M 1 13 + M 1 14 + M 1 15) +
        (M 2 0 + M 2 1 + M 2 2 + M 2 3 + M 2 4 + M 2 5 + M 2 6 + M 2 7 + M 2 8 + M 2 9 + M 2 10 + M 2 11 + M 2 12 + M 2 13 + M 2 14 + M 2 15) +
        (M 3 0 + M 3 1 + M 3 2 + M 3 3 + M 3 4 + M 3 5 + M 3 6 + M 3 7 + M 3 8 + M 3 9 + M 3 10 + M 3 11 + M 3 12 + M 3 13 + M 3 14 + M 3 15) +
        (M 4 0 + M 4 1 + M 4 2 + M 4 3 + M 4 4 + M 4 5 + M 4 6 + M 4 7 + M 4 8 + M 4 9 + M 4 10 + M 4 11 + M 4 12 + M 4 13 + M 4 14 + M 4 15) +
        (M 5 0 + M 5 1 + M 5 2 + M 5 3 + M 5 4 + M 5 5 + M 5 6 + M 5 7 + M 5 8 + M 5 9 + M 5 10 + M 5 11 + M 5 12 + M 5 13 + M 5 14 + M 5 15) +
        (M 6 0 + M 6 1 + M 6 2 + M 6 3 + M 6 4 + M 6 5 + M 6 6 + M 6 7 + M 6 8 + M 6 9 + M 6 10 + M 6 11 + M 6 12 + M 6 13 + M 6 14 + M 6 15) +
        (M 7 0 + M 7 1 + M 7 2 + M 7 3 + M 7 4 + M 7 5 + M 7 6 + M 7 7 + M 7 8 + M 7 9 + M 7 10 + M 7 11 + M 7 12 + M 7 13 + M 7 14 + M 7 15) +
        (M 8 0 + M 8 1 + M 8 2 + M 8 3 + M 8 4 + M 8 5 + M 8 6 + M 8 7 + M 8 8 + M 8 9 + M 8 10 + M 8 11 + M 8 12 + M 8 13 + M 8 14 + M 8 15) +
        (M 9 0 + M 9 1 + M 9 2 + M 9 3 + M 9 4 + M 9 5 + M 9 6 + M 9 7 + M 9 8 + M 9 9 + M 9 10 + M 9 11 + M 9 12 + M 9 13 + M 9 14 + M 9 15) +
        (M 10 0 + M 10 1 + M 10 2 + M 10 3 + M 10 4 + M 10 5 + M 10 6 + M 10 7 + M 10 8 + M 10 9 + M 10 10 + M 10 11 + M 10 12 + M 10 13 + M 10 14 + M 10 15) +
        (M 11 0 + M 11 1 + M 11 2 + M 11 3 + M 11 4 + M 11 5 + M 11 6 + M 11 7 + M 11 8 + M 11 9 + M 11 10 + M 11 11 + M 11 12 + M 11 13 + M 11 14 + M 11 15) +
        (M 12 0 + M 12 1 + M 12 2 + M 12 3 + M 12 4 + M 12 5 + M 12 6 + M 12 7 + M 12 8 + M 12 9 + M 12 10 + M 12 11 + M 12 12 + M 12 13 + M 12 14 + M 12 15) +
        (M 13 0 + M 13 1 + M 13 2 + M 13 3 + M 13 4 + M 13 5 + M 13 6 + M 13 7 + M 13 8 + M 13 9 + M 13 10 + M 13 11 + M 13 12 + M 13 13 + M 13 14 + M 13 15) +
        (M 14 0 + M 14 1 + M 14 2 + M 14 3 + M 14 4 + M 14 5 + M 14 6 + M 14 7 + M 14 8 + M 14 9 + M 14 10 + M 14 11 + M 14 12 + M 14 13 + M 14 14 + M 14 15) +
        (M 15 0 + M 15 1 + M 15 2 + M 15 3 + M 15 4 + M 15 5 + M 15 6 + M 15 7 + M 15 8 + M 15 9 + M 15 10 + M 15 11 + M 15 12 + M 15 13 + M 15 14 + M 15 15) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [← hR, ← Finset.sum_comm, hL_full]
    rfl
  rw [htot, hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8, hk9, hk10, hk11, hk12, hk13, hk14, hk15,
    hmatch 0  sIncTree_r0  (fun d hd => by simp [sIncAt, show d / 1500 = 0 by omega]),
    hmatch 1  sIncTree_r1  (fun d hd => by simp [sIncAt, show (1500 + d) / 1500 = 1 by omega]),
    hmatch 2  sIncTree_r2  (fun d hd => by simp [sIncAt, show (3000 + d) / 1500 = 2 by omega]),
    hmatch 3  sIncTree_r3  (fun d hd => by simp [sIncAt, show (4500 + d) / 1500 = 3 by omega]),
    hmatch 4  sIncTree_r4  (fun d hd => by simp [sIncAt, show (6000 + d) / 1500 = 4 by omega]),
    hmatch 5  sIncTree_r5  (fun d hd => by simp [sIncAt, show (7500 + d) / 1500 = 5 by omega]),
    hmatch 6  sIncTree_r6  (fun d hd => by simp [sIncAt, show (9000 + d) / 1500 = 6 by omega]),
    hmatch 7  sIncTree_r7  (fun d hd => by simp [sIncAt, show (10500 + d) / 1500 = 7 by omega]),
    hmatch 8  sIncTree_r8  (fun d hd => by simp [sIncAt, show (12000 + d) / 1500 = 8 by omega]),
    hmatch 9  sIncTree_r9  (fun d hd => by simp [sIncAt, show (13500 + d) / 1500 = 9 by omega]),
    hmatch 10 sIncTree_r10 (fun d hd => by simp [sIncAt, show (15000 + d) / 1500 = 10 by omega]),
    hmatch 11 sIncTree_r11 (fun d hd => by simp [sIncAt, show (16500 + d) / 1500 = 11 by omega]),
    hmatch 12 sIncTree_r12 (fun d hd => by simp [sIncAt, show (18000 + d) / 1500 = 12 by omega]),
    hmatch 13 sIncTree_r13 (fun d hd => by simp [sIncAt, show (19500 + d) / 1500 = 13 by omega]),
    hmatch 14 sIncTree_r14 (fun d hd => by simp [sIncAt, show (21000 + d) / 1500 = 14 by omega]),
    h15_trim]
  -- Collapse the 16 `Finset.sum_range_add` blocks back into `Finset.range 23790`!
  let F : ℕ → ℝ := fun k => (evalSInc cBlkTree (sIncAt k) : ℝ) * Y_key k
  change (∑ d ∈ Finset.range 1500, F (0 + d)) + (∑ d ∈ Finset.range 1500, F (1500 + d)) +
    (∑ d ∈ Finset.range 1500, F (3000 + d)) + (∑ d ∈ Finset.range 1500, F (4500 + d)) +
    (∑ d ∈ Finset.range 1500, F (6000 + d)) + (∑ d ∈ Finset.range 1500, F (7500 + d)) +
    (∑ d ∈ Finset.range 1500, F (9000 + d)) + (∑ d ∈ Finset.range 1500, F (10500 + d)) +
    (∑ d ∈ Finset.range 1500, F (12000 + d)) + (∑ d ∈ Finset.range 1500, F (13500 + d)) +
    (∑ d ∈ Finset.range 1500, F (15000 + d)) + (∑ d ∈ Finset.range 1500, F (16500 + d)) +
    (∑ d ∈ Finset.range 1500, F (18000 + d)) + (∑ d ∈ Finset.range 1500, F (19500 + d)) +
    (∑ d ∈ Finset.range 1500, F (21000 + d)) + (∑ d ∈ Finset.range 1290, F (22500 + d)) =
    ∑ k ∈ Finset.range 23790, F k
  simp only [Nat.zero_add]
  symm
  rw [show (23790 : ℕ) = 22500 + 1290 by rfl, Finset.sum_range_add,
      show (22500 : ℕ) = 21000 + 1500 by rfl, Finset.sum_range_add,
      show (21000 : ℕ) = 19500 + 1500 by rfl, Finset.sum_range_add,
      show (19500 : ℕ) = 18000 + 1500 by rfl, Finset.sum_range_add,
      show (18000 : ℕ) = 16500 + 1500 by rfl, Finset.sum_range_add,
      show (16500 : ℕ) = 15000 + 1500 by rfl, Finset.sum_range_add,
      show (15000 : ℕ) = 13500 + 1500 by rfl, Finset.sum_range_add,
      show (13500 : ℕ) = 12000 + 1500 by rfl, Finset.sum_range_add,
      show (12000 : ℕ) = 10500 + 1500 by rfl, Finset.sum_range_add,
      show (10500 : ℕ) = 9000 + 1500 by rfl, Finset.sum_range_add,
      show (9000 : ℕ) = 7500 + 1500 by rfl, Finset.sum_range_add,
      show (7500 : ℕ) = 6000 + 1500 by rfl, Finset.sum_range_add,
      show (6000 : ℕ) = 4500 + 1500 by rfl, Finset.sum_range_add,
      show (4500 : ℕ) = 3000 + 1500 by rfl, Finset.sum_range_add,
      show (3000 : ℕ) = 1500 + 1500 by rfl, Finset.sum_range_add]

end ErdosNesetril

module

public import ErdosNesetril.ExactParentAuts
public import ErdosNesetril.ExactSTranspose
public import ErdosNesetril.ExactGeom_0
public import ErdosNesetril.ExactGeom_1
public import ErdosNesetril.ExactGeom_2
public import ErdosNesetril.ExactGeom_3
public import ErdosNesetril.ExactGeom_4
public import ErdosNesetril.ExactGeom_5
public import ErdosNesetril.ExactGeom_6
public import ErdosNesetril.ExactGeom_7
public import ErdosNesetril.ExactGeom_8
public import ErdosNesetril.ExactGeom_9
public import ErdosNesetril.ExactGeom_10
public import ErdosNesetril.ExactGeom_11
public import ErdosNesetril.ExactGeom_12
public import ErdosNesetril.ExactGeom_13
public import ErdosNesetril.ExactGeom_14
public import ErdosNesetril.ExactGeom_15
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

@[expose] public section

/-!
# Shared Exact `5/4` Shard Bridge (`ExactSharedBridge`)

Connects all shared verified tables (`ExactCatalog`, `ExactParentAuts`, `ExactSTranspose`,
and `ExactGeom_0..15`) into a single reusable master theorem `shared_section_from_shards`:
given any section's verified `(pw, D, LU, PSD, key-check)` shard lemmas, deduces
`((unit : ℝ) / (marginDenom : ℝ)) * deltaQ Δ Q ≤ evalPolyWeights G Δ Q pw`!
-/

namespace ErdosNesetril

/-! ### Part 1: Bit-Unpacking & Catalog Alignment (`keyPackTree`, `parentAutsTree`) -/

lemma unpack_keyPack {n g r a : ℕ} (hn : n < 8) (hg : g < 32768) (hr : r < 32768) :
    let info := n ||| (g <<< 3) ||| (r <<< 18) ||| (a <<< 33)
    (info &&& 7) = n ∧
    ((info >>> 3) &&& 32767) = g ∧
    ((info >>> 18) &&& 32767) = r ∧
    (info >>> 33) = a := by
  intro info
  have h7 : (7 : ℕ) = 2 ^ 3 - 1 := rfl
  have h32 : (32767 : ℕ) = 2 ^ 15 - 1 := rfl
  have hn' : n < 2 ^ 3 := hn
  have hg' : g < 2 ^ 15 := hg
  have hr' : r < 2 ^ 15 := hr
  have hnt : ∀ k ≥ 3, n.testBit k = false := fun k hk =>
    testBit_false_of_lt_pow (lt_of_lt_of_le hn' (Nat.pow_le_pow_right (by omega) hk))
  have hgt : ∀ k ≥ 15, g.testBit k = false := fun k hk =>
    testBit_false_of_lt_pow (lt_of_lt_of_le hg' (Nat.pow_le_pow_right (by omega) hk))
  have hrt : ∀ k ≥ 15, r.testBit k = false := fun k hk =>
    testBit_false_of_lt_pow (lt_of_lt_of_le hr' (Nat.pow_le_pow_right (by omega) hk))
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro k
    dsimp only [info]
    rw [h7, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    by_cases hk : k < 3
    · simp only [hk, decide_true, Bool.and_true, Nat.testBit_or, Nat.testBit_shiftLeft,
        show ¬ (3 ≤ k) by omega, show ¬ (18 ≤ k) by omega, show ¬ (33 ≤ k) by omega,
        decide_false, Bool.false_and, Bool.or_false]
    · simp only [hk, decide_false, Bool.and_false, hnt k (by omega)]
  · apply Nat.eq_of_testBit_eq; intro k
    dsimp only [info]
    rw [h32, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
    by_cases hk : k < 15
    · simp only [hk, decide_true, Bool.and_true, Nat.testBit_or, Nat.testBit_shiftLeft,
        hnt (3 + k) (by omega), show 3 ≤ 3 + k by omega, show ¬ (18 ≤ 3 + k) by omega,
        show ¬ (33 ≤ 3 + k) by omega, decide_true, decide_false,
        Bool.false_or, Bool.true_and, Bool.false_and, Bool.or_false,
        show 3 + k - 3 = k by omega]
    · simp only [hk, decide_false, Bool.and_false, hgt k (by omega)]
  · apply Nat.eq_of_testBit_eq; intro k
    dsimp only [info]
    rw [h32, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
    by_cases hk : k < 15
    · simp only [hk, decide_true, Bool.and_true, Nat.testBit_or, Nat.testBit_shiftLeft,
        hnt (18 + k) (by omega), show 3 ≤ 18 + k by omega, show 18 ≤ 18 + k by omega,
        show ¬ (33 ≤ 18 + k) by omega, decide_true, decide_false,
        Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false,
        show 18 + k - 3 = 15 + k by omega, hgt (15 + k) (by omega),
        show 18 + k - 18 = k by omega]
    · simp only [hk, decide_false, Bool.and_false, hrt k (by omega)]
  · apply Nat.eq_of_testBit_eq; intro k
    dsimp only [info]
    rw [Nat.testBit_shiftRight]
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft,
      hnt (33 + k) (by omega), show 3 ≤ 33 + k by omega, show 18 ≤ 33 + k by omega,
      show 33 ≤ 33 + k by omega, decide_true, Bool.true_and, Bool.false_or,
      show 33 + k - 3 = 30 + k by omega, hgt (30 + k) (by omega),
      show 33 + k - 18 = 15 + k by omega, hrt (15 + k) (by omega),
      show 33 + k - 33 = k by omega]

lemma catalogKeys_append (L1 L2 : List GraphRep) :
    catalogKeys (L1 ++ L2) = catalogKeys L1 ++ catalogKeys L2 := by
  simp [catalogKeys]

lemma checkCatalogAlign_append (n lo : ℕ) (L1 L2 : List GraphRep) :
    checkCatalogAlign n lo (L1 ++ L2) =
      (checkCatalogAlign n lo L1 && checkCatalogAlign n (lo + (catalogKeys L1).length) L2) := by
  induction L1 generalizing lo with
  | nil => simp [checkCatalogAlign, catalogKeys]
  | cons rep rest ih =>
    simp only [List.cons_append, checkCatalogAlign, catalogKeys, List.flatMap_cons,
      List.length_append, List.length_map, Bool.and_assoc]
    rw [ih (lo + rep.redKeys.length)]
    congr 2
    simp only [catalogKeys]
    rw [Nat.add_assoc]

lemma catalogKeys_2_len : (catalogKeys reps2).length = 1 := by decide +kernel
lemma catalogKeys_3_len : (catalogKeys reps3).length = 5 := by decide +kernel
lemma catalogKeys_4_len : (catalogKeys reps4).length = 47 := by decide +kernel
set_option maxRecDepth 200000 in
lemma catalogKeys_5_len : (catalogKeys reps5).length = 676 := by decide +kernel

lemma catalogKeys_6_len : (catalogKeys reps6).length = 23061 := by
  unfold reps6
  simp only [catalogKeys_append, List.length_append,
    catalogKeys_6_s0_len, catalogKeys_6_s1_len, catalogKeys_6_s2_len, catalogKeys_6_s3_len,
    catalogKeys_6_s4_len, catalogKeys_6_s5_len, catalogKeys_6_s6_len, catalogKeys_6_s7_len, Nat.reduceAdd]

lemma align_6_ok : checkCatalogAlign 6 729 reps6 = true := by
  unfold reps6
  simp only [checkCatalogAlign_append, catalogKeys_append, List.length_append,
    catalogKeys_6_s0_len, catalogKeys_6_s1_len, catalogKeys_6_s2_len, catalogKeys_6_s3_len,
    catalogKeys_6_s4_len, catalogKeys_6_s5_len, catalogKeys_6_s6_len, Nat.reduceAdd,
    align_6_s0_ok, align_6_s1_ok, align_6_s2_ok, align_6_s3_ok,
    align_6_s4_ok, align_6_s5_ok, align_6_s6_ok, align_6_s7_ok, Bool.and_true]

private lemma checkRepAutsAlign_get (n gRep : ℕ) (repAuts : List ℕ) :
    ∀ (lo : ℕ) (L : List (ℕ × ℕ)),
      checkRepAutsAlign n gRep repAuts lo L = true →
      ∀ (i : ℕ) (hi : i < L.length),
        let ra := L.get ⟨i, hi⟩
        keyPackTree.get4 0 (lo + i) = (n ||| (gRep <<< 3) ||| (ra.1 <<< 18) ||| (ra.2 <<< 33)) ∧
        (n ≤ 5 → parentAutsTree.get3 [] (lo + i) = repAuts.filter (fun p => relabelMaskFast n p ra.1 == ra.1)) := by
  intro lo L
  induction L generalizing lo with
  | nil => intro _ i hi; simp at hi
  | cons ra rest ih =>
    intro h i hi
    rcases ra with ⟨r, a⟩
    unfold checkRepAutsAlign at h
    dsimp only at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    cases i with
    | zero =>
      refine ⟨by simpa using h.1.1, fun hn5 => ?_⟩
      have h2 := h.1.2
      simp only [hn5, ↓reduceIte, beq_iff_eq] at h2
      simpa using h2
    | succ i' =>
      have hi' : i' < rest.length := by simpa using hi
      have hrec := ih (lo + 1) h.2 i' hi'
      simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec

private lemma sound_catalog_align_go {n : ℕ} (hn2 : 2 ≤ n) (hn6 : n ≤ 6)
    (graphMap : Tree16 ℕ) :
    ∀ (startRid lo : ℕ) (reps : List GraphRep),
      checkGraphRepSlice n (genPerms n) graphMap startRid reps = true →
      (∀ (i : ℕ) (hi : i < reps.length), ∀ ra ∈ (reps.get ⟨i, hi⟩).redKeys,
        ra.2 = autCount n (reps.get ⟨i, hi⟩).gRep ra.1) →
      checkCatalogAlign n lo reps = true →
      ∀ (idx : Fin (catalogKeys reps).length),
        let k := lo + idx.1
        let g := ((catalogKeys reps).get idx).1
        let r := ((catalogKeys reps).get idx).2
        let info := keyPackTree.get4 0 k
        (info &&& 7) = n ∧
        ((info >>> 3) &&& 32767) = g ∧
        ((info >>> 18) &&& 32767) = r ∧
        (info >>> 33) = autCount n g r ∧
        0 < (info >>> 33) ∧
        (n ≤ 5 → parentAutsTree.get3 [] k =
          (genPerms n).filter (fun p => relabelMaskFast n p g == g && relabelMaskFast n p r == r)) := by
  intro startRid lo reps
  induction reps generalizing startRid lo with
  | nil => intro _ _ _ idx; exact absurd idx.2 (by simp [catalogKeys])
  | cons rep rest ih =>
    intro hreps haut halign idx
    unfold checkGraphRepSlice at hreps
    unfold checkCatalogAlign at halign
    simp only [Bool.and_eq_true] at hreps halign
    have hrep_ck := hreps.1
    unfold checkGraphRep at hrep_ck
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hrep_ck
    have hglt_sz : rep.gRep < 1 <<< sizeAt n := hrep_ck.1.1.1.1.1.1.2
    have hsz15 : sizeAt n ≤ 15 := by unfold sizeAt; interval_cases n <;> decide
    have hglt : rep.gRep < 32768 := by
      have h1 : 1 <<< sizeAt n ≤ 32768 := by
        rw [Nat.shiftLeft_eq, one_mul]
        exact Nat.pow_le_pow_right (by omega) hsz15
      omega
    have hauts_eq : rep.auts = (genPerms n).filter (fun p => relabelMaskFast n p rep.gRep == rep.gRep) :=
      ((checkPermsRep_iff n rep.gRep (startRid + 1) graphMap (genPerms n) rep.auts).mp hrep_ck.1.1.1.2).2
    have hcat_eq : catalogKeys (rep :: rest) = rep.redKeys.map (fun ra => (rep.gRep, ra.1)) ++ catalogKeys rest := by
      simp [catalogKeys]
    by_cases hlt : idx.1 < rep.redKeys.length
    · have hget_eq : (catalogKeys (rep :: rest)).get idx = (rep.gRep, (rep.redKeys.get ⟨idx.1, hlt⟩).1) := by
        simp only [List.get_eq_getElem]
        have h1 : (catalogKeys (rep :: rest))[idx.1] = (rep.redKeys.map (fun ra => (rep.gRep, ra.1)) ++ catalogKeys rest)[idx.1]'(by rw [← hcat_eq]; exact idx.2) := by
          congr 1
        rw [h1, List.getElem_append_left (by simp [hlt]), List.getElem_map]
      have hra_mem : rep.redKeys.get ⟨idx.1, hlt⟩ ∈ rep.redKeys := List.get_mem _ _
      have hred_ck := hrep_ck.1.2 _ hra_mem
      unfold checkRedKey at hred_ck
      dsimp only at hred_ck
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hred_ck
      rcases hred_ck with ⟨⟨⟨⟨_, hsub⟩, _⟩, ha_pos⟩, _⟩
      have hrlt : (rep.redKeys.get ⟨idx.1, hlt⟩).1 < 32768 := lt_of_lt_of_le (isSubmask_lt hsub hglt_sz) (by
        rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_le_pow_right (by omega) hsz15)
      have ha_eq : (rep.redKeys.get ⟨idx.1, hlt⟩).2 = autCount n rep.gRep (rep.redKeys.get ⟨idx.1, hlt⟩).1 :=
        haut 0 (by simp) _ hra_mem
      rcases checkRepAutsAlign_get n rep.gRep rep.auts lo rep.redKeys halign.1 idx.1 hlt with ⟨hinfo, hpaut⟩
      rcases unpack_keyPack (by omega : n < 8) hglt hrlt (a := (rep.redKeys.get ⟨idx.1, hlt⟩).2) with ⟨u1, u2, u3, u4⟩
      dsimp only
      rw [hget_eq, hinfo]
      refine ⟨u1, u2, u3, by rw [u4, ha_eq], by rw [u4]; exact ha_pos, fun hn5 => ?_⟩
      rw [hpaut hn5, hauts_eq, List.filter_filter]
      congr 1; funext p; exact Bool.and_comm _ _
    · have hlen_tail : idx.1 - rep.redKeys.length < (catalogKeys rest).length := by
        have h2 : idx.1 < (rep.redKeys.map (fun ra => (rep.gRep, ra.1)) ++ catalogKeys rest).length :=
          lt_of_lt_of_eq idx.2 (congrArg List.length hcat_eq)
        rw [List.length_append, List.length_map] at h2
        omega
      let idx' : Fin (catalogKeys rest).length := ⟨idx.1 - rep.redKeys.length, hlen_tail⟩
      have hget_eq : (catalogKeys (rep :: rest)).get idx = (catalogKeys rest).get idx' := by
        simp only [List.get_eq_getElem]
        have h1 : (catalogKeys (rep :: rest))[idx.1] = (rep.redKeys.map (fun ra => (rep.gRep, ra.1)) ++ catalogKeys rest)[idx.1]'(by rw [← hcat_eq]; exact idx.2) := by
          congr 1
        rw [h1, List.getElem_append_right (by simp; omega)]
        simp [idx']
      have hrec := ih (startRid + 1) (lo + rep.redKeys.length) hreps.2
        (fun i hi ra hra => haut (i + 1) (by simpa using hi) ra hra) halign.2 idx'
      have hk_eq : lo + rep.redKeys.length + idx'.1 = lo + idx.1 := by dsimp [idx']; omega
      dsimp only at hrec ⊢
      rw [hget_eq, ← hk_eq]
      exact hrec

lemma align_pack_2 : ∀ idx : Fin (catalogKeys reps2).length,
    let k := 0 + idx.1; let g := ((catalogKeys reps2).get idx).1; let r := ((catalogKeys reps2).get idx).2
    let info := keyPackTree.get4 0 k
    (info &&& 7) = 2 ∧ ((info >>> 3) &&& 32767) = g ∧ ((info >>> 18) &&& 32767) = r ∧
    (info >>> 33) = autCount 2 g r ∧ 0 < (info >>> 33) ∧
    parentAutsTree.get3 [] k = (genPerms 2).filter (fun p => relabelMaskFast 2 p g == g && relabelMaskFast 2 p r == r) := by
  intro idx
  have h := sound_catalog_align_go (n := 2) (by omega) (by omega) graphMap2 0 0 reps2
    (perms2_eq ▸ reps2_ok) catalog_partition_2.2.2.2.2 align_2_ok idx
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2 (by omega)⟩

lemma align_pack_3 : ∀ idx : Fin (catalogKeys reps3).length,
    let k := 1 + idx.1; let g := ((catalogKeys reps3).get idx).1; let r := ((catalogKeys reps3).get idx).2
    let info := keyPackTree.get4 0 k
    (info &&& 7) = 3 ∧ ((info >>> 3) &&& 32767) = g ∧ ((info >>> 18) &&& 32767) = r ∧
    (info >>> 33) = autCount 3 g r ∧ 0 < (info >>> 33) ∧
    parentAutsTree.get3 [] k = (genPerms 3).filter (fun p => relabelMaskFast 3 p g == g && relabelMaskFast 3 p r == r) := by
  intro idx
  have h := sound_catalog_align_go (n := 3) (by omega) (by omega) graphMap3 0 1 reps3
    (perms3_eq ▸ reps3_ok) catalog_partition_3.2.2.2.2 align_3_ok idx
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2 (by omega)⟩

lemma align_pack_4 : ∀ idx : Fin (catalogKeys reps4).length,
    let k := 6 + idx.1; let g := ((catalogKeys reps4).get idx).1; let r := ((catalogKeys reps4).get idx).2
    let info := keyPackTree.get4 0 k
    (info &&& 7) = 4 ∧ ((info >>> 3) &&& 32767) = g ∧ ((info >>> 18) &&& 32767) = r ∧
    (info >>> 33) = autCount 4 g r ∧ 0 < (info >>> 33) ∧
    parentAutsTree.get3 [] k = (genPerms 4).filter (fun p => relabelMaskFast 4 p g == g && relabelMaskFast 4 p r == r) := by
  intro idx
  have h := sound_catalog_align_go (n := 4) (by omega) (by omega) graphMap4 0 6 reps4
    (perms4_eq ▸ reps4_ok) catalog_partition_4.2.2.2.2 align_4_ok idx
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2 (by omega)⟩

lemma align_pack_5 : ∀ idx : Fin (catalogKeys reps5).length,
    let k := 53 + idx.1; let g := ((catalogKeys reps5).get idx).1; let r := ((catalogKeys reps5).get idx).2
    let info := keyPackTree.get4 0 k
    (info &&& 7) = 5 ∧ ((info >>> 3) &&& 32767) = g ∧ ((info >>> 18) &&& 32767) = r ∧
    (info >>> 33) = autCount 5 g r ∧ 0 < (info >>> 33) ∧
    parentAutsTree.get3 [] k = (genPerms 5).filter (fun p => relabelMaskFast 5 p g == g && relabelMaskFast 5 p r == r) := by
  intro idx
  have h := sound_catalog_align_go (n := 5) (by omega) (by omega) graphMap5 0 53 reps5
    (perms5_eq ▸ reps5_ok) catalog_partition_5.2.2.2.2 align_5_ok idx
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2 (by omega)⟩

lemma align_pack_6 : ∀ idx : Fin (catalogKeys reps6).length,
    let k := 729 + idx.1; let g := ((catalogKeys reps6).get idx).1; let r := ((catalogKeys reps6).get idx).2
    let info := keyPackTree.get4 0 k
    (info &&& 7) = 6 ∧ ((info >>> 3) &&& 32767) = g ∧ ((info >>> 18) &&& 32767) = r ∧
    (info >>> 33) = autCount 6 g r ∧ 0 < (info >>> 33) := by
  intro idx
  have h := sound_catalog_align_go (n := 6) (by omega) (by omega) graphMap6 0 729 reps6
    (perms6_eq ▸ reps6_ok) catalog_partition_6.2.2.2.2 align_6_ok idx
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

lemma keyPack_aut_pos : ∀ k < 23790, 0 < (keyPackTree.get4 0 k >>> 33) := by
  intro k hk
  by_cases h0 : k < 1
  · have := (align_pack_2 ⟨k, by rw [catalogKeys_2_len]; omega⟩).2.2.2.2.1; simpa using this
  by_cases h1 : k < 6
  · have := (align_pack_3 ⟨k - 1, by rw [catalogKeys_3_len]; omega⟩).2.2.2.2.1
    simpa [show 1 + (k - 1) = k by omega] using this
  by_cases h2 : k < 53
  · have := (align_pack_4 ⟨k - 6, by rw [catalogKeys_4_len]; omega⟩).2.2.2.2.1
    simpa [show 6 + (k - 6) = k by omega] using this
  by_cases h3 : k < 729
  · have := (align_pack_5 ⟨k - 53, by rw [catalogKeys_5_len]; omega⟩).2.2.2.2.1
    simpa [show 53 + (k - 53) = k by omega] using this
  · have := (align_pack_6 ⟨k - 729, by rw [catalogKeys_6_len]; omega⟩).2.2.2.2
    simpa [show 729 + (k - 729) = k by omega] using this

lemma keyPack_n_range_2 : ∀ kp < 729, (keyPackTree.get4 0 kp &&& 7) = 2 → 0 ≤ kp ∧ kp < 0 + (catalogKeys reps2).length := by
  rw [catalogKeys_2_len]
  intro kp hkp hn
  by_cases h0 : kp < 1
  · omega
  by_cases h1 : kp < 6
  · have := (align_pack_3 ⟨kp - 1, by rw [catalogKeys_3_len]; omega⟩).1
    rw [show 1 + (kp - 1) = kp by omega] at this; omega
  by_cases h2 : kp < 53
  · have := (align_pack_4 ⟨kp - 6, by rw [catalogKeys_4_len]; omega⟩).1
    rw [show 6 + (kp - 6) = kp by omega] at this; omega
  · have := (align_pack_5 ⟨kp - 53, by rw [catalogKeys_5_len]; omega⟩).1
    rw [show 53 + (kp - 53) = kp by omega] at this; omega

lemma keyPack_n_range_3 : ∀ kp < 729, (keyPackTree.get4 0 kp &&& 7) = 3 → 1 ≤ kp ∧ kp < 1 + (catalogKeys reps3).length := by
  rw [catalogKeys_3_len]
  intro kp hkp hn
  by_cases h0 : kp < 1
  · have := (align_pack_2 ⟨kp, by rw [catalogKeys_2_len]; omega⟩).1; simp at this; omega
  by_cases h1 : kp < 6
  · omega
  by_cases h2 : kp < 53
  · have := (align_pack_4 ⟨kp - 6, by rw [catalogKeys_4_len]; omega⟩).1
    rw [show 6 + (kp - 6) = kp by omega] at this; omega
  · have := (align_pack_5 ⟨kp - 53, by rw [catalogKeys_5_len]; omega⟩).1
    rw [show 53 + (kp - 53) = kp by omega] at this; omega

lemma keyPack_n_range_4 : ∀ kp < 729, (keyPackTree.get4 0 kp &&& 7) = 4 → 6 ≤ kp ∧ kp < 6 + (catalogKeys reps4).length := by
  rw [catalogKeys_4_len]
  intro kp hkp hn
  by_cases h0 : kp < 1
  · have := (align_pack_2 ⟨kp, by rw [catalogKeys_2_len]; omega⟩).1; simp at this; omega
  by_cases h1 : kp < 6
  · have := (align_pack_3 ⟨kp - 1, by rw [catalogKeys_3_len]; omega⟩).1
    rw [show 1 + (kp - 1) = kp by omega] at this; omega
  by_cases h2 : kp < 53
  · omega
  · have := (align_pack_5 ⟨kp - 53, by rw [catalogKeys_5_len]; omega⟩).1
    rw [show 53 + (kp - 53) = kp by omega] at this; omega

lemma keyPack_n_range_5 : ∀ kp < 729, (keyPackTree.get4 0 kp &&& 7) = 5 → 53 ≤ kp ∧ kp < 53 + (catalogKeys reps5).length := by
  rw [catalogKeys_5_len]
  intro kp hkp hn
  by_cases h0 : kp < 1
  · have := (align_pack_2 ⟨kp, by rw [catalogKeys_2_len]; omega⟩).1; simp at this; omega
  by_cases h1 : kp < 6
  · have := (align_pack_3 ⟨kp - 1, by rw [catalogKeys_3_len]; omega⟩).1
    rw [show 1 + (kp - 1) = kp by omega] at this; omega
  by_cases h2 : kp < 53
  · have := (align_pack_4 ⟨kp - 6, by rw [catalogKeys_4_len]; omega⟩).1
    rw [show 6 + (kp - 6) = kp by omega] at this; omega
  · omega

lemma def_keys_ok :
    (keyPackTree.get4 0 1 &&& 7 = 3 ∧ ((keyPackTree.get4 0 1 >>> 3) &&& 32767) = 3 ∧ ((keyPackTree.get4 0 1 >>> 18) &&& 32767) = 2) ∧
    (keyPackTree.get4 0 3 &&& 7 = 3 ∧ ((keyPackTree.get4 0 3 >>> 3) &&& 32767) = 7 ∧ ((keyPackTree.get4 0 3 >>> 18) &&& 32767) = 4) ∧
    (keyPackTree.get4 0 4 &&& 7 = 3 ∧ ((keyPackTree.get4 0 4 >>> 3) &&& 32767) = 7 ∧ ((keyPackTree.get4 0 4 >>> 18) &&& 32767) = 6) ∧
    (keyPackTree.get4 0 5 &&& 7 = 3 ∧ ((keyPackTree.get4 0 5 >>> 3) &&& 32767) = 7 ∧ ((keyPackTree.get4 0 5 >>> 18) &&& 32767) = 7) := by
  decide +kernel

/-! ### Part 2: `checkDSymEntry` Soundness for `degree_sum_zero_order` -/

private lemma list_sum_eq_sum_fin_getD (ws : List ℤ) :
    ws.sum = ∑ v : Fin ws.length, ws.getD v.1 0 := by
  induction ws with
  | nil => simp
  | cons a rest ih =>
    simp only [List.sum_cons, List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
      List.getD_cons_zero, List.getD_cons_succ, ih]

private lemma foldl_add_eq_sum_map (L : List ℕ) (f : ℕ → ℤ) (init : ℤ) :
    L.foldl (fun acc p => acc + f p) init = init + (L.map f).sum := by
  induction L generalizing init with
  | nil => simp
  | cons p rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

lemma sound_checkDSymEntry {n kp g r : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5)
    (wDSumTree wDSymTree : Tree16 ℤ) (wDRaw : Tree16 (List ℤ))
    (hauts : parentAutsTree.get3 [] kp =
      (genPerms n).filter (fun p => relabelMaskFast n p g == g && relabelMaskFast n p r == r))
    (hchk : checkDSymEntry wDSumTree wDSymTree kp n (parentAutsTree.get3 [] kp) (wDRaw.get3 [] kp) = true) :
    let wD : ℕ → ℕ → ℤ := fun kp' v => (wDRaw.get3 [] kp').getD v 0
    wDSumTree.get3 0 kp = (∑ v : Fin n, wD kp v.1) ∧
    ∀ v : Fin n,
      wDSymTree.get3 0 (kp * 5 + v.1) =
        ∑ α ∈ Finset.univ.filter (fun α : Equiv.Perm (Fin n) =>
          actMask (by omega : n ≤ 6) α g = g ∧ actMask (by omega : n ≤ 6) α r = r),
          wD kp (α v).1 := by
  intro wD
  unfold checkDSymEntry at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨hlen, hsum⟩, hsym⟩
  constructor
  · rw [hsum, list_sum_eq_sum_fin_getD]
    exact Fintype.sum_equiv (finCongr hlen) _ _ fun _ => rfl
  · intro v
    have hv := hsym v.1 v.2
    rw [hv, foldl_add_eq_sum_map, zero_add, hauts]
    have hspec := genPerms_spec hn2 (by omega : n ≤ 6)
    have hnd : ((genPerms n).filter (fun p => relabelMaskFast n p g == g && relabelMaskFast n p r == r)).Nodup :=
      hspec.1.filter _
    rw [← List.sum_toFinset _ hnd]
    refine Finset.sum_bij
      (fun p hp => permEquiv n p (hspec.2.2 p (List.mem_filter.mp (List.mem_toFinset.mp hp)).1).1)
      ?_ ?_ ?_ ?_
    · intro p hp
      rw [List.mem_toFinset, List.mem_filter] at hp
      have hvalid := (hspec.2.2 p hp.1).1
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      rw [relabelMaskFast_eq hn2 (by omega) hvalid, relabelMask_eq_actMask (by omega) hvalid,
          relabelMaskFast_eq hn2 (by omega) hvalid, relabelMask_eq_actMask (by omega) hvalid] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1, hp.2.2⟩
    · intro p1 hp1 p2 hp2 heq
      rw [List.mem_toFinset, List.mem_filter] at hp1 hp2
      exact permEquiv_inj_packed (by omega) (hspec.2.2 p1 hp1.1).1 (hspec.2.2 p2 hp2.1).1
        (hspec.2.2 p1 hp1.1).2 (hspec.2.2 p2 hp2.1).2 heq
    · intro α hα
      rw [Finset.mem_filter] at hα
      obtain ⟨⟨p, hp⟩, hpeq⟩ := (genPermsEquiv hn2 (by omega : n ≤ 6)).surjective α
      have hpm : p ∈ genPerms n := List.mem_toFinset.mp hp
      have hv1 := (hspec.2.2 p hpm).1
      have hαeq : permEquiv n p hv1 = α := hpeq
      refine ⟨p, ?_, hαeq⟩
      rw [List.mem_toFinset, List.mem_filter]
      refine ⟨hpm, ?_⟩
      simp only [Bool.and_eq_true, beq_iff_eq]
      rw [relabelMaskFast_eq hn2 (by omega) hv1, relabelMask_eq_actMask (by omega) hv1,
          relabelMaskFast_eq hn2 (by omega) hv1, relabelMask_eq_actMask (by omega) hv1, hαeq]
      exact hα.2
    · intro p hp; rfl

/-! ### Part 3: Unified `keyGeomAt` Indexing & Exact Key-ID Alignment (`geomShard_0..15`) -/

def defaultKeyGeom : KeyGeom := KeyGeom.mk 0 2 1 1 2 2 0 0 [] [] []

def keyGeomAt (k : ℕ) : KeyGeom :=
  match k / 1500 with
  | 0  => geomShard_0.getD (k % 1500) defaultKeyGeom
  | 1  => geomShard_1.getD (k % 1500) defaultKeyGeom
  | 2  => geomShard_2.getD (k % 1500) defaultKeyGeom
  | 3  => geomShard_3.getD (k % 1500) defaultKeyGeom
  | 4  => geomShard_4.getD (k % 1500) defaultKeyGeom
  | 5  => geomShard_5.getD (k % 1500) defaultKeyGeom
  | 6  => geomShard_6.getD (k % 1500) defaultKeyGeom
  | 7  => geomShard_7.getD (k % 1500) defaultKeyGeom
  | 8  => geomShard_8.getD (k % 1500) defaultKeyGeom
  | 9  => geomShard_9.getD (k % 1500) defaultKeyGeom
  | 10 => geomShard_10.getD (k % 1500) defaultKeyGeom
  | 11 => geomShard_11.getD (k % 1500) defaultKeyGeom
  | 12 => geomShard_12.getD (k % 1500) defaultKeyGeom
  | 13 => geomShard_13.getD (k % 1500) defaultKeyGeom
  | 14 => geomShard_14.getD (k % 1500) defaultKeyGeom
  | 15 => geomShard_15.getD (k % 1500) defaultKeyGeom
  | _  => defaultKeyGeom

def checkGeomIds : ℕ → List KeyGeom → Bool
  | _, [] => true
  | idx, kg :: rest => (kg.k == idx) && checkGeomIds (idx + 1) rest

lemma checkGeomIds_getD (start : ℕ) (L : List KeyGeom) (h : checkGeomIds start L = true) :
    ∀ i < L.length, (L.getD i defaultKeyGeom).k = start + i := by
  induction L generalizing start with
  | nil => intro i hi; simp at hi
  | cons kg rest ih =>
    unfold checkGeomIds at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    intro i hi
    cases i with
    | zero => simpa using h.1
    | succ i' =>
      have hi' : i' < rest.length := by simpa using hi
      have hrec := ih (start + 1) h.2 i' hi'
      simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec

private lemma checkGeomIds_append (start : ℕ) (L₁ L₂ : List KeyGeom) :
    checkGeomIds start (L₁ ++ L₂) = (checkGeomIds start L₁ && checkGeomIds (start + L₁.length) L₂) := by
  induction L₁ generalizing start with
  | nil => simp [checkGeomIds]
  | cons kg rest ih =>
    simp only [List.cons_append, checkGeomIds, List.length_cons, Bool.and_assoc]
    rw [ih (start + 1), Nat.add_assoc, Nat.add_comm 1 rest.length]

set_option maxRecDepth 200000 in
lemma geomIds_0_ok : checkGeomIds 0 geomShard_0 = true := by
  simp only [geomShard_0, checkGeomIds_append, List.length_append, geomShard_0_c0_len, geomShard_0_c1_len, geomShard_0_c2_len, geomShard_0_c3_len, geomShard_0_c4_len, geomShard_0_c5_len, geomShard_0_c6_len, geomShard_0_c7_len, geomShard_0_c8_len, geomShard_0_c9_len, geomShard_0_c10_len, geomShard_0_c11_len, geomShard_0_c12_len, geomShard_0_c13_len, Nat.reduceAdd]
  decide +kernel
set_option maxRecDepth 200000 in
lemma geomIds_1_ok : checkGeomIds 1500 geomShard_1 = true := by
  simp only [geomShard_1, checkGeomIds_append, List.length_append, geomShard_1_c0_len, geomShard_1_c1_len, geomShard_1_c2_len, geomShard_1_c3_len, geomShard_1_c4_len, geomShard_1_c5_len, geomShard_1_c6_len, geomShard_1_c7_len, geomShard_1_c8_len, geomShard_1_c9_len, geomShard_1_c10_len, geomShard_1_c11_len, geomShard_1_c12_len, geomShard_1_c13_len, Nat.reduceAdd]
  decide +kernel
set_option maxRecDepth 200000 in
lemma geomIds_2_ok : checkGeomIds 3000 geomShard_2 = true := by
  simp only [geomShard_2, checkGeomIds_append, List.length_append, geomShard_2_c0_len, geomShard_2_c1_len, geomShard_2_c2_len, geomShard_2_c3_len, geomShard_2_c4_len, geomShard_2_c5_len, geomShard_2_c6_len, geomShard_2_c7_len, geomShard_2_c8_len, geomShard_2_c9_len, geomShard_2_c10_len, geomShard_2_c11_len, geomShard_2_c12_len, geomShard_2_c13_len, Nat.reduceAdd]
  decide +kernel
set_option maxRecDepth 200000 in
lemma geomIds_3_ok : checkGeomIds 4500 geomShard_3 = true := by
  simp only [geomShard_3, checkGeomIds_append, List.length_append, geomShard_3_c0_len, geomShard_3_c1_len, geomShard_3_c2_len, geomShard_3_c3_len, geomShard_3_c4_len, geomShard_3_c5_len, geomShard_3_c6_len, geomShard_3_c7_len, geomShard_3_c8_len, geomShard_3_c9_len, geomShard_3_c10_len, geomShard_3_c11_len, geomShard_3_c12_len, geomShard_3_c13_len, Nat.reduceAdd]
  decide +kernel
set_option maxRecDepth 200000 in
lemma geomIds_4_ok : checkGeomIds 6000 geomShard_4 = true := by
  simp only [geomShard_4, checkGeomIds_append, List.length_append, geomShard_4_c0_len, geomShard_4_c1_len, geomShard_4_c2_len, geomShard_4_c3_len, geomShard_4_c4_len, geomShard_4_c5_len, geomShard_4_c6_len, geomShard_4_c7_len, geomShard_4_c8_len, geomShard_4_c9_len, geomShard_4_c10_len, geomShard_4_c11_len, geomShard_4_c12_len, geomShard_4_c13_len, Nat.reduceAdd]
  decide +kernel
set_option maxRecDepth 200000 in
lemma geomIds_5_ok : checkGeomIds 7500 geomShard_5 = true := by
  simp only [geomShard_5, checkGeomIds_append, List.length_append, geomShard_5_c0_len, geomShard_5_c1_len, geomShard_5_c2_len, geomShard_5_c3_len, geomShard_5_c4_len, geomShard_5_c5_len, geomShard_5_c6_len, geomShard_5_c7_len, geomShard_5_c8_len, geomShard_5_c9_len, geomShard_5_c10_len, geomShard_5_c11_len, geomShard_5_c12_len, geomShard_5_c13_len, Nat.reduceAdd]
  decide +kernel
set_option maxRecDepth 200000 in
lemma geomIds_6_ok : checkGeomIds 9000 geomShard_6 = true := by
  simp only [geomShard_6, checkGeomIds_append, List.length_append, geomShard_6_c0_len, geomShard_6_c1_len, geomShard_6_c2_len, geomShard_6_c3_len, geomShard_6_c4_len, geomShard_6_c5_len, geomShard_6_c6_len, geomShard_6_c7_len, geomShard_6_c8_len, geomShard_6_c9_len, geomShard_6_c10_len, geomShard_6_c11_len, geomShard_6_c12_len, geomShard_6_c13_len, Nat.reduceAdd]
  decide +kernel
set_option maxRecDepth 200000 in
lemma geomIds_7_ok : checkGeomIds 10500 geomShard_7 = true := by
  simp only [geomShard_7, checkGeomIds_append, List.length_append, geomShard_7_c0_len, geomShard_7_c1_len, geomShard_7_c2_len, geomShard_7_c3_len, geomShard_7_c4_len, geomShard_7_c5_len, geomShard_7_c6_len, geomShard_7_c7_len, geomShard_7_c8_len, geomShard_7_c9_len, geomShard_7_c10_len, geomShard_7_c11_len, geomShard_7_c12_len, geomShard_7_c13_len, Nat.reduceAdd]
  decide +kernel
set_option maxRecDepth 200000 in
lemma geomIds_8_ok : checkGeomIds 12000 geomShard_8 = true := by
  simp only [geomShard_8, checkGeomIds_append, List.length_append, geomShard_8_c0_len, geomShard_8_c1_len, geomShard_8_c2_len, geomShard_8_c3_len, geomShard_8_c4_len, geomShard_8_c5_len, geomShard_8_c6_len, geomShard_8_c7_len, geomShard_8_c8_len, geomShard_8_c9_len, geomShard_8_c10_len, geomShard_8_c11_len, geomShard_8_c12_len, geomShard_8_c13_len, Nat.reduceAdd]
  decide +kernel
set_option maxRecDepth 200000 in
lemma geomIds_9_ok : checkGeomIds 13500 geomShard_9 = true := by
  simp only [geomShard_9, checkGeomIds_append, List.length_append, geomShard_9_c0_len, geomShard_9_c1_len, geomShard_9_c2_len, geomShard_9_c3_len, geomShard_9_c4_len, geomShard_9_c5_len, geomShard_9_c6_len, geomShard_9_c7_len, geomShard_9_c8_len, geomShard_9_c9_len, geomShard_9_c10_len, geomShard_9_c11_len, geomShard_9_c12_len, geomShard_9_c13_len, Nat.reduceAdd]
  decide +kernel
set_option maxRecDepth 200000 in
lemma geomIds_10_ok : checkGeomIds 15000 geomShard_10 = true := by
  simp only [geomShard_10, checkGeomIds_append, List.length_append, geomShard_10_c0_len, geomShard_10_c1_len, geomShard_10_c2_len, geomShard_10_c3_len, geomShard_10_c4_len, geomShard_10_c5_len, geomShard_10_c6_len, geomShard_10_c7_len, geomShard_10_c8_len, geomShard_10_c9_len, geomShard_10_c10_len, geomShard_10_c11_len, geomShard_10_c12_len, geomShard_10_c13_len, Nat.reduceAdd]
  decide +kernel
set_option maxRecDepth 200000 in
lemma geomIds_11_ok : checkGeomIds 16500 geomShard_11 = true := by
  simp only [geomShard_11, checkGeomIds_append, List.length_append, geomShard_11_c0_len, geomShard_11_c1_len, geomShard_11_c2_len, geomShard_11_c3_len, geomShard_11_c4_len, geomShard_11_c5_len, geomShard_11_c6_len, geomShard_11_c7_len, geomShard_11_c8_len, geomShard_11_c9_len, geomShard_11_c10_len, geomShard_11_c11_len, geomShard_11_c12_len, geomShard_11_c13_len, Nat.reduceAdd]
  decide +kernel
set_option maxRecDepth 200000 in
lemma geomIds_12_ok : checkGeomIds 18000 geomShard_12 = true := by
  simp only [geomShard_12, checkGeomIds_append, List.length_append, geomShard_12_c0_len, geomShard_12_c1_len, geomShard_12_c2_len, geomShard_12_c3_len, geomShard_12_c4_len, geomShard_12_c5_len, geomShard_12_c6_len, geomShard_12_c7_len, geomShard_12_c8_len, geomShard_12_c9_len, geomShard_12_c10_len, geomShard_12_c11_len, geomShard_12_c12_len, geomShard_12_c13_len, Nat.reduceAdd]
  decide +kernel
set_option maxRecDepth 200000 in
lemma geomIds_13_ok : checkGeomIds 19500 geomShard_13 = true := by
  simp only [geomShard_13, checkGeomIds_append, List.length_append, geomShard_13_c0_len, geomShard_13_c1_len, geomShard_13_c2_len, geomShard_13_c3_len, geomShard_13_c4_len, geomShard_13_c5_len, geomShard_13_c6_len, geomShard_13_c7_len, geomShard_13_c8_len, geomShard_13_c9_len, geomShard_13_c10_len, geomShard_13_c11_len, geomShard_13_c12_len, geomShard_13_c13_len, Nat.reduceAdd]
  decide +kernel
set_option maxRecDepth 200000 in
lemma geomIds_14_ok : checkGeomIds 21000 geomShard_14 = true := by
  simp only [geomShard_14, checkGeomIds_append, List.length_append, geomShard_14_c0_len, geomShard_14_c1_len, geomShard_14_c2_len, geomShard_14_c3_len, geomShard_14_c4_len, geomShard_14_c5_len, geomShard_14_c6_len, geomShard_14_c7_len, geomShard_14_c8_len, geomShard_14_c9_len, geomShard_14_c10_len, geomShard_14_c11_len, geomShard_14_c12_len, geomShard_14_c13_len, Nat.reduceAdd]
  decide +kernel
set_option maxRecDepth 200000 in
lemma geomIds_15_ok : checkGeomIds 22500 geomShard_15 = true := by
  simp only [geomShard_15, checkGeomIds_append, List.length_append, geomShard_15_c0_len, geomShard_15_c1_len, geomShard_15_c2_len, geomShard_15_c3_len, geomShard_15_c4_len, geomShard_15_c5_len, geomShard_15_c6_len, geomShard_15_c7_len, geomShard_15_c8_len, geomShard_15_c9_len, geomShard_15_c10_len, geomShard_15_c11_len, Nat.reduceAdd]
  decide +kernel

private lemma getD_all_true {α : Type} (d : α) (P : α → Bool) (L : List α)
    (h : L.all P = true) (i : ℕ) (hi : i < L.length) : P (L.getD i d) = true := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i' => exact ih h.2 i' (by simpa using hi)

lemma keyGeomAt_all_pred (P : KeyGeom → Bool)
    (h0  : geomShard_0.all P = true)  (h1  : geomShard_1.all P = true)
    (h2  : geomShard_2.all P = true)  (h3  : geomShard_3.all P = true)
    (h4  : geomShard_4.all P = true)  (h5  : geomShard_5.all P = true)
    (h6  : geomShard_6.all P = true)  (h7  : geomShard_7.all P = true)
    (h8  : geomShard_8.all P = true)  (h9  : geomShard_9.all P = true)
    (h10 : geomShard_10.all P = true) (h11 : geomShard_11.all P = true)
    (h12 : geomShard_12.all P = true) (h13 : geomShard_13.all P = true)
    (h14 : geomShard_14.all P = true) (h15 : geomShard_15.all P = true) :
    ∀ k < 23790, P (keyGeomAt k) = true := by
  intro k hk
  have hdiv : k / 1500 < 16 := by omega
  unfold keyGeomAt
  have hmod : k % 1500 < 1500 := Nat.mod_lt k (by omega)
  match hd : k / 1500 with
  | 0  => exact getD_all_true _ P _ h0  _ (by rw [geomShard_0_len]; exact hmod)
  | 1  => exact getD_all_true _ P _ h1  _ (by rw [geomShard_1_len]; exact hmod)
  | 2  => exact getD_all_true _ P _ h2  _ (by rw [geomShard_2_len]; exact hmod)
  | 3  => exact getD_all_true _ P _ h3  _ (by rw [geomShard_3_len]; exact hmod)
  | 4  => exact getD_all_true _ P _ h4  _ (by rw [geomShard_4_len]; exact hmod)
  | 5  => exact getD_all_true _ P _ h5  _ (by rw [geomShard_5_len]; exact hmod)
  | 6  => exact getD_all_true _ P _ h6  _ (by rw [geomShard_6_len]; exact hmod)
  | 7  => exact getD_all_true _ P _ h7  _ (by rw [geomShard_7_len]; exact hmod)
  | 8  => exact getD_all_true _ P _ h8  _ (by rw [geomShard_8_len]; exact hmod)
  | 9  => exact getD_all_true _ P _ h9  _ (by rw [geomShard_9_len]; exact hmod)
  | 10 => exact getD_all_true _ P _ h10 _ (by rw [geomShard_10_len]; exact hmod)
  | 11 => exact getD_all_true _ P _ h11 _ (by rw [geomShard_11_len]; exact hmod)
  | 12 => exact getD_all_true _ P _ h12 _ (by rw [geomShard_12_len]; exact hmod)
  | 13 => exact getD_all_true _ P _ h13 _ (by rw [geomShard_13_len]; exact hmod)
  | 14 => exact getD_all_true _ P _ h14 _ (by rw [geomShard_14_len]; exact hmod)
  | 15 =>
    have hmod15 : k % 1500 < 1290 := by omega
    exact getD_all_true _ P _ h15 _ (by rw [geomShard_15_len]; exact hmod15)
  | _ + 16 => omega

lemma keyGeomAt_spec : ∀ k < 23790,
    let kg := keyGeomAt k
    kg.k = k ∧
    kg.n = (keyPackTree.get4 0 k &&& 7) ∧
    kg.g = ((keyPackTree.get4 0 k >>> 3) &&& 32767) ∧
    kg.r = ((keyPackTree.get4 0 k >>> 18) &&& 32767) ∧
    kg.aut = (keyPackTree.get4 0 k >>> 33) ∧
    kg.sInc = sIncAt k ∧
    (kg.n = 2 → kg.mom0 = ((genPerms 2).filter (fun p => matchPerm .w1 kg.g kg.r p)).length) ∧
    (kg.n = 3 → kg.mom0 = ((genPerms 3).filter (fun p => matchPerm .wt kg.g kg.r p)).length) ∧
    (kg.n = 4 →
      kg.mom0 = ((genPerms 4).filter (fun p => matchPerm .wm kg.g kg.r p)).length ∧
      kg.mom1 = ((genPerms 4).filter (fun p => matchPerm .ws kg.g kg.r p)).length ∧
      kg.mom2 = ((genPerms 4).filter (fun p => matchPerm .wtt kg.g kg.r p)).length) ∧
    (kg.n = 5 →
      kg.mom0 = ((genPerms 5).filter (fun p => matchPerm .wmt kg.g kg.r p)).length ∧
      kg.mom1 = ((genPerms 5).filter (fun p => matchPerm .wst kg.g kg.r p)).length) ∧
    (kg.n = 6 →
      kg.mom0 = ((genPerms 6).filter (fun p => matchPerm .wmm kg.g kg.r p)).length ∧
      kg.mom1 = ((genPerms 6).filter (fun p => matchPerm .wms kg.g kg.r p)).length ∧
      kg.mom2 = ((genPerms 6).filter (fun p => matchPerm .wss kg.g kg.r p)).length) ∧
    (kg.n ≥ 3 → checkDDelList (kg.n - 1) keyPackTree kg.g kg.r 0 kg.dWits = true) ∧
    (kg.n ≥ 4 → checkLUDelKey (kg.n - 2) keyPackTree kg.g kg.r kg.luWits = true) := by
  intro k hk
  have hcheck_and_id : (keyGeomAt k).k = k ∧
      ∃ sT : Tree16 (List (ℕ × ℕ)), sT.get4 [] k = sIncAt k ∧
        checkKeyGeom keyPackTree sT (keyGeomAt k) = true := by
    have hdiv : k / 1500 < 16 := by omega
    have hmod : k % 1500 < 1500 := Nat.mod_lt k (by omega)
    unfold keyGeomAt sIncAt
    match hd : k / 1500 with
    | 0  =>
      refine ⟨(checkGeomIds_getD 0 _ geomIds_0_ok _ (by rw [geomShard_0_len]; exact hmod)).trans (by omega),
        sIncTree_r0, rfl, getD_all_true _ _ _ geomShard_0_ok _ (by rw [geomShard_0_len]; exact hmod)⟩
    | 1  =>
      refine ⟨(checkGeomIds_getD 1500 _ geomIds_1_ok _ (by rw [geomShard_1_len]; exact hmod)).trans (by omega),
        sIncTree_r1, rfl, getD_all_true _ _ _ geomShard_1_ok _ (by rw [geomShard_1_len]; exact hmod)⟩
    | 2  =>
      refine ⟨(checkGeomIds_getD 3000 _ geomIds_2_ok _ (by rw [geomShard_2_len]; exact hmod)).trans (by omega),
        sIncTree_r2, rfl, getD_all_true _ _ _ geomShard_2_ok _ (by rw [geomShard_2_len]; exact hmod)⟩
    | 3  =>
      refine ⟨(checkGeomIds_getD 4500 _ geomIds_3_ok _ (by rw [geomShard_3_len]; exact hmod)).trans (by omega),
        sIncTree_r3, rfl, getD_all_true _ _ _ geomShard_3_ok _ (by rw [geomShard_3_len]; exact hmod)⟩
    | 4  =>
      refine ⟨(checkGeomIds_getD 6000 _ geomIds_4_ok _ (by rw [geomShard_4_len]; exact hmod)).trans (by omega),
        sIncTree_r4, rfl, getD_all_true _ _ _ geomShard_4_ok _ (by rw [geomShard_4_len]; exact hmod)⟩
    | 5  =>
      refine ⟨(checkGeomIds_getD 7500 _ geomIds_5_ok _ (by rw [geomShard_5_len]; exact hmod)).trans (by omega),
        sIncTree_r5, rfl, getD_all_true _ _ _ geomShard_5_ok _ (by rw [geomShard_5_len]; exact hmod)⟩
    | 6  =>
      refine ⟨(checkGeomIds_getD 9000 _ geomIds_6_ok _ (by rw [geomShard_6_len]; exact hmod)).trans (by omega),
        sIncTree_r6, rfl, getD_all_true _ _ _ geomShard_6_ok _ (by rw [geomShard_6_len]; exact hmod)⟩
    | 7  =>
      refine ⟨(checkGeomIds_getD 10500 _ geomIds_7_ok _ (by rw [geomShard_7_len]; exact hmod)).trans (by omega),
        sIncTree_r7, rfl, getD_all_true _ _ _ geomShard_7_ok _ (by rw [geomShard_7_len]; exact hmod)⟩
    | 8  =>
      refine ⟨(checkGeomIds_getD 12000 _ geomIds_8_ok _ (by rw [geomShard_8_len]; exact hmod)).trans (by omega),
        sIncTree_r8, rfl, getD_all_true _ _ _ geomShard_8_ok _ (by rw [geomShard_8_len]; exact hmod)⟩
    | 9  =>
      refine ⟨(checkGeomIds_getD 13500 _ geomIds_9_ok _ (by rw [geomShard_9_len]; exact hmod)).trans (by omega),
        sIncTree_r9, rfl, getD_all_true _ _ _ geomShard_9_ok _ (by rw [geomShard_9_len]; exact hmod)⟩
    | 10 =>
      refine ⟨(checkGeomIds_getD 15000 _ geomIds_10_ok _ (by rw [geomShard_10_len]; exact hmod)).trans (by omega),
        sIncTree_r10, rfl, getD_all_true _ _ _ geomShard_10_ok _ (by rw [geomShard_10_len]; exact hmod)⟩
    | 11 =>
      refine ⟨(checkGeomIds_getD 16500 _ geomIds_11_ok _ (by rw [geomShard_11_len]; exact hmod)).trans (by omega),
        sIncTree_r11, rfl, getD_all_true _ _ _ geomShard_11_ok _ (by rw [geomShard_11_len]; exact hmod)⟩
    | 12 =>
      refine ⟨(checkGeomIds_getD 18000 _ geomIds_12_ok _ (by rw [geomShard_12_len]; exact hmod)).trans (by omega),
        sIncTree_r12, rfl, getD_all_true _ _ _ geomShard_12_ok _ (by rw [geomShard_12_len]; exact hmod)⟩
    | 13 =>
      refine ⟨(checkGeomIds_getD 19500 _ geomIds_13_ok _ (by rw [geomShard_13_len]; exact hmod)).trans (by omega),
        sIncTree_r13, rfl, getD_all_true _ _ _ geomShard_13_ok _ (by rw [geomShard_13_len]; exact hmod)⟩
    | 14 =>
      refine ⟨(checkGeomIds_getD 21000 _ geomIds_14_ok _ (by rw [geomShard_14_len]; exact hmod)).trans (by omega),
        sIncTree_r14, rfl, getD_all_true _ _ _ geomShard_14_ok _ (by rw [geomShard_14_len]; exact hmod)⟩
    | 15 =>
      have hmod15 : k % 1500 < 1290 := by omega
      refine ⟨(checkGeomIds_getD 22500 _ geomIds_15_ok _ (by rw [geomShard_15_len]; exact hmod15)).trans (by omega),
        sIncTree_r15, rfl, getD_all_true _ _ _ geomShard_15_ok _ (by rw [geomShard_15_len]; exact hmod15)⟩
    | _ + 16 => omega
  rcases hcheck_and_id with ⟨hid, sT, hsT, hck⟩
  unfold checkKeyGeom at hck
  dsimp only at hck
  rw [hid, hsT] at hck
  simp only [Bool.and_eq_true, beq_iff_eq] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨⟨hn, hg⟩, hr⟩, haut⟩, hmom⟩, hD⟩, hLU⟩, hS⟩
  refine ⟨hid, hn.symm, hg.symm, hr.symm, haut.symm, hS, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h2; rw [h2] at hmom; simp only [Bool.and_eq_true, beq_iff_eq] at hmom; exact hmom.1.1
  · intro h3; rw [h3] at hmom; simp only [Bool.and_eq_true, beq_iff_eq] at hmom; exact hmom.1.1
  · intro h4; rw [h4] at hmom; simp only [Bool.and_eq_true, beq_iff_eq] at hmom
    exact ⟨hmom.1.1, hmom.1.2, hmom.2⟩
  · intro h5; rw [h5] at hmom; simp only [Bool.and_eq_true, beq_iff_eq] at hmom
    rcases fastMoments5_eq (keyGeomAt k).g (keyGeomAt k).r with ⟨hm1, hm2⟩
    exact ⟨hmom.1.1.trans hm1, hmom.1.2.trans hm2⟩
  · intro h6; rw [h6] at hmom; simp only [Bool.and_eq_true, beq_iff_eq] at hmom
    rcases fastMoments6_eq (keyGeomAt k).g (keyGeomAt k).r with ⟨hm1, hm2, hm3⟩
    exact ⟨hmom.1.1.trans hm1, hmom.1.2.trans hm2, hmom.2.trans hm3⟩
  · intro hge3; simp only [hge3, ↓reduceIte] at hD; exact hD
  · intro hge4; simp only [hge4, ↓reduceIte] at hLU; exact hLU

/-! ### Part 4: Master Shared Section Deduction Theorem (`shared_section_from_shards`) -/

private lemma evalLUChildList_zero (wLUAttTree : Tree16 ℤ)
    (hz : ∀ kp, wLUAttTree.get2 0 kp = 0) (wits : List ℕ) :
    evalLUChildList wLUAttTree wits = 0 := by
  induction wits with
  | nil => rfl
  | cons w ws ih =>
    unfold evalLUChildList
    simp only [hz, ite_self, zero_add, ih]

private lemma sum_fin_congr_len {m n : ℕ} (h : m = n) (f : ℕ → ℝ) :
    ∑ i : Fin m, f i.1 = ∑ i : Fin n, f i.1 :=
  Fintype.sum_equiv (finCongr h) _ _ fun _ => rfl

/-- **Master Shared Section Theorem**:
Given ANY section's verified `(pw, D, LU, PSD, key-check)` certificates across the 16 geometry
shards and 42 roots, deduces
`((unit : ℝ) / (marginDenom : ℝ)) * deltaQ Δ Q ≤ evalPolyWeights G Δ Q pw`! -/
theorem shared_section_from_shards {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hreg : ∀ z : V, G.degree z = Δ) {Q : Finset (Sym2 V)}
    (hQ : IsStrongClique G Q) (hpos : 0 < Q.card)
    (unit marginDenom minFloor : ℤ) (hunit : 0 < unit) (hmd : 0 < marginDenom)
    (L_num U_num : ℕ)
    (isZeroKey : ℕ → Bool)
    (pw : PolyWeights)
    (wDSumTree wDSymTree wLUSelfTree wLUAttTree cBlkTree : Tree16 ℤ)
    (wDRaw : Tree16 (List ℤ))
    (pLTree pUTree : Tree16 ℕ)
    (hWD_all : ∀ kp < 729, checkDSymEntry wDSumTree wDSymTree kp (keyN kp) (parentAutsTree.get3 [] kp) (wDRaw.get3 [] kp) = true)
    (hLU_mode :
      (∀ kp, wLUSelfTree.get2 0 kp = 0 ∧ wLUAttTree.get2 0 kp = 0) ∨
      (((L_num : ℝ) / 1000 ≤ (Q.card : ℝ) / (Δ : ℝ) ^ 2 ∧
        (Q.card : ℝ) / (Δ : ℝ) ^ 2 ≤ (U_num : ℝ) / 1000) ∧
       ∀ kp < 53, checkLUEntry keyPackTree wLUSelfTree wLUAttTree L_num U_num kp (pLTree.get2 0 kp) (pUTree.get2 0 kp) = true))
    (hPSD_all : ∀ rb ∈ allRootsList, 0 ≤ evalRootMatY G Δ Q rb.1.k rb.1.m cBlkTree rb.1.flags rb.2)
    (hKey_0  : geomShard_0.all  (checkSectionKey unit marginDenom minFloor isZeroKey pw wDSumTree wDSymTree wLUSelfTree wLUAttTree cBlkTree) = true)
    (hKey_1  : geomShard_1.all  (checkSectionKey unit marginDenom minFloor isZeroKey pw wDSumTree wDSymTree wLUSelfTree wLUAttTree cBlkTree) = true)
    (hKey_2  : geomShard_2.all  (checkSectionKey unit marginDenom minFloor isZeroKey pw wDSumTree wDSymTree wLUSelfTree wLUAttTree cBlkTree) = true)
    (hKey_3  : geomShard_3.all  (checkSectionKey unit marginDenom minFloor isZeroKey pw wDSumTree wDSymTree wLUSelfTree wLUAttTree cBlkTree) = true)
    (hKey_4  : geomShard_4.all  (checkSectionKey unit marginDenom minFloor isZeroKey pw wDSumTree wDSymTree wLUSelfTree wLUAttTree cBlkTree) = true)
    (hKey_5  : geomShard_5.all  (checkSectionKey unit marginDenom minFloor isZeroKey pw wDSumTree wDSymTree wLUSelfTree wLUAttTree cBlkTree) = true)
    (hKey_6  : geomShard_6.all  (checkSectionKey unit marginDenom minFloor isZeroKey pw wDSumTree wDSymTree wLUSelfTree wLUAttTree cBlkTree) = true)
    (hKey_7  : geomShard_7.all  (checkSectionKey unit marginDenom minFloor isZeroKey pw wDSumTree wDSymTree wLUSelfTree wLUAttTree cBlkTree) = true)
    (hKey_8  : geomShard_8.all  (checkSectionKey unit marginDenom minFloor isZeroKey pw wDSumTree wDSymTree wLUSelfTree wLUAttTree cBlkTree) = true)
    (hKey_9  : geomShard_9.all  (checkSectionKey unit marginDenom minFloor isZeroKey pw wDSumTree wDSymTree wLUSelfTree wLUAttTree cBlkTree) = true)
    (hKey_10 : geomShard_10.all (checkSectionKey unit marginDenom minFloor isZeroKey pw wDSumTree wDSymTree wLUSelfTree wLUAttTree cBlkTree) = true)
    (hKey_11 : geomShard_11.all (checkSectionKey unit marginDenom minFloor isZeroKey pw wDSumTree wDSymTree wLUSelfTree wLUAttTree cBlkTree) = true)
    (hKey_12 : geomShard_12.all (checkSectionKey unit marginDenom minFloor isZeroKey pw wDSumTree wDSymTree wLUSelfTree wLUAttTree cBlkTree) = true)
    (hKey_13 : geomShard_13.all (checkSectionKey unit marginDenom minFloor isZeroKey pw wDSumTree wDSymTree wLUSelfTree wLUAttTree cBlkTree) = true)
    (hKey_14 : geomShard_14.all (checkSectionKey unit marginDenom minFloor isZeroKey pw wDSumTree wDSymTree wLUSelfTree wLUAttTree cBlkTree) = true)
    (hKey_15 : geomShard_15.all (checkSectionKey unit marginDenom minFloor isZeroKey pw wDSumTree wDSymTree wLUSelfTree wLUAttTree cBlkTree) = true) :
    ((unit : ℝ) / (marginDenom : ℝ)) * deltaQ Δ Q ≤ evalPolyWeights G Δ Q pw := by
  let Y_key : ℕ → ℝ := fun k =>
    let info := keyPackTree.get4 0 k
    Y G Δ Q (info &&& 7) ((info >>> 3) &&& 32767) ((info >>> 18) &&& 32767)
  let momTerm : ℕ → ℤ := fun k =>
    let kg := keyGeomAt k
    match kg.n with
    | 2 => pw.w1 * (kg.mom0 : ℤ)
    | 3 => pw.wt * (kg.mom0 : ℤ)
    | 4 => pw.wm * (kg.mom0 : ℤ) + pw.ws * (kg.mom1 : ℤ) + pw.wtt * (kg.mom2 : ℤ)
    | 5 => pw.wmt * (kg.mom0 : ℤ) + pw.wst * (kg.mom1 : ℤ)
    | _ => pw.wmm * (kg.mom0 : ℤ) + pw.wms * (kg.mom1 : ℤ) + pw.wss * (kg.mom2 : ℤ)
  let dParent : ℕ → ℤ := fun k => if k < 729 then wDSumTree.get3 0 k else 0
  let dChild : ℕ → ℤ := fun k =>
    let kg := keyGeomAt k
    if kg.n ≥ 3 then evalDChildList (kg.n - 1) wDSymTree kg.g 0 kg.dWits else 0
  let luParent : ℕ → ℤ := fun k => if k < 53 then wLUSelfTree.get2 0 k else 0
  let luChild : ℕ → ℤ := fun k =>
    let kg := keyGeomAt k
    if kg.n ≥ 4 then evalLUChildList wLUAttTree kg.luWits else 0
  let sTerm : ℕ → ℤ := fun k => evalSInc cBlkTree (sIncAt k)
  let dWits : ℕ → List ℕ := fun k => (keyGeomAt k).dWits
  let luWits : ℕ → List ℕ := fun k => (keyGeomAt k).luWits
  -- Helper: key-level `checkSectionKey` holds for every `k < 23790`
  have hKey_all : ∀ k < 23790,
      checkSectionKey unit marginDenom minFloor isZeroKey pw wDSumTree wDSymTree wLUSelfTree wLUAttTree cBlkTree (keyGeomAt k) = true :=
    keyGeomAt_all_pred _ hKey_0 hKey_1 hKey_2 hKey_3 hKey_4 hKey_5 hKey_6 hKey_7
      hKey_8 hKey_9 hKey_10 hKey_11 hKey_12 hKey_13 hKey_14 hKey_15
  -- Helper: `sectionScaledVal (keyGeomAt k)` equals the exact `sound_section_master` formula
  have hscaled_eq : ∀ k < 23790,
      sectionScaledVal pw wDSumTree wDSymTree wLUSelfTree wLUAttTree cBlkTree (keyGeomAt k) =
      momTerm k + ((keyPackTree.get4 0 k >>> 33 : ℕ) : ℤ) * (luParent k - dParent k - sTerm k) + dChild k - luChild k := by
    intro k hk
    have hsp := keyGeomAt_spec k hk
    unfold sectionScaledVal
    dsimp only [momTerm, dParent, dChild, luParent, luChild, sTerm]
    rw [hsp.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1]; rfl
  -- Helper: convert `List.sum (keys.map f)` to `∑ idx : Fin keys.length, f (keys.get idx)`
  have hlist_fin : ∀ (L : List (ℕ × ℕ)) (f : ℕ × ℕ → ℝ), (L.map f).sum = ∑ idx : Fin L.length, f (L.get idx) := by
    intro L f
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ, ih]
      rfl
  -- 1. Prove `hMom` by splitting `range 23790` into the 5 order intervals!
  have hMom : evalPolyWeights G Δ Q pw =
      ∑ k ∈ Finset.range 23790,
        ((momTerm k : ℝ) / ((keyPackTree.get4 0 k >>> 33 : ℕ) : ℝ)) * Y_key k := by
    rw [sum_range_23790_split]
    have hE2 : (∑ i : Fin 1, ((momTerm (0 + i.1) : ℝ) / ((keyPackTree.get4 0 (0 + i.1) >>> 33 : ℕ) : ℝ)) * Y_key (0 + i.1)) =
        (pw.w1 : ℝ) * ((MomentWord.w1.denom : ℝ) * ((∑ e ∈ Q, MomentWord.w1.evalEdge G Δ Q e) / (Q.card : ℝ))) := by
      rw [moment_eq_sum_keys hΔ hreg hQ hpos .w1 (catalogKeys reps2) catalog_partition_2.1
        ⟨catalog_partition_2.2.1, catalog_partition_2.2.2.1, catalog_partition_2.2.2.2.1⟩,
        hlist_fin, Finset.mul_sum]
      refine (Fintype.sum_equiv (finCongr catalogKeys_2_len) _ _ fun idx => ?_).symm; symm; simp only [finCongr_apply, Fin.val_cast]
      have hlt : 0 + idx.1 < 23790 := by have := lt_of_lt_of_eq idx.2 catalogKeys_2_len; omega
      have hsp := keyGeomAt_spec (0 + idx.1) hlt
      have hap := align_pack_2 idx
      dsimp only [momTerm, Y_key, MomentWord.order]
      rw [hsp.2.1, hap.1, hsp.2.2.2.2.2.2.1 (by rw [hsp.2.1, hap.1]),
          hsp.2.2.1, hsp.2.2.2.1, hap.2.1, hap.2.2.1, hap.2.2.2.1]
      push_cast; ring
    have hE3 : (∑ i : Fin 5, ((momTerm (1 + i.1) : ℝ) / ((keyPackTree.get4 0 (1 + i.1) >>> 33 : ℕ) : ℝ)) * Y_key (1 + i.1)) =
        (pw.wt : ℝ) * ((MomentWord.wt.denom : ℝ) * ((∑ e ∈ Q, MomentWord.wt.evalEdge G Δ Q e) / (Q.card : ℝ))) := by
      rw [moment_eq_sum_keys hΔ hreg hQ hpos .wt (catalogKeys reps3) catalog_partition_3.1
        ⟨catalog_partition_3.2.1, catalog_partition_3.2.2.1, catalog_partition_3.2.2.2.1⟩,
        hlist_fin, Finset.mul_sum]
      refine (Fintype.sum_equiv (finCongr catalogKeys_3_len) _ _ fun idx => ?_).symm; symm; simp only [finCongr_apply, Fin.val_cast]
      have hlt : 1 + idx.1 < 23790 := by have := lt_of_lt_of_eq idx.2 catalogKeys_3_len; omega
      have hsp := keyGeomAt_spec (1 + idx.1) hlt
      have hap := align_pack_3 idx
      dsimp only [momTerm, Y_key, MomentWord.order]
      rw [hsp.2.1, hap.1, hsp.2.2.2.2.2.2.2.1 (by rw [hsp.2.1, hap.1]),
          hsp.2.2.1, hsp.2.2.2.1, hap.2.1, hap.2.2.1, hap.2.2.2.1]
      push_cast; ring
    have hE4 : (∑ i : Fin 47, ((momTerm (6 + i.1) : ℝ) / ((keyPackTree.get4 0 (6 + i.1) >>> 33 : ℕ) : ℝ)) * Y_key (6 + i.1)) =
        (pw.wm : ℝ) * ((MomentWord.wm.denom : ℝ) * ((∑ e ∈ Q, MomentWord.wm.evalEdge G Δ Q e) / (Q.card : ℝ))) +
        (pw.ws : ℝ) * ((MomentWord.ws.denom : ℝ) * ((∑ e ∈ Q, MomentWord.ws.evalEdge G Δ Q e) / (Q.card : ℝ))) +
        (pw.wtt : ℝ) * ((MomentWord.wtt.denom : ℝ) * ((∑ e ∈ Q, MomentWord.wtt.evalEdge G Δ Q e) / (Q.card : ℝ))) := by
      rw [moment_eq_sum_keys hΔ hreg hQ hpos .wm (catalogKeys reps4) catalog_partition_4.1
          ⟨catalog_partition_4.2.1, catalog_partition_4.2.2.1, catalog_partition_4.2.2.2.1⟩,
        moment_eq_sum_keys hΔ hreg hQ hpos .ws (catalogKeys reps4) catalog_partition_4.1
          ⟨catalog_partition_4.2.1, catalog_partition_4.2.2.1, catalog_partition_4.2.2.2.1⟩,
        moment_eq_sum_keys hΔ hreg hQ hpos .wtt (catalogKeys reps4) catalog_partition_4.1
          ⟨catalog_partition_4.2.1, catalog_partition_4.2.2.1, catalog_partition_4.2.2.2.1⟩,
        hlist_fin, hlist_fin, hlist_fin, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine (Fintype.sum_equiv (finCongr catalogKeys_4_len) _ _ fun idx => ?_).symm; symm; simp only [finCongr_apply, Fin.val_cast]
      have hlt : 6 + idx.1 < 23790 := by have := lt_of_lt_of_eq idx.2 catalogKeys_4_len; omega
      have hsp := keyGeomAt_spec (6 + idx.1) hlt
      have hap := align_pack_4 idx
      have hm4 := hsp.2.2.2.2.2.2.2.2.1 (by rw [hsp.2.1, hap.1])
      dsimp only [momTerm, Y_key, MomentWord.order]
      rw [hsp.2.1, hap.1, hm4.1, hm4.2.1, hm4.2.2,
          hsp.2.2.1, hsp.2.2.2.1, hap.2.1, hap.2.2.1, hap.2.2.2.1]
      push_cast; ring
    have hE5 : (∑ i : Fin 676, ((momTerm (53 + i.1) : ℝ) / ((keyPackTree.get4 0 (53 + i.1) >>> 33 : ℕ) : ℝ)) * Y_key (53 + i.1)) =
        (pw.wmt : ℝ) * ((MomentWord.wmt.denom : ℝ) * ((∑ e ∈ Q, MomentWord.wmt.evalEdge G Δ Q e) / (Q.card : ℝ))) +
        (pw.wst : ℝ) * ((MomentWord.wst.denom : ℝ) * ((∑ e ∈ Q, MomentWord.wst.evalEdge G Δ Q e) / (Q.card : ℝ))) := by
      rw [moment_eq_sum_keys hΔ hreg hQ hpos .wmt (catalogKeys reps5) catalog_partition_5.1
          ⟨catalog_partition_5.2.1, catalog_partition_5.2.2.1, catalog_partition_5.2.2.2.1⟩,
        moment_eq_sum_keys hΔ hreg hQ hpos .wst (catalogKeys reps5) catalog_partition_5.1
          ⟨catalog_partition_5.2.1, catalog_partition_5.2.2.1, catalog_partition_5.2.2.2.1⟩,
        hlist_fin, hlist_fin, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine (Fintype.sum_equiv (finCongr catalogKeys_5_len) _ _ fun idx => ?_).symm; symm; simp only [finCongr_apply, Fin.val_cast]
      have hlt : 53 + idx.1 < 23790 := by have := lt_of_lt_of_eq idx.2 catalogKeys_5_len; omega
      have hsp := keyGeomAt_spec (53 + idx.1) hlt
      have hap := align_pack_5 idx
      have hm5 := hsp.2.2.2.2.2.2.2.2.2.1 (by rw [hsp.2.1, hap.1])
      dsimp only [momTerm, Y_key, MomentWord.order]
      rw [hsp.2.1, hap.1, hm5.1, hm5.2,
          hsp.2.2.1, hsp.2.2.2.1, hap.2.1, hap.2.2.1, hap.2.2.2.1]
      push_cast; ring
    have hE6 : (∑ i : Fin 23061, ((momTerm (729 + i.1) : ℝ) / ((keyPackTree.get4 0 (729 + i.1) >>> 33 : ℕ) : ℝ)) * Y_key (729 + i.1)) =
        (pw.wmm : ℝ) * ((MomentWord.wmm.denom : ℝ) * ((∑ e ∈ Q, MomentWord.wmm.evalEdge G Δ Q e) / (Q.card : ℝ))) +
        (pw.wms : ℝ) * ((MomentWord.wms.denom : ℝ) * ((∑ e ∈ Q, MomentWord.wms.evalEdge G Δ Q e) / (Q.card : ℝ))) +
        (pw.wss : ℝ) * ((MomentWord.wss.denom : ℝ) * ((∑ e ∈ Q, MomentWord.wss.evalEdge G Δ Q e) / (Q.card : ℝ))) := by
      rw [moment_eq_sum_keys hΔ hreg hQ hpos .wmm (catalogKeys reps6) catalog_partition_6.1
          ⟨catalog_partition_6.2.1, catalog_partition_6.2.2.1, catalog_partition_6.2.2.2.1⟩,
        moment_eq_sum_keys hΔ hreg hQ hpos .wms (catalogKeys reps6) catalog_partition_6.1
          ⟨catalog_partition_6.2.1, catalog_partition_6.2.2.1, catalog_partition_6.2.2.2.1⟩,
        moment_eq_sum_keys hΔ hreg hQ hpos .wss (catalogKeys reps6) catalog_partition_6.1
          ⟨catalog_partition_6.2.1, catalog_partition_6.2.2.1, catalog_partition_6.2.2.2.1⟩,
        hlist_fin, hlist_fin, hlist_fin, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine (Fintype.sum_equiv (finCongr catalogKeys_6_len) _ _ fun idx => ?_).symm; symm; simp only [finCongr_apply, Fin.val_cast]
      have hlt : 729 + idx.1 < 23790 := by have := lt_of_lt_of_eq idx.2 catalogKeys_6_len; omega
      have hsp := keyGeomAt_spec (729 + idx.1) hlt
      have hap := align_pack_6 idx
      have hm6 := hsp.2.2.2.2.2.2.2.2.2.2.1 (by rw [hsp.2.1, hap.1])
      dsimp only [momTerm, Y_key, MomentWord.order]
      rw [hsp.2.1, hap.1, hm6.1, hm6.2.1, hm6.2.2,
          hsp.2.2.1, hsp.2.2.2.1, hap.2.1, hap.2.2.1, hap.2.2.2.1]
      push_cast; ring
    rw [hE2, hE3, hE4, hE5, hE6]
    unfold evalPolyWeights; dsimp only; ring
  -- 2. Prove `hD_zero` by splitting `range 23790` into the 5 order intervals and applying `degree_sum_zero_order`!
  have hD_zero :
      (∑ k ∈ Finset.range 23790,
        (((dChild k : ℝ) / ((keyPackTree.get4 0 k >>> 33 : ℕ) : ℝ)) - (dParent k : ℝ)) * Y_key k) = 0 := by
    let wD : ℕ → ℕ → ℤ := fun kp v => (wDRaw.get3 [] kp).getD v 0
    have hD23 := degree_sum_zero_order hΔ hreg hQ (n := 2) (lo_n := 0) (lo_n1 := 1) (by omega) (by omega)
      (catalogKeys reps2) (catalogKeys reps3) catalog_partition_2.1 catalog_partition_2.2.1 catalog_partition_2.2.2.1
      catalog_partition_3.1 ⟨catalog_partition_3.2.1, catalog_partition_3.2.2.1, catalog_partition_3.2.2.2.1⟩
      keyPackTree (fun idx => ⟨(align_pack_2 idx).1, (align_pack_2 idx).2.1, (align_pack_2 idx).2.2.1⟩)
      keyPack_n_range_2 wD wDSumTree wDSymTree
      (fun idx => (sound_checkDSymEntry (by omega) (by omega) wDSumTree wDSymTree wDRaw (align_pack_2 idx).2.2.2.2.2
        (by have h := hWD_all (0 + idx.1) (by have := lt_of_lt_of_eq idx.2 catalogKeys_2_len; omega); unfold keyN at h; rw [(align_pack_2 idx).1] at h; exact h)).1)
      (fun idx v => (sound_checkDSymEntry (by omega) (by omega) wDSumTree wDSymTree wDRaw (align_pack_2 idx).2.2.2.2.2
        (by have h := hWD_all (0 + idx.1) (by have := lt_of_lt_of_eq idx.2 catalogKeys_2_len; omega); unfold keyN at h; rw [(align_pack_2 idx).1] at h; exact h)).2 v)
      dWits
      (fun idx => by
        have hlt : 1 + idx.1 < 23790 := by have := lt_of_lt_of_eq idx.2 catalogKeys_3_len; omega
        have hsp := keyGeomAt_spec (1 + idx.1) hlt
        have hap := align_pack_3 idx
        have hn3 : (keyGeomAt (1 + idx.1)).n = 3 := by rw [hsp.2.1, hap.1]
        have hd := hsp.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
        rw [hn3, hsp.2.2.1, hsp.2.2.2.1, hap.2.1, hap.2.2.1] at hd; exact hd)
    have hD34 := degree_sum_zero_order hΔ hreg hQ (n := 3) (lo_n := 1) (lo_n1 := 6) (by omega) (by omega)
      (catalogKeys reps3) (catalogKeys reps4) catalog_partition_3.1 catalog_partition_3.2.1 catalog_partition_3.2.2.1
      catalog_partition_4.1 ⟨catalog_partition_4.2.1, catalog_partition_4.2.2.1, catalog_partition_4.2.2.2.1⟩
      keyPackTree (fun idx => ⟨(align_pack_3 idx).1, (align_pack_3 idx).2.1, (align_pack_3 idx).2.2.1⟩)
      keyPack_n_range_3 wD wDSumTree wDSymTree
      (fun idx => (sound_checkDSymEntry (by omega) (by omega) wDSumTree wDSymTree wDRaw (align_pack_3 idx).2.2.2.2.2
        (by have h := hWD_all (1 + idx.1) (by have := lt_of_lt_of_eq idx.2 catalogKeys_3_len; omega); unfold keyN at h; rw [(align_pack_3 idx).1] at h; exact h)).1)
      (fun idx v => (sound_checkDSymEntry (by omega) (by omega) wDSumTree wDSymTree wDRaw (align_pack_3 idx).2.2.2.2.2
        (by have h := hWD_all (1 + idx.1) (by have := lt_of_lt_of_eq idx.2 catalogKeys_3_len; omega); unfold keyN at h; rw [(align_pack_3 idx).1] at h; exact h)).2 v)
      dWits
      (fun idx => by
        have hlt : 6 + idx.1 < 23790 := by have := lt_of_lt_of_eq idx.2 catalogKeys_4_len; omega
        have hsp := keyGeomAt_spec (6 + idx.1) hlt
        have hap := align_pack_4 idx
        have hn4 : (keyGeomAt (6 + idx.1)).n = 4 := by rw [hsp.2.1, hap.1]
        have hd := hsp.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
        rw [hn4, hsp.2.2.1, hsp.2.2.2.1, hap.2.1, hap.2.2.1] at hd; exact hd)
    have hD45 := degree_sum_zero_order hΔ hreg hQ (n := 4) (lo_n := 6) (lo_n1 := 53) (by omega) (by omega)
      (catalogKeys reps4) (catalogKeys reps5) catalog_partition_4.1 catalog_partition_4.2.1 catalog_partition_4.2.2.1
      catalog_partition_5.1 ⟨catalog_partition_5.2.1, catalog_partition_5.2.2.1, catalog_partition_5.2.2.2.1⟩
      keyPackTree (fun idx => ⟨(align_pack_4 idx).1, (align_pack_4 idx).2.1, (align_pack_4 idx).2.2.1⟩)
      keyPack_n_range_4 wD wDSumTree wDSymTree
      (fun idx => (sound_checkDSymEntry (by omega) (by omega) wDSumTree wDSymTree wDRaw (align_pack_4 idx).2.2.2.2.2
        (by have h := hWD_all (6 + idx.1) (by have := lt_of_lt_of_eq idx.2 catalogKeys_4_len; omega); unfold keyN at h; rw [(align_pack_4 idx).1] at h; exact h)).1)
      (fun idx v => (sound_checkDSymEntry (by omega) (by omega) wDSumTree wDSymTree wDRaw (align_pack_4 idx).2.2.2.2.2
        (by have h := hWD_all (6 + idx.1) (by have := lt_of_lt_of_eq idx.2 catalogKeys_4_len; omega); unfold keyN at h; rw [(align_pack_4 idx).1] at h; exact h)).2 v)
      dWits
      (fun idx => by
        have hlt : 53 + idx.1 < 23790 := by have := lt_of_lt_of_eq idx.2 catalogKeys_5_len; omega
        have hsp := keyGeomAt_spec (53 + idx.1) hlt
        have hap := align_pack_5 idx
        have hn5 : (keyGeomAt (53 + idx.1)).n = 5 := by rw [hsp.2.1, hap.1]
        have hd := hsp.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
        rw [hn5, hsp.2.2.1, hsp.2.2.2.1, hap.2.1, hap.2.2.1] at hd; exact hd)
    have hD56 := degree_sum_zero_order hΔ hreg hQ (n := 5) (lo_n := 53) (lo_n1 := 729) (by omega) (by omega)
      (catalogKeys reps5) (catalogKeys reps6) catalog_partition_5.1 catalog_partition_5.2.1 catalog_partition_5.2.2.1
      catalog_partition_6.1 ⟨catalog_partition_6.2.1, catalog_partition_6.2.2.1, catalog_partition_6.2.2.2.1⟩
      keyPackTree (fun idx => ⟨(align_pack_5 idx).1, (align_pack_5 idx).2.1, (align_pack_5 idx).2.2.1⟩)
      keyPack_n_range_5 wD wDSumTree wDSymTree
      (fun idx => (sound_checkDSymEntry (by omega) (by omega) wDSumTree wDSymTree wDRaw (align_pack_5 idx).2.2.2.2.2
        (by have h := hWD_all (53 + idx.1) (by have := lt_of_lt_of_eq idx.2 catalogKeys_5_len; omega); unfold keyN at h; rw [(align_pack_5 idx).1] at h; exact h)).1)
      (fun idx v => (sound_checkDSymEntry (by omega) (by omega) wDSumTree wDSymTree wDRaw (align_pack_5 idx).2.2.2.2.2
        (by have h := hWD_all (53 + idx.1) (by have := lt_of_lt_of_eq idx.2 catalogKeys_5_len; omega); unfold keyN at h; rw [(align_pack_5 idx).1] at h; exact h)).2 v)
      dWits
      (fun idx => by
        have hlt : 729 + idx.1 < 23790 := by have := lt_of_lt_of_eq idx.2 catalogKeys_6_len; omega
        have hsp := keyGeomAt_spec (729 + idx.1) hlt
        have hap := align_pack_6 idx
        have hn6 : (keyGeomAt (729 + idx.1)).n = 6 := by rw [hsp.2.1, hap.1]
        have hd := hsp.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
        rw [hn6, hsp.2.2.1, hsp.2.2.2.1, hap.2.1, hap.2.2.1] at hd; exact hd)
    rw [sum_range_23790_split]
    have h2 : (∑ i : Fin 1, (((dChild (0 + i.1) : ℝ) / ((keyPackTree.get4 0 (0 + i.1) >>> 33 : ℕ) : ℝ)) - (dParent (0 + i.1) : ℝ)) * Y_key (0 + i.1)) =
        -(∑ idx : Fin (catalogKeys reps2).length, ((wDSumTree.get3 (0 : ℤ) (0 + idx.1) : ℤ) : ℝ) * Y G Δ Q 2 ((catalogKeys reps2).get idx).1 ((catalogKeys reps2).get idx).2) := by
      rw [← Finset.sum_neg_distrib]
      refine (Fintype.sum_equiv (finCongr catalogKeys_2_len) _ _ fun idx => ?_).symm; symm; simp only [finCongr_apply, Fin.val_cast]
      have hlt : 0 + idx.1 < 23790 := by have := lt_of_lt_of_eq idx.2 catalogKeys_2_len; omega
      have hlt729 : idx.1 < 729 := by have := lt_of_lt_of_eq idx.2 catalogKeys_2_len; omega
      have hsp := keyGeomAt_spec (0 + idx.1) hlt; have hap := align_pack_2 idx
      dsimp only [dChild, dParent, Y_key]
      rw [hsp.2.1, hap.1, hap.2.1, hap.2.2.1]
      simp [hlt729]
    have h3 : (∑ i : Fin 5, (((dChild (1 + i.1) : ℝ) / ((keyPackTree.get4 0 (1 + i.1) >>> 33 : ℕ) : ℝ)) - (dParent (1 + i.1) : ℝ)) * Y_key (1 + i.1)) =
        (∑ idx : Fin (catalogKeys reps3).length, ((evalDChildList 2 wDSymTree ((catalogKeys reps3).get idx).1 0 (dWits (1 + idx.1)) : ℝ) / (autCount 3 ((catalogKeys reps3).get idx).1 ((catalogKeys reps3).get idx).2 : ℝ)) * Y G Δ Q 3 ((catalogKeys reps3).get idx).1 ((catalogKeys reps3).get idx).2) -
        (∑ idx : Fin (catalogKeys reps3).length, ((wDSumTree.get3 (0 : ℤ) (1 + idx.1) : ℤ) : ℝ) * Y G Δ Q 3 ((catalogKeys reps3).get idx).1 ((catalogKeys reps3).get idx).2) := by
      rw [← Finset.sum_sub_distrib]
      refine (Fintype.sum_equiv (finCongr catalogKeys_3_len) _ _ fun idx => ?_).symm; symm; simp only [finCongr_apply, Fin.val_cast]
      have hlt : 1 + idx.1 < 23790 := by have := lt_of_lt_of_eq idx.2 catalogKeys_3_len; omega
      have hlt729 : 1 + idx.1 < 729 := by have := lt_of_lt_of_eq idx.2 catalogKeys_3_len; omega
      have hsp := keyGeomAt_spec (1 + idx.1) hlt; have hap := align_pack_3 idx
      dsimp only [dChild, dParent, dWits, Y_key]
      rw [hsp.2.1, hsp.2.2.1, hap.1, hap.2.1, hap.2.2.1, hap.2.2.2.1]
      simp only [show 3 ≥ 3 by omega, hlt729, ↓reduceIte, show 3 - 1 = 2 by rfl]; ring
    have h4 : (∑ i : Fin 47, (((dChild (6 + i.1) : ℝ) / ((keyPackTree.get4 0 (6 + i.1) >>> 33 : ℕ) : ℝ)) - (dParent (6 + i.1) : ℝ)) * Y_key (6 + i.1)) =
        (∑ idx : Fin (catalogKeys reps4).length, ((evalDChildList 3 wDSymTree ((catalogKeys reps4).get idx).1 0 (dWits (6 + idx.1)) : ℝ) / (autCount 4 ((catalogKeys reps4).get idx).1 ((catalogKeys reps4).get idx).2 : ℝ)) * Y G Δ Q 4 ((catalogKeys reps4).get idx).1 ((catalogKeys reps4).get idx).2) -
        (∑ idx : Fin (catalogKeys reps4).length, ((wDSumTree.get3 (0 : ℤ) (6 + idx.1) : ℤ) : ℝ) * Y G Δ Q 4 ((catalogKeys reps4).get idx).1 ((catalogKeys reps4).get idx).2) := by
      rw [← Finset.sum_sub_distrib]
      refine (Fintype.sum_equiv (finCongr catalogKeys_4_len) _ _ fun idx => ?_).symm; symm; simp only [finCongr_apply, Fin.val_cast]
      have hlt : 6 + idx.1 < 23790 := by have := lt_of_lt_of_eq idx.2 catalogKeys_4_len; omega
      have hlt729 : 6 + idx.1 < 729 := by have := lt_of_lt_of_eq idx.2 catalogKeys_4_len; omega
      have hsp := keyGeomAt_spec (6 + idx.1) hlt; have hap := align_pack_4 idx
      dsimp only [dChild, dParent, dWits, Y_key]
      rw [hsp.2.1, hsp.2.2.1, hap.1, hap.2.1, hap.2.2.1, hap.2.2.2.1]
      simp only [show 4 ≥ 3 by omega, hlt729, ↓reduceIte, show 4 - 1 = 3 by rfl]; ring
    have h5 : (∑ i : Fin 676, (((dChild (53 + i.1) : ℝ) / ((keyPackTree.get4 0 (53 + i.1) >>> 33 : ℕ) : ℝ)) - (dParent (53 + i.1) : ℝ)) * Y_key (53 + i.1)) =
        (∑ idx : Fin (catalogKeys reps5).length, ((evalDChildList 4 wDSymTree ((catalogKeys reps5).get idx).1 0 (dWits (53 + idx.1)) : ℝ) / (autCount 5 ((catalogKeys reps5).get idx).1 ((catalogKeys reps5).get idx).2 : ℝ)) * Y G Δ Q 5 ((catalogKeys reps5).get idx).1 ((catalogKeys reps5).get idx).2) -
        (∑ idx : Fin (catalogKeys reps5).length, ((wDSumTree.get3 (0 : ℤ) (53 + idx.1) : ℤ) : ℝ) * Y G Δ Q 5 ((catalogKeys reps5).get idx).1 ((catalogKeys reps5).get idx).2) := by
      rw [← Finset.sum_sub_distrib]
      refine (Fintype.sum_equiv (finCongr catalogKeys_5_len) _ _ fun idx => ?_).symm; symm; simp only [finCongr_apply, Fin.val_cast]
      have hlt : 53 + idx.1 < 23790 := by have := lt_of_lt_of_eq idx.2 catalogKeys_5_len; omega
      have hlt729 : 53 + idx.1 < 729 := by have := lt_of_lt_of_eq idx.2 catalogKeys_5_len; omega
      have hsp := keyGeomAt_spec (53 + idx.1) hlt; have hap := align_pack_5 idx
      dsimp only [dChild, dParent, dWits, Y_key]
      rw [hsp.2.1, hsp.2.2.1, hap.1, hap.2.1, hap.2.2.1, hap.2.2.2.1]
      simp only [show 5 ≥ 3 by omega, hlt729, ↓reduceIte, show 5 - 1 = 4 by rfl]; ring
    have h6 : (∑ i : Fin 23061, (((dChild (729 + i.1) : ℝ) / ((keyPackTree.get4 0 (729 + i.1) >>> 33 : ℕ) : ℝ)) - (dParent (729 + i.1) : ℝ)) * Y_key (729 + i.1)) =
        (∑ idx : Fin (catalogKeys reps6).length, ((evalDChildList 5 wDSymTree ((catalogKeys reps6).get idx).1 0 (dWits (729 + idx.1)) : ℝ) / (autCount 6 ((catalogKeys reps6).get idx).1 ((catalogKeys reps6).get idx).2 : ℝ)) * Y G Δ Q 6 ((catalogKeys reps6).get idx).1 ((catalogKeys reps6).get idx).2) := by
      refine (Fintype.sum_equiv (finCongr catalogKeys_6_len) _ _ fun idx => ?_).symm; symm; simp only [finCongr_apply, Fin.val_cast]
      have hlt : 729 + idx.1 < 23790 := by have := lt_of_lt_of_eq idx.2 catalogKeys_6_len; omega
      have hge729 : ¬ (729 + idx.1 < 729) := by omega
      have hsp := keyGeomAt_spec (729 + idx.1) hlt; have hap := align_pack_6 idx
      dsimp only [dChild, dParent, dWits, Y_key]
      rw [hsp.2.1, hsp.2.2.1, hap.1, hap.2.1, hap.2.2.1, hap.2.2.2.1]
      simp only [show 6 ≥ 3 by omega, hge729, ↓reduceIte, show 6 - 1 = 5 by rfl, Int.cast_zero, sub_zero]
    rw [h2, h3, h4, h5, h6]
    linarith [hD23, hD34, hD45, hD56]
  -- 3. Prove `hLU_nonpos` (either identically zero for section `H`, or via `attach_sum_nonpos_order` for `P1..P4`)!
  have hLU_nonpos :
      (∑ k ∈ Finset.range 23790,
        ((luParent k : ℝ) - ((luChild k : ℝ) / ((keyPackTree.get4 0 k >>> 33 : ℕ) : ℝ))) * Y_key k) ≤ 0 := by
    rcases hLU_mode with hzero | ⟨⟨hL, hU⟩, hLU_all⟩
    · apply le_of_eq
      apply Finset.sum_eq_zero; intro k _
      have h1 : luParent k = 0 := by dsimp [luParent]; split_ifs <;> [exact (hzero k).1; rfl]
      have h2 : luChild k = 0 := by
        dsimp [luChild]; split_ifs
        · exact evalLUChildList_zero wLUAttTree (fun kp => (hzero kp).2) _
        · rfl
      rw [h1, h2]; simp
    · let pL : ℕ → ℕ := fun kp => pLTree.get2 0 kp
      let pU : ℕ → ℕ := fun kp => pUTree.get2 0 kp
      have hLU_self : ∀ kp < 53, wLUSelfTree.get2 0 kp = (((pL kp : ℤ) * (L_num : ℤ) - (pU kp : ℤ) * (U_num : ℤ)) * 4000) := by
        intro kp hkp
        have h := hLU_all kp hkp; unfold checkLUEntry at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact h.1
      have hLU_att : ∀ kp < 53, wLUAttTree.get2 0 kp = 2 * (((keyPackTree.get4 0 kp) >>> 33 : ℕ) : ℤ) * (((pL kp : ℤ) - (pU kp : ℤ)) * 2000000) := by
        intro kp hkp
        have h := hLU_all kp hkp; unfold checkLUEntry at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact h.2
      have hLU24 := attach_sum_nonpos_order hΔ hreg hQ (n := 2) (lo_n := 0) (lo_n2 := 6) (L_num := L_num) (U_num := U_num)
        (by omega) (by omega) hL hU
        (catalogKeys reps2) (catalogKeys reps4) catalog_partition_2.1 catalog_partition_2.2.1 catalog_partition_2.2.2.1
        catalog_partition_4.1 ⟨catalog_partition_4.2.1, catalog_partition_4.2.2.1, catalog_partition_4.2.2.2.1⟩
        keyPackTree (fun idx => ⟨(align_pack_2 idx).1, (align_pack_2 idx).2.1, (align_pack_2 idx).2.2.1⟩)
        (fun kp hkp hn => keyPack_n_range_2 kp (by omega) hn) pL pU wLUSelfTree wLUAttTree
        (fun idx => hLU_self (0 + idx.1) (by have := lt_of_lt_of_eq idx.2 catalogKeys_2_len; omega))
        (fun idx => by
          have h := hLU_att (0 + idx.1) (by have := lt_of_lt_of_eq idx.2 catalogKeys_2_len; omega)
          rw [(align_pack_2 idx).2.2.2.1] at h; exact h)
        luWits
        (fun idx => by
          have hlt : 6 + idx.1 < 23790 := by have := lt_of_lt_of_eq idx.2 catalogKeys_4_len; omega
          have hsp := keyGeomAt_spec (6 + idx.1) hlt; have hap := align_pack_4 idx
          have hn4 : (keyGeomAt (6 + idx.1)).n = 4 := by rw [hsp.2.1, hap.1]
          have hl := hsp.2.2.2.2.2.2.2.2.2.2.2.2 (by omega)
          rw [hn4, hsp.2.2.1, hsp.2.2.2.1, hap.2.1, hap.2.2.1] at hl; exact hl)
      have hLU35 := attach_sum_nonpos_order hΔ hreg hQ (n := 3) (lo_n := 1) (lo_n2 := 53) (L_num := L_num) (U_num := U_num)
        (by omega) (by omega) hL hU
        (catalogKeys reps3) (catalogKeys reps5) catalog_partition_3.1 catalog_partition_3.2.1 catalog_partition_3.2.2.1
        catalog_partition_5.1 ⟨catalog_partition_5.2.1, catalog_partition_5.2.2.1, catalog_partition_5.2.2.2.1⟩
        keyPackTree (fun idx => ⟨(align_pack_3 idx).1, (align_pack_3 idx).2.1, (align_pack_3 idx).2.2.1⟩)
        (fun kp hkp hn => keyPack_n_range_3 kp (by omega) hn) pL pU wLUSelfTree wLUAttTree
        (fun idx => hLU_self (1 + idx.1) (by have := lt_of_lt_of_eq idx.2 catalogKeys_3_len; omega))
        (fun idx => by
          have h := hLU_att (1 + idx.1) (by have := lt_of_lt_of_eq idx.2 catalogKeys_3_len; omega)
          rw [(align_pack_3 idx).2.2.2.1] at h; exact h)
        luWits
        (fun idx => by
          have hlt : 53 + idx.1 < 23790 := by have := lt_of_lt_of_eq idx.2 catalogKeys_5_len; omega
          have hsp := keyGeomAt_spec (53 + idx.1) hlt; have hap := align_pack_5 idx
          have hn5 : (keyGeomAt (53 + idx.1)).n = 5 := by rw [hsp.2.1, hap.1]
          have hl := hsp.2.2.2.2.2.2.2.2.2.2.2.2 (by omega)
          rw [hn5, hsp.2.2.1, hsp.2.2.2.1, hap.2.1, hap.2.2.1] at hl; exact hl)
      have hLU46 := attach_sum_nonpos_order hΔ hreg hQ (n := 4) (lo_n := 6) (lo_n2 := 729) (L_num := L_num) (U_num := U_num)
        (by omega) (by omega) hL hU
        (catalogKeys reps4) (catalogKeys reps6) catalog_partition_4.1 catalog_partition_4.2.1 catalog_partition_4.2.2.1
        catalog_partition_6.1 ⟨catalog_partition_6.2.1, catalog_partition_6.2.2.1, catalog_partition_6.2.2.2.1⟩
        keyPackTree (fun idx => ⟨(align_pack_4 idx).1, (align_pack_4 idx).2.1, (align_pack_4 idx).2.2.1⟩)
        (fun kp hkp hn => keyPack_n_range_4 kp (by omega) hn) pL pU wLUSelfTree wLUAttTree
        (fun idx => hLU_self (6 + idx.1) (by have := lt_of_lt_of_eq idx.2 catalogKeys_4_len; omega))
        (fun idx => by
          have h := hLU_att (6 + idx.1) (by have := lt_of_lt_of_eq idx.2 catalogKeys_4_len; omega)
          rw [(align_pack_4 idx).2.2.2.1] at h; exact h)
        luWits
        (fun idx => by
          have hlt : 729 + idx.1 < 23790 := by have := lt_of_lt_of_eq idx.2 catalogKeys_6_len; omega
          have hsp := keyGeomAt_spec (729 + idx.1) hlt; have hap := align_pack_6 idx
          have hn6 : (keyGeomAt (729 + idx.1)).n = 6 := by rw [hsp.2.1, hap.1]
          have hl := hsp.2.2.2.2.2.2.2.2.2.2.2.2 (by omega)
          rw [hn6, hsp.2.2.1, hsp.2.2.2.1, hap.2.1, hap.2.2.1] at hl; exact hl)
      rw [sum_range_23790_split]
      have h2 : (∑ i : Fin 1, ((luParent (0 + i.1) : ℝ) - ((luChild (0 + i.1) : ℝ) / ((keyPackTree.get4 0 (0 + i.1) >>> 33 : ℕ) : ℝ))) * Y_key (0 + i.1)) =
          (∑ idx : Fin (catalogKeys reps2).length, ((wLUSelfTree.get2 (0 : ℤ) (0 + idx.1) : ℤ) : ℝ) * Y G Δ Q 2 ((catalogKeys reps2).get idx).1 ((catalogKeys reps2).get idx).2) := by
        refine (Fintype.sum_equiv (finCongr catalogKeys_2_len) _ _ fun idx => ?_).symm; symm; simp only [finCongr_apply, Fin.val_cast]
        have hlt : 0 + idx.1 < 23790 := by have := lt_of_lt_of_eq idx.2 catalogKeys_2_len; omega
        have hlt53 : idx.1 < 53 := by have := lt_of_lt_of_eq idx.2 catalogKeys_2_len; omega
        have hsp := keyGeomAt_spec (0 + idx.1) hlt; have hap := align_pack_2 idx
        dsimp only [luChild, luParent, Y_key]
        rw [hsp.2.1, hap.1, hap.2.1, hap.2.2.1]
        simp [hlt53]
      have h3 : (∑ i : Fin 5, ((luParent (1 + i.1) : ℝ) - ((luChild (1 + i.1) : ℝ) / ((keyPackTree.get4 0 (1 + i.1) >>> 33 : ℕ) : ℝ))) * Y_key (1 + i.1)) =
          (∑ idx : Fin (catalogKeys reps3).length, ((wLUSelfTree.get2 (0 : ℤ) (1 + idx.1) : ℤ) : ℝ) * Y G Δ Q 3 ((catalogKeys reps3).get idx).1 ((catalogKeys reps3).get idx).2) := by
        refine (Fintype.sum_equiv (finCongr catalogKeys_3_len) _ _ fun idx => ?_).symm; symm; simp only [finCongr_apply, Fin.val_cast]
        have hlt : 1 + idx.1 < 23790 := by have := lt_of_lt_of_eq idx.2 catalogKeys_3_len; omega
        have hlt53 : 1 + idx.1 < 53 := by have := lt_of_lt_of_eq idx.2 catalogKeys_3_len; omega
        have hsp := keyGeomAt_spec (1 + idx.1) hlt; have hap := align_pack_3 idx
        dsimp only [luChild, luParent, Y_key]
        rw [hsp.2.1, hap.1, hap.2.1, hap.2.2.1]
        simp [hlt53]
      have h4 : (∑ i : Fin 47, ((luParent (6 + i.1) : ℝ) - ((luChild (6 + i.1) : ℝ) / ((keyPackTree.get4 0 (6 + i.1) >>> 33 : ℕ) : ℝ))) * Y_key (6 + i.1)) =
          (∑ idx : Fin (catalogKeys reps4).length, ((wLUSelfTree.get2 (0 : ℤ) (6 + idx.1) : ℤ) : ℝ) * Y G Δ Q 4 ((catalogKeys reps4).get idx).1 ((catalogKeys reps4).get idx).2) -
          (∑ idx : Fin (catalogKeys reps4).length, ((evalLUChildList wLUAttTree (luWits (6 + idx.1)) : ℝ) / (autCount 4 ((catalogKeys reps4).get idx).1 ((catalogKeys reps4).get idx).2 : ℝ)) * Y G Δ Q 4 ((catalogKeys reps4).get idx).1 ((catalogKeys reps4).get idx).2) := by
        rw [← Finset.sum_sub_distrib]
        refine (Fintype.sum_equiv (finCongr catalogKeys_4_len) _ _ fun idx => ?_).symm; symm; simp only [finCongr_apply, Fin.val_cast]
        have hlt : 6 + idx.1 < 23790 := by have := lt_of_lt_of_eq idx.2 catalogKeys_4_len; omega
        have hlt53 : 6 + idx.1 < 53 := by have := lt_of_lt_of_eq idx.2 catalogKeys_4_len; omega
        have hsp := keyGeomAt_spec (6 + idx.1) hlt; have hap := align_pack_4 idx
        dsimp only [luChild, luParent, luWits, Y_key]
        rw [hsp.2.1, hap.1, hap.2.1, hap.2.2.1, hap.2.2.2.1]
        simp only [show 4 ≥ 4 by omega, hlt53, ↓reduceIte]; ring
      have h5 : (∑ i : Fin 676, ((luParent (53 + i.1) : ℝ) - ((luChild (53 + i.1) : ℝ) / ((keyPackTree.get4 0 (53 + i.1) >>> 33 : ℕ) : ℝ))) * Y_key (53 + i.1)) =
          -(∑ idx : Fin (catalogKeys reps5).length, ((evalLUChildList wLUAttTree (luWits (53 + idx.1)) : ℝ) / (autCount 5 ((catalogKeys reps5).get idx).1 ((catalogKeys reps5).get idx).2 : ℝ)) * Y G Δ Q 5 ((catalogKeys reps5).get idx).1 ((catalogKeys reps5).get idx).2) := by
        rw [← Finset.sum_neg_distrib]
        refine (Fintype.sum_equiv (finCongr catalogKeys_5_len) _ _ fun idx => ?_).symm; symm; simp only [finCongr_apply, Fin.val_cast]
        have hlt : 53 + idx.1 < 23790 := by have := lt_of_lt_of_eq idx.2 catalogKeys_5_len; omega
        have hge53 : ¬ (53 + idx.1 < 53) := by omega
        have hsp := keyGeomAt_spec (53 + idx.1) hlt; have hap := align_pack_5 idx
        dsimp only [luChild, luParent, luWits, Y_key]
        rw [hsp.2.1, hap.1, hap.2.1, hap.2.2.1, hap.2.2.2.1]
        simp only [show 5 ≥ 4 by omega, hge53, ↓reduceIte, Int.cast_zero, zero_sub, neg_mul]
      have h6 : (∑ i : Fin 23061, ((luParent (729 + i.1) : ℝ) - ((luChild (729 + i.1) : ℝ) / ((keyPackTree.get4 0 (729 + i.1) >>> 33 : ℕ) : ℝ))) * Y_key (729 + i.1)) =
          -(∑ idx : Fin (catalogKeys reps6).length, ((evalLUChildList wLUAttTree (luWits (729 + idx.1)) : ℝ) / (autCount 6 ((catalogKeys reps6).get idx).1 ((catalogKeys reps6).get idx).2 : ℝ)) * Y G Δ Q 6 ((catalogKeys reps6).get idx).1 ((catalogKeys reps6).get idx).2) := by
        rw [← Finset.sum_neg_distrib]
        refine (Fintype.sum_equiv (finCongr catalogKeys_6_len) _ _ fun idx => ?_).symm; symm; simp only [finCongr_apply, Fin.val_cast]
        have hlt : 729 + idx.1 < 23790 := by have := lt_of_lt_of_eq idx.2 catalogKeys_6_len; omega
        have hge53 : ¬ (729 + idx.1 < 53) := by omega
        have hsp := keyGeomAt_spec (729 + idx.1) hlt; have hap := align_pack_6 idx
        dsimp only [luChild, luParent, luWits, Y_key]
        rw [hsp.2.1, hap.1, hap.2.1, hap.2.2.1, hap.2.2.2.1]
        simp only [show 6 ≥ 4 by omega, hge53, ↓reduceIte, Int.cast_zero, zero_sub, neg_mul]
      rw [h2, h3, h4, h5, h6]
      linarith [hLU24, hLU35, hLU46]
  -- 4. Prove `hS_nonneg` via `sound_all_s_transpose` + `hPSD_all`!
  have hS_nonneg : 0 ≤ ∑ k ∈ Finset.range 23790, (sTerm k : ℝ) * Y_key k := by
    have htr := sound_all_s_transpose (G := G) (Δ := Δ) (Q := Q) hQ cBlkTree
    dsimp only at htr
    rw [← htr]
    apply List.sum_nonneg
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨rb, hrb, rfl⟩
    exact hPSD_all rb hrb
  -- 5. Extract `hKeyNonneg` and `hDefMargin` from `hKey_all`!
  have hKeyNonneg : ∀ k < 23790,
      0 ≤ momTerm k + ((keyPackTree.get4 0 k >>> 33 : ℕ) : ℤ) * (luParent k - dParent k - sTerm k) +
          dChild k - luChild k := by
    intro k hk
    have hck := hKey_all k hk
    unfold checkSectionKey at hck
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
    rw [← hscaled_eq k hk]
    exact hck.1.1.1
  have hDefMargin : ∀ k ∈ ({1, 3, 4, 5} : Finset ℕ),
      ((keyPackTree.get4 0 k >>> 33 : ℕ) : ℤ) * unit ≤
        (momTerm k + ((keyPackTree.get4 0 k >>> 33 : ℕ) : ℤ) * (luParent k - dParent k - sTerm k) +
          dChild k - luChild k) * marginDenom := by
    intro k hk
    have hklt : k < 23790 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega
    have hck := hKey_all k hklt
    have hsp := keyGeomAt_spec k hklt
    unfold checkSectionKey at hck
    dsimp only at hck
    simp only [Bool.and_eq_true] at hck
    have hdef : (((keyGeomAt k).k == 1) || ((keyGeomAt k).k == 3) || ((keyGeomAt k).k == 4) || ((keyGeomAt k).k == 5)) = true := by
      rw [hsp.1]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl <;> decide
    have hdm := hck.1.2
    simp only [hdef, ↓reduceIte, decide_eq_true_eq] at hdm
    rw [hsp.2.2.2.2.1, hscaled_eq k hklt] at hdm
    exact hdm
  exact sound_section_master hΔ hreg hQ hpos keyPackTree unit marginDenom hunit hmd pw
    momTerm dParent dChild luParent luChild sTerm Y_key (fun _ => rfl)
    def_keys_ok keyPack_aut_pos hMom hD_zero hLU_nonpos hS_nonneg hKeyNonneg hDefMargin

/-- Rewrite `evalPolyWeights G Δ Q pw` as a single average over `e ∈ Q` of a degree-2 polynomial
in `(t_edge G Δ e, m_edge G Δ e, Q.card / Δ²)`. -/
lemma evalPolyWeights_eq_avg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (Q : Finset (Sym2 V))
    (pw : PolyWeights) :
    evalPolyWeights G Δ Q pw =
      (∑ e ∈ Q,
        let t := t_edge G Δ e; let m := m_edge G Δ e; let s := (Q.card : ℝ) / (Δ : ℝ) ^ 2
        (pw.w1 : ℝ) + (pw.wt : ℝ) * t + (pw.wm : ℝ) * (2 * m) + (pw.ws : ℝ) * (2 * s) +
        (pw.wtt : ℝ) * (t * t) + (pw.wmt : ℝ) * (2 * (m * t)) + (pw.wst : ℝ) * (2 * (s * t)) +
        (pw.wmm : ℝ) * (4 * (m * m)) + (pw.wms : ℝ) * (4 * (m * s)) + (pw.wss : ℝ) * (4 * (s * s))) /
      (Q.card : ℝ) := by
  unfold evalPolyWeights
  dsimp only [MomentWord.denom, MomentWord.evalEdge]
  simp only [Nat.cast_one, Nat.cast_ofNat, ← mul_div_assoc, ← add_div]
  congr 1
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro e _; ring

/-- Deduce the first-moment bound (`hFirst`) from `shared_section_from_shards` + exact polynomial identity. -/
lemma exact_sec_H_of_poly {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} {Q : Finset (Sym2 V)}
    (hpos : 0 < Q.card) (unit : ℤ) (hunit : 0 < unit) (pw : PolyWeights)
    (hbound : ((unit : ℝ) / (100 : ℝ)) * deltaQ Δ Q ≤ evalPolyWeights G Δ Q pw)
    (hpoly : ∀ t m s : ℝ,
      (pw.w1 : ℝ) + (pw.wt : ℝ) * t + (pw.wm : ℝ) * (2 * m) + (pw.ws : ℝ) * (2 * s) +
      (pw.wtt : ℝ) * (t * t) + (pw.wmt : ℝ) * (2 * (m * t)) + (pw.wst : ℝ) * (2 * (s * t)) +
      (pw.wmm : ℝ) * (4 * (m * m)) + (pw.wms : ℝ) * (4 * (m * s)) + (pw.wss : ℝ) * (4 * (s * s)) =
      (unit : ℝ) * (1 / 2 + (t + m) - s)) :
    (1 / 2 : ℝ) + (∑ e ∈ Q, g_edge G Δ e) / (Q.card : ℝ) - (Q.card : ℝ) / (Δ : ℝ) ^ 2 ≥
      deltaQ Δ Q / 100 := by
  have hqpos : (0 : ℝ) < (Q.card : ℝ) := by positivity
  have hupos : (0 : ℝ) < (unit : ℝ) := Int.cast_pos.mpr hunit
  have heval : evalPolyWeights G Δ Q pw =
      (unit : ℝ) * ((1 / 2 : ℝ) + (∑ e ∈ Q, g_edge G Δ e) / (Q.card : ℝ) - (Q.card : ℝ) / (Δ : ℝ) ^ 2) := by
    rw [evalPolyWeights_eq_avg]
    have hsum : ∑ e ∈ Q,
        (let t := t_edge G Δ e; let m := m_edge G Δ e; let s := (Q.card : ℝ) / (Δ : ℝ) ^ 2
        (pw.w1 : ℝ) + (pw.wt : ℝ) * t + (pw.wm : ℝ) * (2 * m) + (pw.ws : ℝ) * (2 * s) +
        (pw.wtt : ℝ) * (t * t) + (pw.wmt : ℝ) * (2 * (m * t)) + (pw.wst : ℝ) * (2 * (s * t)) +
        (pw.wmm : ℝ) * (4 * (m * m)) + (pw.wms : ℝ) * (4 * (m * s)) + (pw.wss : ℝ) * (4 * (s * s))) =
        (unit : ℝ) * ((Q.card : ℝ) * (1 / 2 - (Q.card : ℝ) / (Δ : ℝ) ^ 2) + ∑ e ∈ Q, g_edge G Δ e) := by
      have h1 : ∀ e ∈ Q,
          (let t := t_edge G Δ e; let m := m_edge G Δ e; let s := (Q.card : ℝ) / (Δ : ℝ) ^ 2
          (pw.w1 : ℝ) + (pw.wt : ℝ) * t + (pw.wm : ℝ) * (2 * m) + (pw.ws : ℝ) * (2 * s) +
          (pw.wtt : ℝ) * (t * t) + (pw.wmt : ℝ) * (2 * (m * t)) + (pw.wst : ℝ) * (2 * (s * t)) +
          (pw.wmm : ℝ) * (4 * (m * m)) + (pw.wms : ℝ) * (4 * (m * s)) + (pw.wss : ℝ) * (4 * (s * s))) =
          (unit : ℝ) * ((1 / 2 - (Q.card : ℝ) / (Δ : ℝ) ^ 2) + g_edge G Δ e) := by
        intro e _
        have hp := hpoly (t_edge G Δ e) (m_edge G Δ e) ((Q.card : ℝ) / (Δ : ℝ) ^ 2)
        dsimp only; rw [hp]; unfold g_edge; ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hsum]; field_simp; ring
  rw [heval] at hbound
  have hmul : (unit : ℝ) * (deltaQ Δ Q / 100) ≤
      (unit : ℝ) * ((1 / 2 : ℝ) + (∑ e ∈ Q, g_edge G Δ e) / (Q.card : ℝ) - (Q.card : ℝ) / (Δ : ℝ) ^ 2) := by
    linarith
  exact le_of_mul_le_mul_left hmul hupos

/-- Deduce a second-moment interval bound (`hSecond i`) from `shared_section_from_shards` + exact
polynomial identity + `B`-price nonnegativity! -/
lemma exact_sec_P_of_poly {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hreg : ∀ z : V, G.degree z = Δ) {Q : Finset (Sym2 V)}
    (hQ : Q ⊆ G.edgeFinset) (hpos : 0 < Q.card)
    (hFirst :
      (1 / 2 : ℝ) + (∑ e ∈ Q, g_edge G Δ e) / (Q.card : ℝ) - (Q.card : ℝ) / (Δ : ℝ) ^ 2 ≥
      deltaQ Δ Q / 100)
    (L U lam aU b0 b1 b2 b3 : ℝ)
    (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3)
    (hL : L ≤ (Q.card : ℝ) / (Δ : ℝ) ^ 2) (hU : (Q.card : ℝ) / (Δ : ℝ) ^ 2 ≤ U)
    (unit : ℤ) (hunit : 0 < unit) (pw : PolyWeights)
    (hbound : ((unit : ℝ) / (12000 : ℝ)) * deltaQ Δ Q ≤ evalPolyWeights G Δ Q pw)
    (hpoly : ∀ t m s : ℝ,
      let a := aU + lam * (s - U)
      let x := 1 / 2 + m + t / 2
      (pw.w1 : ℝ) + (pw.wt : ℝ) * t + (pw.wm : ℝ) * (2 * m) + (pw.ws : ℝ) * (2 * s) +
      (pw.wtt : ℝ) * (t * t) + (pw.wmt : ℝ) * (2 * (m * t)) + (pw.wst : ℝ) * (2 * (s * t)) +
      (pw.wmm : ℝ) * (4 * (m * m)) + (pw.wms : ℝ) * (4 * (m * s)) + (pw.wss : ℝ) * (4 * (s * s)) =
      (unit : ℝ) * (x - s - 2 * (x - a) ^ 2 + (a - s) ^ 2 / U) -
      4000000 * (b0 * (s - L) * (U - s) + b1 * (U - s) * (t + m) +
        b2 * (U - s) * (1 / 2 + (t + m) - s) + b3 * (s - L) * (1 / 2 + (t + m) - s))) :
    let σ : ℝ := (Q.card : ℝ) / (Δ : ℝ) ^ 2
    let a : ℝ := aU + lam * (σ - U)
    (∑ e ∈ Q, (x_edge G Δ e - σ - 2 * (x_edge G Δ e - a) ^ 2)) / (Q.card : ℝ) +
      (a - σ) ^ 2 / U ≥ deltaQ Δ Q / 12000 := by
  intro σ a
  have hqpos : (0 : ℝ) < (Q.card : ℝ) := by positivity
  have hupos : (0 : ℝ) < (unit : ℝ) := Int.cast_pos.mpr hunit
  have hmax : G.maxDegree ≤ Δ :=
    SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun z => (hreg z).le
  have hδ0 : 0 ≤ deltaQ Δ Q := (lem_defect hΔ hmax hQ hpos).1
  have hA0 : 0 ≤ (1 / 2 : ℝ) + (∑ e ∈ Q, g_edge G Δ e) / (Q.card : ℝ) - σ := by
    dsimp only [σ]; linarith
  have hEg0 : 0 ≤ (∑ e ∈ Q, g_edge G Δ e) / (Q.card : ℝ) := by
    apply div_nonneg _ hqpos.le
    apply Finset.sum_nonneg; intro e _
    induction e with
    | h u v =>
      rw [g_edge_mk]; unfold g_uv
      have hb := g_uv_bounds hΔ hreg u v
      linarith
  have hB0 : 0 ≤ 4000000 * (b0 * (σ - L) * (U - σ) +
      b1 * (U - σ) * ((∑ e ∈ Q, g_edge G Δ e) / (Q.card : ℝ)) +
      b2 * (U - σ) * ((1 / 2 : ℝ) + (∑ e ∈ Q, g_edge G Δ e) / (Q.card : ℝ) - σ) +
      b3 * (σ - L) * ((1 / 2 : ℝ) + (∑ e ∈ Q, g_edge G Δ e) / (Q.card : ℝ) - σ)) := by
    have hsL : 0 ≤ σ - L := by linarith
    have hUs : 0 ≤ U - σ := by linarith
    positivity
  have heval : evalPolyWeights G Δ Q pw =
      (unit : ℝ) * ((∑ e ∈ Q, (x_edge G Δ e - σ - 2 * (x_edge G Δ e - a) ^ 2)) / (Q.card : ℝ) +
        (a - σ) ^ 2 / U) -
      4000000 * (b0 * (σ - L) * (U - σ) +
        b1 * (U - σ) * ((∑ e ∈ Q, g_edge G Δ e) / (Q.card : ℝ)) +
        b2 * (U - σ) * ((1 / 2 : ℝ) + (∑ e ∈ Q, g_edge G Δ e) / (Q.card : ℝ) - σ) +
        b3 * (σ - L) * ((1 / 2 : ℝ) + (∑ e ∈ Q, g_edge G Δ e) / (Q.card : ℝ) - σ)) := by
    rw [evalPolyWeights_eq_avg]
    have hpt : ∀ e ∈ Q,
        (let t := t_edge G Δ e; let m := m_edge G Δ e; let s := (Q.card : ℝ) / (Δ : ℝ) ^ 2
        (pw.w1 : ℝ) + (pw.wt : ℝ) * t + (pw.wm : ℝ) * (2 * m) + (pw.ws : ℝ) * (2 * s) +
        (pw.wtt : ℝ) * (t * t) + (pw.wmt : ℝ) * (2 * (m * t)) + (pw.wst : ℝ) * (2 * (s * t)) +
        (pw.wmm : ℝ) * (4 * (m * m)) + (pw.wms : ℝ) * (4 * (m * s)) + (pw.wss : ℝ) * (4 * (s * s))) =
        (unit : ℝ) * (x_edge G Δ e - σ - 2 * (x_edge G Δ e - a) ^ 2) +
        ((unit : ℝ) * ((a - σ) ^ 2 / U) -
          4000000 * (b0 * (σ - L) * (U - σ) + b2 * (U - σ) * (1 / 2 - σ) + b3 * (σ - L) * (1 / 2 - σ))) -
        (4000000 * (b1 * (U - σ) + b2 * (U - σ) + b3 * (σ - L))) * g_edge G Δ e := by
      intro e _
      have hp := hpoly (t_edge G Δ e) (m_edge G Δ e) σ
      dsimp only [σ, a] at hp ⊢
      rw [hp]; unfold x_edge g_edge; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    field_simp
    ring
  rw [heval] at hbound
  have hmul : (unit : ℝ) * (deltaQ Δ Q / 12000) ≤
      (unit : ℝ) * ((∑ e ∈ Q, (x_edge G Δ e - σ - 2 * (x_edge G Δ e - a) ^ 2)) / (Q.card : ℝ) +
        (a - σ) ^ 2 / U) := by
    linarith
  exact le_of_mul_le_mul_left hmul hupos

end ErdosNesetril

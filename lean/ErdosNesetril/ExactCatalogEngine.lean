module

public import ErdosNesetril.ExactOrbit
import Mathlib.Tactic

@[expose] public section

/-!
# Layer 1 Exact `5/4` Catalog Partition Engine (`ExactCatalogEngine`)

Purely structural (zero `WellFounded.fix`, zero `native_decide`) kernel verifier and
mathematical soundness theorem `sound_catalog_partition` proving that our 142 graph
representatives and 23,790 canonical keys `(n, g, r, aut)` form an exact `S_n`-orbit
partition of `validColoredSet n` for every `n ∈ {2, 3, 4, 5, 6}`:
1. `checkGraphMapRange`: certifies that every connected graph `g < 2^{sizeAt n}` maps via a
   valid packed permutation in `graphMap` to some canonical representative `reps[rid].gRep`.
2. `checkGraphRep`: certifies for each representative `rid`:
   * Every `p ∈ genPerms n` maps `rep.gRep` to an entry in `graphMap` with tag `rid + 1`
     (proving pairwise distinct `S_n`-orbits of all graph representatives in 5 lines!).
   * `rep.auts` equals the exact automorphism subgroup `{p ∈ genPerms n | p·gRep = gRep}`.
   * `rep.redKeys` are strictly increasing, linked submasks of `rep.gRep`, each maximal in its
     `rep.auts`-orbit with exact stabilizer size `a = autCount n rep.gRep r`, and orbit-size
     sum equal to `countLinkedSubmasks n rep.gRep = (linkedRedSet n rep.gRep).card`.
-/

namespace ErdosNesetril

/-! ### Structural Linked-Submask Counter (`countLinkedSubmasks`) -/

/-- Structural recursion (`Nat.rec` on bit position `b`) counting all `r` obtained by
setting a subset of the edges of `g` below bit `b` on top of `acc` such that
`0 < r ∧ isLinkedMask g r = true`. Visits only `2^{|E(g)|}` leaves! -/
def countLinkedSubmasksGo (g : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => if 0 < acc && isLinkedMask g acc then 1 else 0
  | b + 1, acc =>
    if ((g >>> b) &&& 1) == 1 then
      countLinkedSubmasksGo g b acc + countLinkedSubmasksGo g b (acc ||| (1 <<< b))
    else
      countLinkedSubmasksGo g b acc

def countLinkedSubmasks (n g : ℕ) : ℕ :=
  countLinkedSubmasksGo g (sizeAt n) 0

private lemma countLinkedSubmasksGo_eq (g : ℕ) :
    ∀ (b acc : ℕ),
      (∀ k < b, acc.testBit k = false) →
      countLinkedSubmasksGo g b acc =
        ((Finset.range (1 <<< b)).filter (fun r =>
          isSubmask r g = true ∧ 0 < (acc ||| r) ∧ isLinkedMask g (acc ||| r) = true)).card := by
  intro b
  induction b with
  | zero =>
    intro acc _
    unfold countLinkedSubmasksGo
    rw [Nat.shiftLeft_zero, Finset.range_one, Finset.filter_singleton]
    simp only [Nat.or_zero, isSubmask, Nat.zero_and, beq_self_eq_true, true_and, Bool.and_eq_true,
      decide_eq_true_eq]
    split_ifs <;> simp
  | succ b ih =>
    intro acc hacc
    have hacc_lt : ∀ k < b, acc.testBit k = false := fun k hk => hacc k (by omega)
    have hacc_or : ∀ k < b, (acc ||| (1 <<< b)).testBit k = false := by
      intro k hk
      rw [Nat.testBit_or, hacc_lt k hk, Nat.testBit_shiftLeft]
      simp [show ¬ (b ≤ k) by omega]
    let S := (Finset.range (1 <<< (b + 1))).filter (fun r =>
      isSubmask r g = true ∧ 0 < (acc ||| r) ∧ isLinkedMask g (acc ||| r) = true)
    let S0 := (Finset.range (1 <<< b)).filter (fun r =>
      isSubmask r g = true ∧ 0 < (acc ||| r) ∧ isLinkedMask g (acc ||| r) = true)
    let S1 := (Finset.range (1 <<< b)).filter (fun r =>
      isSubmask r g = true ∧ 0 < ((acc ||| (1 <<< b)) ||| r) ∧ isLinkedMask g ((acc ||| (1 <<< b)) ||| r) = true)
    change countLinkedSubmasksGo g (b + 1) acc = S.card
    have hpow : 1 <<< (b + 1) = (1 <<< b) + (1 <<< b) := by
      simp only [Nat.shiftLeft_eq, one_mul, pow_succ]; omega
    have h_or_add : ∀ r < 1 <<< b, (1 <<< b) ||| r = (1 <<< b) + r := by
      intro r hr
      rw [Nat.shiftLeft_eq, one_mul] at hr ⊢
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_or, Nat.testBit_two_pow]
      by_cases hkb : k < b
      · simp only [show b ≠ k by omega, decide_false, Bool.false_or]
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hd : (2 ^ b + r) / 2 ^ k = 2 ^ (b - k) + r / 2 ^ k := by
          have hb : 2 ^ b = 2 ^ k * 2 ^ (b - k) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
          rw [hb, Nat.mul_add_div (by positivity)]
        rw [hd]
        have heven : 2 ^ (b - k) % 2 = 0 := by
          have : 1 ≤ b - k := by omega
          obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le this
          rw [hm, pow_add, pow_one]; omega
        have hmod : (2 ^ (b - k) + r / 2 ^ k) % 2 = (r / 2 ^ k) % 2 := by omega
        rw [Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, hmod]
      · by_cases heq : b = k
        · subst heq; simp only [decide_true, Bool.true_or]
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hd : (2 ^ b + r) / 2 ^ b = 1 := by
            rw [Nat.add_comm, Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hr]
          rw [hd]; rfl
        · simp only [heq, decide_false, Bool.false_or]
          have h1 : (2 ^ b + r) < 2 ^ k := by
            have : 2 ^ (b + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
            rw [pow_succ] at this; omega
          have h2 : r < 2 ^ k := lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) (by omega))
          rw [testBit_false_of_lt_pow h1, testBit_false_of_lt_pow h2]
    have hsub_bit : ∀ r < 1 <<< b,
        isSubmask ((1 <<< b) + r) g = true ↔ g.testBit b = true ∧ isSubmask r g = true := by
      intro r hr
      rw [← h_or_add r hr, isSubmask_iff_testBit, isSubmask_iff_testBit]
      constructor
      · intro h
        refine ⟨h b (by rw [Nat.testBit_or, Nat.testBit_shiftLeft]; simp), fun k hk => h k (by rw [Nat.testBit_or, hk, Bool.or_true])⟩
      · rintro ⟨hgb, hrg⟩ k hk
        rw [Nat.testBit_or, Bool.or_eq_true] at hk
        rcases hk with hb | hrk
        · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
            Nat.testBit_one_eq_true_iff_self_eq_zero] at hb
          have hkb : k = b := by omega
          subst hkb; exact hgb
        · exact hrg k hrk
    unfold countLinkedSubmasksGo
    rw [← nat_testBit_eq_shr_and]
    by_cases hgb : g.testBit b = true
    · simp only [hgb, ↓reduceIte]
      rw [ih acc hacc_lt, ih (acc ||| (1 <<< b)) hacc_or]
      change S0.card + S1.card = S.card
      let T1 := S1.image (fun r => (1 <<< b) + r)
      have hT1_card : T1.card = S1.card := Finset.card_image_of_injective _ (fun x y h => by omega)
      have hdisj : Disjoint S0 T1 := by
        rw [Finset.disjoint_left]
        intro x hx0 hx1
        rw [Finset.mem_filter, Finset.mem_range] at hx0
        rcases Finset.mem_image.mp hx1 with ⟨r, _, rfl⟩
        omega
      have hunion : S = S0 ∪ T1 := by
        ext x
        simp only [Finset.mem_union, S, S0, T1, S1, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hxlt, hsub, hpos, hlink⟩
          by_cases hxb : x < 1 <<< b
          · exact Or.inl ⟨hxb, hsub, hpos, hlink⟩
          · right
            refine ⟨x - (1 <<< b), ⟨by omega, ?_, ?_, ?_⟩, by omega⟩
            · have hlt : x - (1 <<< b) < 1 <<< b := by omega
              have heq : (1 <<< b) + (x - (1 <<< b)) = x := by omega
              rw [← heq] at hsub
              exact ((hsub_bit _ hlt).mp hsub).2
            · have hlt : x - (1 <<< b) < 1 <<< b := by omega
              have heq : (1 <<< b) + (x - (1 <<< b)) = x := by omega
              rw [Nat.or_assoc, h_or_add _ hlt, heq]; exact hpos
            · have hlt : x - (1 <<< b) < 1 <<< b := by omega
              have heq : (1 <<< b) + (x - (1 <<< b)) = x := by omega
              rw [Nat.or_assoc, h_or_add _ hlt, heq]; exact hlink
        · rintro (⟨hxb, hsub, hpos, hlink⟩ | ⟨r, ⟨hrlt, hsub, hpos, hlink⟩, rfl⟩)
          · exact ⟨by omega, hsub, hpos, hlink⟩
          · refine ⟨by omega, (hsub_bit r hrlt).mpr ⟨hgb, hsub⟩, ?_, ?_⟩
            · rwa [Nat.or_assoc, h_or_add r hrlt] at hpos
            · rwa [Nat.or_assoc, h_or_add r hrlt] at hlink
      rw [hunion, Finset.card_union_of_disjoint hdisj, hT1_card]
    · simp only [hgb]
      rw [ih acc hacc_lt]
      change S0.card = S.card
      congr 1
      ext x
      simp only [S0, S, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hxb, h1, h2, h3⟩; exact ⟨by omega, h1, h2, h3⟩
      · rintro ⟨hxlt, hsub, h2, h3⟩
        by_cases hxb : x < 1 <<< b
        · exact ⟨hxb, hsub, h2, h3⟩
        · exfalso
          have hlt : x - (1 <<< b) < 1 <<< b := by omega
          have heq : (1 <<< b) + (x - (1 <<< b)) = x := by omega
          rw [← heq] at hsub
          exact hgb ((hsub_bit _ hlt).mp hsub).1

lemma countLinkedSubmasks_eq {n g : ℕ} :
    countLinkedSubmasks n g = (linkedRedSet n g).card := by
  unfold countLinkedSubmasks linkedRedSet
  rw [countLinkedSubmasksGo_eq g (sizeAt n) 0 (fun _ _ => Nat.zero_testBit _)]
  congr 1; ext r
  simp only [Finset.mem_filter, Finset.mem_range, Nat.zero_or, Bool.and_eq_true, decide_eq_true_eq]
  tauto

/-! ### Ultra-Fast O(1) Bitwise-AND Incremental Linked-Submask Counter (`JoinMasks`) -/

/-- Precomputed 15-entry joined-edge bitmask table for a graph `g` on `≤ 6` vertices:
bit `e` of `m_b` is `1` iff `e < 15 ∧ isJoined g b e = true`. -/
structure JoinMasks where
  m0 : ℕ
  m1 : ℕ
  m2 : ℕ
  m3 : ℕ
  m4 : ℕ
  m5 : ℕ
  m6 : ℕ
  m7 : ℕ
  m8 : ℕ
  m9 : ℕ
  m10 : ℕ
  m11 : ℕ
  m12 : ℕ
  m13 : ℕ
  m14 : ℕ
deriving DecidableEq, Repr

@[inline] def JoinMasks.get (jm : JoinMasks) : ℕ → ℕ
  | 0 => jm.m0 | 1 => jm.m1 | 2 => jm.m2 | 3 => jm.m3 | 4 => jm.m4
  | 5 => jm.m5 | 6 => jm.m6 | 7 => jm.m7 | 8 => jm.m8 | 9 => jm.m9
  | 10 => jm.m10 | 11 => jm.m11 | 12 => jm.m12 | 13 => jm.m13 | _ => jm.m14

def joinedMaskOf (g b : ℕ) : ℕ :=
  (List.range 15).foldl (fun acc e => if isJoined g b e then acc ||| (1 <<< e) else acc) 0

def mkJoinMasks (g : ℕ) : JoinMasks :=
  ⟨joinedMaskOf g 0, joinedMaskOf g 1, joinedMaskOf g 2, joinedMaskOf g 3, joinedMaskOf g 4,
   joinedMaskOf g 5, joinedMaskOf g 6, joinedMaskOf g 7, joinedMaskOf g 8, joinedMaskOf g 9,
   joinedMaskOf g 10, joinedMaskOf g 11, joinedMaskOf g 12, joinedMaskOf g 13, joinedMaskOf g 14⟩

private lemma joinedMaskOf_testBit (g b e : ℕ) (he : e < 15) :
    (joinedMaskOf g b).testBit e = isJoined g b e := by
  have hfold : ∀ (L : List ℕ) (acc : ℕ),
      (L.foldl (fun a x => if isJoined g b x then a ||| (1 <<< x) else a) acc).testBit e =
      (acc.testBit e || L.any (fun x => isJoined g b x && (x == e))) := by
    intro L
    induction L with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, ih, List.any_cons]
      split_ifs with hx
      · have h1x : (1 <<< x).testBit e = (x == e) :=
          Bool.eq_iff_iff.mpr (by rw [testBit_one_shiftLeft_eq, beq_iff_eq, eq_comm])
        rw [Nat.testBit_or, hx, Bool.true_and, h1x]
        cases acc.testBit e <;> cases (x == e) <;> cases xs.any (fun y => isJoined g b y && (y == e)) <;> simp_all
      · simp [Bool.eq_false_iff.mpr hx]
  unfold joinedMaskOf
  rw [hfold, Nat.zero_testBit, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨x, _, hj, hxe⟩ => hxe ▸ hj, fun hj => ⟨e, he, hj, rfl⟩⟩

private lemma mkJoinMasks_get_eq (g b : ℕ) (hb : b < 15) :
    (mkJoinMasks g).get b = joinedMaskOf g b := by
  interval_cases b <;> rfl

/-- Ultra-fast structural linked-submask counter using O(1) incremental bitwise-AND pruning
(`(acc &&& jm.get b) == acc`). Zero calls to `isLinkedMask`! -/
def countLinkedFastGo (g : ℕ) (jm : JoinMasks) : ℕ → ℕ → ℕ
  | 0, acc => if 0 < acc then 1 else 0
  | b + 1, acc =>
    if ((g >>> b) &&& 1) == 1 then
      let withoutB := countLinkedFastGo g jm b acc
      if (acc &&& jm.get b) == acc then
        withoutB + countLinkedFastGo g jm b (acc ||| (1 <<< b))
      else withoutB
    else
      countLinkedFastGo g jm b acc

private lemma and_eq_self_iff_testBit (a m : ℕ) :
    ((a &&& m) == a) = true ↔ ∀ e, a.testBit e = true → m.testBit e = true := by
  rw [beq_iff_eq]
  constructor
  · intro h e ha
    have htb := congrArg (fun x => x.testBit e) h
    rw [Nat.testBit_and, ha, Bool.true_and] at htb
    exact htb
  · intro h
    apply Nat.eq_of_testBit_eq; intro e
    rw [Nat.testBit_and]
    cases ha : a.testBit e
    · simp
    · simp [h e ha]

private lemma countLinkedSubmasksGo_zero_of_unlinked (g : ℕ) :
    ∀ (b acc : ℕ),
      (∃ e f, e < 15 ∧ f < e ∧ acc.testBit e = true ∧ acc.testBit f = true ∧ isJoined g e f = false) →
      countLinkedSubmasksGo g b acc = 0 := by
  intro b
  induction b with
  | zero =>
    rintro acc ⟨e, f, he, hfe, hae, haf, hnj⟩
    unfold countLinkedSubmasksGo
    have hnl : isLinkedMask g acc = false := by
      apply Bool.eq_false_iff.mpr; intro hl
      have h := (isLinkedMask_eq_true_iff g acc).mp hl e he f hfe hae haf
      rw [h] at hnj; exact absurd hnj (by decide)
    simp [hnl]
  | succ b ih =>
    rintro acc ⟨e, f, he, hfe, hae, haf, hnj⟩
    unfold countLinkedSubmasksGo
    split_ifs
    · rw [ih acc ⟨e, f, he, hfe, hae, haf, hnj⟩,
          ih (acc ||| (1 <<< b)) ⟨e, f, he, hfe, by rw [Nat.testBit_or, hae, Bool.true_or],
            by rw [Nat.testBit_or, haf, Bool.true_or], hnj⟩]
    · exact ih acc ⟨e, f, he, hfe, hae, haf, hnj⟩

private lemma countLinkedFastGo_eq_slow (g : ℕ) :
    ∀ (b acc : ℕ), b ≤ 15 → acc < 1 <<< 15 → (∀ k < b, acc.testBit k = false) →
      isLinkedMask g acc = true →
      countLinkedFastGo g (mkJoinMasks g) b acc = countLinkedSubmasksGo g b acc := by
  intro b
  induction b with
  | zero =>
    intro acc _ _ _ hlink
    simp [countLinkedFastGo, countLinkedSubmasksGo, hlink]
  | succ b ih =>
    intro acc hb15 hacc_lt hacc_low hlink
    have hb : b < 15 := by omega
    have hacc_low' : ∀ k < b, acc.testBit k = false := fun k hk => hacc_low k (by omega)
    have hacc_or_lt : acc ||| (1 <<< b) < 1 <<< 15 := by
      change acc ||| (1 <<< b) < 2 ^ 15
      rw [Nat.shiftLeft_eq, one_mul] at hacc_lt
      apply Nat.lt_pow_two_of_testBit; intro k hk
      rw [Nat.testBit_or, testBit_false_of_lt_pow (lt_of_lt_of_le hacc_lt (Nat.pow_le_pow_right (by omega) hk)),
        Bool.false_or]
      apply Bool.eq_false_iff.mpr; intro h; rw [testBit_one_shiftLeft_eq] at h; omega
    have hacc_or_low : ∀ k < b, (acc ||| (1 <<< b)).testBit k = false := by
      intro k hk
      rw [Nat.testBit_or, hacc_low' k hk, Nat.testBit_shiftLeft]
      simp [show ¬ (b ≤ k) by omega]
    unfold countLinkedFastGo countLinkedSubmasksGo
    split_ifs with hgb hok
    · -- `(acc &&& joinedMaskOf g b) == acc`: adding bit `b` keeps `acc ||| (1 <<< b)` linked!
      rw [ih acc (by omega) hacc_lt hacc_low' hlink]
      have hjoin_all : ∀ e, acc.testBit e = true → isJoined g b e = true := by
        intro e hae
        have he15 : e < 15 := by
          by_contra hge
          have hf : acc.testBit e = false := by
            apply testBit_false_of_lt_pow
            rw [Nat.shiftLeft_eq, one_mul] at hacc_lt
            exact lt_of_lt_of_le hacc_lt (Nat.pow_le_pow_right (by omega) (by omega))
          rw [hf] at hae; exact absurd hae (by decide)
        rw [mkJoinMasks_get_eq g b hb] at hok
        have htb := (and_eq_self_iff_testBit acc (joinedMaskOf g b)).mp hok e hae
        rwa [joinedMaskOf_testBit g b e he15] at htb
      have hlink' : isLinkedMask g (acc ||| (1 <<< b)) = true := by
        rw [isLinkedMask_eq_true_iff]
        intro e he15 f hfe hte htf
        rw [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft_eq] at hte htf
        rcases hte with hae | hbe <;> rcases htf with haf | hbf
        · exact (isLinkedMask_eq_true_iff g acc).mp hlink e he15 f hfe hae haf
        · subst hbf; rw [isJoined_symm]; exact hjoin_all e hae
        · subst hbe; exact hjoin_all f haf
        · omega
      rw [ih (acc ||| (1 <<< b)) (by omega) hacc_or_lt hacc_or_low hlink']
    · -- `((acc &&& joinedMaskOf g b) == acc) = false`: some `e` in `acc` is NOT joined to `b`!
      rw [ih acc (by omega) hacc_lt hacc_low' hlink]
      rw [mkJoinMasks_get_eq g b hb] at hok
      have hnot : ¬ (∀ e, acc.testBit e = true → (joinedMaskOf g b).testBit e = true) :=
        fun hall => hok ((and_eq_self_iff_testBit acc (joinedMaskOf g b)).mpr hall)
      push Not at hnot
      rcases hnot with ⟨e, hae, hnj_tb⟩
      have he15 : e < 15 := by
        by_contra hge
        have hf : acc.testBit e = false := by
          apply testBit_false_of_lt_pow
          rw [Nat.shiftLeft_eq, one_mul] at hacc_lt
          exact lt_of_lt_of_le hacc_lt (Nat.pow_le_pow_right (by omega) (by omega))
        rw [hf] at hae; exact absurd hae (by decide)
      have he_gt_b : b < e := by
        by_contra hle
        have hlt : e < b + 1 := by omega
        rw [hacc_low e hlt] at hae; exact absurd hae (by decide)
      have hnj : isJoined g e b = false := by
        rw [isJoined_symm, ← joinedMaskOf_testBit g b e he15]
        exact Bool.eq_false_iff.mpr hnj_tb
      have hzero := countLinkedSubmasksGo_zero_of_unlinked g b (acc ||| (1 <<< b))
        ⟨e, b, he15, he_gt_b, by rw [Nat.testBit_or, hae, Bool.true_or],
          by rw [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft_eq]; right; rfl, hnj⟩
      rw [hzero, Nat.add_zero]
    · exact ih acc (by omega) hacc_lt hacc_low' hlink

lemma countLinkedFast_eq {n g : ℕ} (hn6 : n ≤ 6) :
    countLinkedFastGo g (mkJoinMasks g) (sizeAt n) 0 = (linkedRedSet n g).card := by
  have hsz : sizeAt n ≤ 15 := by unfold sizeAt; interval_cases n <;> decide
  have hl0 : isLinkedMask g 0 = true := by
    rw [isLinkedMask_eq_true_iff]; intro e _ f _ h; simp at h
  rw [countLinkedFastGo_eq_slow g (sizeAt n) 0 hsz (by decide) (fun _ _ => Nat.zero_testBit _) hl0,
      ← countLinkedSubmasks_eq]
  rfl

/-- Fast O(15) linkedness check using precomputed `jm = mkJoinMasks g`. -/
def isLinkedFast (jm : JoinMasks) : ℕ → ℕ → Bool
  | 0, _ => true
  | e + 1, r =>
    let ok := if ((r >>> e) &&& 1) == 1 then (r &&& jm.get e) == r else true
    ok && isLinkedFast jm e r

private lemma isLinkedFast_sound {g r : ℕ} (_hr15 : r < 1 <<< 15) :
    isLinkedFast (mkJoinMasks g) 15 r = true → isLinkedMask g r = true := by
  have hall : ∀ m ≤ 15, isLinkedFast (mkJoinMasks g) m r = true →
      ∀ e < m, r.testBit e = true → ∀ f < 15, r.testBit f = true → isJoined g e f = true := by
    intro m
    induction m with
    | zero => intro _ _ e he; omega
    | succ m ih =>
      intro hm h e he hre f hf hrf
      unfold isLinkedFast at h
      simp only [Bool.and_eq_true] at h
      by_cases hem : e = m
      · subst hem
        have hm1 : (((r >>> e) &&& 1) == 1) = true := by rw [← nat_testBit_eq_shr_and]; exact hre
        have hok := h.1
        simp only [hm1, ↓reduceIte] at hok
        rw [mkJoinMasks_get_eq g e (by omega)] at hok
        have htb := (and_eq_self_iff_testBit r (joinedMaskOf g e)).mp hok f hrf
        rwa [joinedMaskOf_testBit g e f hf] at htb
      · exact ih (by omega) h.2 e (by omega) hre f hf hrf
  intro h
  rw [isLinkedMask_eq_true_iff]
  intro e he f hfe hre hrf
  exact hall 15 le_rfl h e he hre f (by omega) hrf

/-! ### Layer 1 Catalog Structures and Kernel Checkers -/

/-- A connected graph representative of order `n`, its precomputed `JoinMasks`, its automorphism
subgroup `auts ⊆ genPerms n`, and its canonical linked red-mask keys `(r, aut(n, gRep, r))`
(strictly increasing in `r`). -/
structure GraphRep where
  n : ℕ
  gRep : ℕ
  joinMasks : JoinMasks
  auts : List ℕ
  redKeys : List (ℕ × ℕ)
deriving DecidableEq, Repr

/-- Single-pass check over `perms` (which equals `genPerms n`): verifies that EVERY `p ∈ perms`
maps `gRep` to an entry in `graphMap` tagged `rid1`, AND that the sublist of `p ∈ perms`
fixing `gRep` equals `auts`! Pure `List.rec`! -/
def checkPermsRep (n gRep rid1 : ℕ) (graphMap : Tree16 ℕ) : List ℕ → List ℕ → Bool
  | [], auts => auts.isEmpty
  | p :: ps, auts =>
    let img := relabelMaskFast n p gRep
    if (graphMap.get4 0 img >>> 18) != rid1 then false
    else if img == gRep then
      match auts with
      | [] => false
      | a :: as => (a == p) && checkPermsRep n gRep rid1 graphMap ps as
    else
      checkPermsRep n gRep rid1 graphMap ps auts

lemma checkPermsRep_iff (n gRep rid1 : ℕ) (graphMap : Tree16 ℕ) :
    ∀ (perms auts : List ℕ),
      checkPermsRep n gRep rid1 graphMap perms auts = true ↔
        (∀ p ∈ perms, (graphMap.get4 0 (relabelMaskFast n p gRep) >>> 18) = rid1) ∧
        auts = perms.filter (fun p => relabelMaskFast n p gRep == gRep) := by
  intro perms
  induction perms with
  | nil =>
    intro auts
    cases auts <;> simp [checkPermsRep]
  | cons p ps ih =>
    intro auts
    unfold checkPermsRep
    dsimp only
    by_cases htag : (graphMap.get4 0 (relabelMaskFast n p gRep) >>> 18) = rid1
    · have hne : ((graphMap.get4 0 (relabelMaskFast n p gRep) >>> 18) != rid1) = false := by
        simp [htag]
      simp only [hne, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
      by_cases hfix : (relabelMaskFast n p gRep == gRep) = true
      · simp only [hfix, ↓reduceIte]
        cases auts with
        | nil => simp
        | cons a as =>
          simp only [Bool.and_eq_true, beq_iff_eq, ih as, List.mem_cons, forall_eq_or_imp,
            htag, true_and, List.cons.injEq]
          tauto
      · simp only [hfix, Bool.false_eq_true, ↓reduceIte, ih auts, List.mem_cons,
          forall_eq_or_imp, htag, true_and]
    · have hne : ((graphMap.get4 0 (relabelMaskFast n p gRep) >>> 18) != rid1) = true := by
        simp [bne_iff_ne, htag]
      simp only [hne, ↓reduceIte, Bool.false_eq_true, false_iff, not_and]
      intro hall; exfalso; exact htag (hall p List.mem_cons_self)

/-- Check that every connected graph `g ∈ [lo, lo + count)` maps via `graphMap` to a valid
representative in `repG` (`rid1 ∈ [1, numReps]`). Pure `Nat.rec` on `count`. -/
def checkGraphMapRange (n : ℕ) (repG : Tree16 ℕ) (numReps : ℕ) (graphMap : Tree16 ℕ) :
    ℕ → ℕ → Bool
  | 0, _ => true
  | c + 1, g =>
    let ok :=
      if isConnected n g then
        let entry := graphMap.get4 0 g
        let rid1 := entry >>> 18
        let perm := entry &&& 262143
        decide (1 ≤ rid1) && decide (rid1 ≤ numReps) &&
        isValidPerm n perm &&
        (relabelMaskFast n perm g == repG.get2 0 (rid1 - 1))
      else true
    ok && checkGraphMapRange n repG numReps graphMap c (g + 1)

lemma checkGraphMapRange_sound {n : ℕ} {repG : Tree16 ℕ} {numReps : ℕ} {graphMap : Tree16 ℕ}
    {c lo : ℕ} (h : checkGraphMapRange n repG numReps graphMap c lo = true) :
    ∀ g, lo ≤ g → g < lo + c → isConnected n g = true →
      ∃ rid < numReps, ∃ perm,
        isValidPerm n perm = true ∧ relabelMaskFast n perm g = repG.get2 0 rid := by
  induction c generalizing lo with
  | zero => intro g h1 h2 _; omega
  | succ c ih =>
    unfold checkGraphMapRange at h
    simp only [Bool.and_eq_true] at h
    intro g h1 h2 hconn
    by_cases hgl : g = lo
    · subst hgl
      have hlo := h.1
      simp only [hconn, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hlo
      let entry := graphMap.get4 0 g
      refine ⟨(entry >>> 18) - 1, by omega, entry &&& 262143, hlo.1.2, hlo.2⟩
    · exact ih h.2 g (by omega) (by omega) hconn

/-- Single-pass check over `auts`: counts stabilizers fixing `r` and checks `r` is maximal
in its `auts`-orbit (`relabelMaskFast n p r ≤ r`). Pure `List.rec`! -/
def checkAutOrbit (n r : ℕ) : List ℕ → ℕ → Bool → ℕ × Bool
  | [], cnt, ok => (cnt, ok)
  | p :: ps, cnt, ok =>
    let img := relabelMaskFast n p r
    let cnt' := if img == r then cnt + 1 else cnt
    let ok' := ok && decide (img ≤ r)
    checkAutOrbit n r ps cnt' ok'

private lemma checkAutOrbit_spec (n r : ℕ) (L : List ℕ) (cnt : ℕ) (ok : Bool) :
    (checkAutOrbit n r L cnt ok).1 = cnt + (L.filter (fun p => relabelMaskFast n p r == r)).length ∧
    ((checkAutOrbit n r L cnt ok).2 = true ↔ ok = true ∧ ∀ p ∈ L, relabelMaskFast n p r ≤ r) := by
  induction L generalizing cnt ok with
  | nil => simp [checkAutOrbit]
  | cons p ps ih =>
    simp only [checkAutOrbit, List.filter_cons]
    rcases ih (if (relabelMaskFast n p r == r) = true then cnt + 1 else cnt)
      (ok && decide (relabelMaskFast n p r ≤ r)) with ⟨h1, h2⟩
    constructor
    · rw [h1]; split_ifs
      · simp [List.length_cons]; omega
      · simp
    · rw [h2]; simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
      tauto

/-- Check a single canonical red key `(r, aut_gr)` of a graph representative `gRep`. -/
def checkRedKey (n gRep autLen : ℕ) (jm : JoinMasks) (auts : List ℕ) (ra : ℕ × ℕ) : Bool :=
  let r := ra.1
  let a := ra.2
  decide (0 < r) && isSubmask r gRep && isLinkedFast jm 15 r && decide (0 < a) &&
  let res := checkAutOrbit n r auts 0 true
  (res.1 == a) && res.2 && ((autLen / a) * a == autLen)

/-- Sum of `autLen / a` over `redKeys` (pure `List.rec`). -/
def sumOrbSizes (autLen : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | ra :: rest => (autLen / ra.2) + sumOrbSizes autLen rest

/-- Verify one graph representative `rep` at index `rid` against precomputed `perms` (`= genPerms n`):
1. `rep.n == n`, `rep.gRep < 2^{sizeAt n}`, connected, `rep.joinMasks == mkJoinMasks rep.gRep`.
2. Single-pass `checkPermsRep`: every `p ∈ perms` tags `rep.gRep` with `rid + 1` AND `rep.auts`
   equals the exact subgroup fixing `rep.gRep`.
3. `rep.redKeys` are strictly increasing, valid linked max-orbit keys whose orbit sizes sum to
   `countLinkedFastGo rep.gRep rep.joinMasks (sizeAt n) 0`. -/
def checkGraphRep (n : ℕ) (perms : List ℕ) (graphMap : Tree16 ℕ) (rid : ℕ) (rep : GraphRep) : Bool :=
  (rep.n == n) &&
  decide (rep.gRep < 1 <<< sizeAt n) &&
  isConnected n rep.gRep &&
  (rep.joinMasks == mkJoinMasks rep.gRep) &&
  checkPermsRep n rep.gRep (rid + 1) graphMap perms rep.auts &&
  isStrictlyInc (rep.redKeys.map Prod.fst) &&
  rep.redKeys.all (checkRedKey n rep.gRep rep.auts.length rep.joinMasks rep.auts) &&
  (sumOrbSizes rep.auts.length rep.redKeys == countLinkedFastGo rep.gRep rep.joinMasks (sizeAt n) 0)

/-- Check a contiguous slice of `GraphRep`s starting at index `startRid`. -/
def checkGraphRepSlice (n : ℕ) (perms : List ℕ) (graphMap : Tree16 ℕ) : ℕ → List GraphRep → Bool
  | _, [] => true
  | rid, rep :: rest => checkGraphRep n perms graphMap rid rep && checkGraphRepSlice n perms graphMap (rid + 1) rest

lemma checkGraphRepSlice_append {n : ℕ} {perms : List ℕ} {graphMap : Tree16 ℕ} {rid : ℕ}
    {L1 L2 : List GraphRep} :
    checkGraphRepSlice n perms graphMap rid (L1 ++ L2) =
      (checkGraphRepSlice n perms graphMap rid L1 && checkGraphRepSlice n perms graphMap (rid + L1.length) L2) := by
  induction L1 generalizing rid with
  | nil => simp [checkGraphRepSlice]
  | cons x xs ih =>
    simp only [List.cons_append, checkGraphRepSlice, List.length_cons, ih, Bool.and_assoc]
    congr 2; rw [Nat.add_assoc, Nat.add_comm 1 xs.length]

lemma checkGraphRepSlice_get {n : ℕ} {perms : List ℕ} {graphMap : Tree16 ℕ} {startRid : ℕ} {L : List GraphRep}
    (h : checkGraphRepSlice n perms graphMap startRid L = true) :
    ∀ i (hi : i < L.length), checkGraphRep n perms graphMap (startRid + i) (L.get ⟨i, hi⟩) = true := by
  induction L generalizing startRid with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    unfold checkGraphRepSlice at h
    simp only [Bool.and_eq_true] at h
    intro i hi
    cases i with
    | zero => simpa using h.1
    | succ i' =>
      have hi' : i' < xs.length := by simpa using hi
      have hrec := ih h.2 i' hi'
      simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec

/-- Flatten all `(gRep, r)` pairs from a list of `GraphRep`s. -/
def catalogKeys (reps : List GraphRep) : List (ℕ × ℕ) :=
  reps.flatMap (fun rep => rep.redKeys.map (fun ra => (rep.gRep, ra.1)))

/-! ### Master Layer 1 Soundness Theorem (`sound_catalog_partition`) -/

/-- **Master Layer 1 Soundness Theorem**:
If `graphMap` covers every connected graph `g < 2^{sizeAt n}` into `reps`, and every
representative passes `checkGraphRep`, then `catalogKeys reps` satisfies all partition
hypotheses of `ExactOrbit.sum_colored_eq_sum_keys`, and every stored `ra.2` equals
`autCount n rep.gRep ra.1`! -/
theorem sound_catalog_partition {n : ℕ} (hn2 : 2 ≤ n) (hn6 : n ≤ 6)
    (perms : List ℕ) (hperms : perms = genPerms n)
    (reps : List GraphRep) (repG graphMap : Tree16 ℕ)
    (hrepG : ∀ (i : ℕ) (hi : i < reps.length), repG.get2 0 i = (reps.get ⟨i, hi⟩).gRep)
    (hmap : ∀ g < 1 <<< sizeAt n, isConnected n g = true →
      ∃ rid < reps.length, ∃ perm,
        isValidPerm n perm = true ∧ relabelMaskFast n perm g = repG.get2 0 rid)
    (hreps : checkGraphRepSlice n perms graphMap 0 reps = true) :
    let keys := catalogKeys reps
    keys.Nodup ∧
    (∀ k ∈ keys, validColored n k.1 k.2 = true) ∧
    (∀ k1 ∈ keys, ∀ k2 ∈ keys,
      (∃ σ : Equiv.Perm (Fin n), actMask hn6 σ k1.1 = k2.1 ∧ actMask hn6 σ k1.2 = k2.2) → k1 = k2) ∧
    (∀ p ∈ validColoredSet n,
      ∃ k ∈ keys, ∃ σ : Equiv.Perm (Fin n), actMask hn6 σ k.1 = p.1 ∧ actMask hn6 σ k.2 = p.2) ∧
    (∀ (i : ℕ) (hi : i < reps.length), ∀ ra ∈ (reps.get ⟨i, hi⟩).redKeys,
      ra.2 = autCount n (reps.get ⟨i, hi⟩).gRep ra.1) := by
  subst hperms
  have hspec := genPerms_spec hn2 hn6
  have hrep_ok : ∀ (i : ℕ) (hi : i < reps.length), checkGraphRep n (genPerms n) graphMap i (reps.get ⟨i, hi⟩) = true := by
    intro i hi; simpa using checkGraphRepSlice_get hreps i hi
  -- Extract per-rep facts
  have hrep_props : ∀ (i : ℕ) (hi : i < reps.length),
      let rep := reps.get ⟨i, hi⟩
      rep.gRep < 1 <<< sizeAt n ∧
      isConnected n rep.gRep = true ∧
      (∀ σ : Equiv.Perm (Fin n), (graphMap.get4 0 (actMask hn6 σ rep.gRep) >>> 18) = i + 1) ∧
      rep.auts = (genPerms n).filter (fun p => relabelMaskFast n p rep.gRep == rep.gRep) ∧
      (rep.redKeys.map Prod.fst).Nodup ∧
      (∀ ra ∈ rep.redKeys, checkRedKey n rep.gRep rep.auts.length (mkJoinMasks rep.gRep) rep.auts ra = true) ∧
      sumOrbSizes rep.auts.length rep.redKeys = (linkedRedSet n rep.gRep).card := by
    intro i hi
    have h := hrep_ok i hi
    unfold checkGraphRep at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨_, hglt⟩, hconn⟩, hjm⟩, hpr⟩, hinc⟩, hred⟩, hsum⟩
    rcases (checkPermsRep_iff n (reps.get ⟨i, hi⟩).gRep (i + 1) graphMap (genPerms n) (reps.get ⟨i, hi⟩).auts).mp hpr with ⟨htag, hauts⟩
    rw [hjm, countLinkedFast_eq hn6] at hsum
    rw [hjm] at hred
    refine ⟨hglt, hconn, ?_, hauts, isStrictlyInc_nodup hinc, hred, hsum⟩
    intro σ
    obtain ⟨⟨p, hp⟩, hpeq⟩ := (genPermsEquiv hn2 hn6).surjective σ
    have hpm : p ∈ genPerms n := List.mem_toFinset.mp hp
    have hv := (hspec.2.2 p hpm).1
    have hσeq : permEquiv n p hv = σ := hpeq
    have htp := htag p hpm
    rwa [relabelMaskFast_eq hn2 hn6 hv, relabelMask_eq_actMask hn6 hv, hσeq] at htp
  -- Distinctness of graph representatives' S_n-orbits
  have hrep_iso_eq : ∀ (i : ℕ) (hi : i < reps.length) (j : ℕ) (hj : j < reps.length)
      (σ : Equiv.Perm (Fin n)),
      actMask hn6 σ (reps.get ⟨i, hi⟩).gRep = (reps.get ⟨j, hj⟩).gRep → i = j := by
    intro i hi j hj σ heq
    have h1 := (hrep_props i hi).2.2.1 σ
    have h2 := (hrep_props j hj).2.2.1 1
    rw [heq] at h1
    rw [actMask_one hn6 (hrep_props j hj).1] at h2
    omega
  -- Per-rep subgroup `A i = Stab(gRep)` and bijection with `rep.auts`
  let stabG : (i : ℕ) → (hi : i < reps.length) → Finset (Equiv.Perm (Fin n)) := fun i hi =>
    Finset.univ.filter (fun σ => actMask hn6 σ (reps.get ⟨i, hi⟩).gRep = (reps.get ⟨i, hi⟩).gRep)
  have hstabG_card : ∀ (i : ℕ) (hi : i < reps.length), (stabG i hi).card = (reps.get ⟨i, hi⟩).auts.length := by
    intro i hi
    have hauts := (hrep_props i hi).2.2.2.1
    rw [hauts, ← List.toFinset_card_of_nodup (hspec.1.filter _)]
    symm
    refine Finset.card_bij (fun p hp => permEquiv n p (hspec.2.2 p (List.mem_filter.mp (List.mem_toFinset.mp hp)).1).1)
      ?_ ?_ ?_
    · intro p hp
      rw [List.mem_toFinset, List.mem_filter] at hp
      have hv := (hspec.2.2 p hp.1).1
      have hf : relabelMaskFast n p (reps.get ⟨i, hi⟩).gRep = (reps.get ⟨i, hi⟩).gRep := beq_iff_eq.mp hp.2
      rw [relabelMaskFast_eq hn2 hn6 hv, relabelMask_eq_actMask hn6 hv] at hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
    · intro p1 hp1 p2 hp2 heq
      rw [List.mem_toFinset, List.mem_filter] at hp1 hp2
      exact permEquiv_inj_packed hn6 (hspec.2.2 p1 hp1.1).1 (hspec.2.2 p2 hp2.1).1
        (hspec.2.2 p1 hp1.1).2 (hspec.2.2 p2 hp2.1).2 heq
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      obtain ⟨⟨p, hp⟩, hpeq⟩ := (genPermsEquiv hn2 hn6).surjective σ
      have hpm : p ∈ genPerms n := List.mem_toFinset.mp hp
      have hv := (hspec.2.2 p hpm).1
      have hσeq : permEquiv n p hv = σ := hpeq
      refine ⟨p, ?_, hσeq⟩
      rw [List.mem_toFinset, List.mem_filter]
      refine ⟨hpm, beq_iff_eq.mpr ?_⟩
      rw [relabelMaskFast_eq hn2 hn6 hv, relabelMask_eq_actMask hn6 hv, hσeq]
      exact hσ.2
  have hstabG_mem_iff : ∀ (i : ℕ) (hi : i < reps.length) (σ : Equiv.Perm (Fin n)),
      σ ∈ stabG i hi ↔ ∃ p ∈ (reps.get ⟨i, hi⟩).auts,
        ∃ hv : isValidPerm n p = true, permEquiv n p hv = σ := by
    intro i hi σ
    have hauts := (hrep_props i hi).2.2.2.1
    constructor
    · intro hσ
      rw [Finset.mem_filter] at hσ
      obtain ⟨⟨p, hp⟩, hpeq⟩ := (genPermsEquiv hn2 hn6).surjective σ
      have hpm : p ∈ genPerms n := List.mem_toFinset.mp hp
      have hv := (hspec.2.2 p hpm).1
      have hσeq : permEquiv n p hv = σ := hpeq
      refine ⟨p, ?_, hv, hσeq⟩
      rw [hauts, List.mem_filter]
      refine ⟨hpm, beq_iff_eq.mpr ?_⟩
      rw [relabelMaskFast_eq hn2 hn6 hv, relabelMask_eq_actMask hn6 hv, hσeq]
      exact hσ.2
    · rintro ⟨p, hp, hv, rfl⟩
      rw [hauts, List.mem_filter] at hp
      have hf : relabelMaskFast n p (reps.get ⟨i, hi⟩).gRep = (reps.get ⟨i, hi⟩).gRep := beq_iff_eq.mp hp.2
      rw [relabelMaskFast_eq hn2 hn6 hv, relabelMask_eq_actMask hn6 hv] at hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
  -- Per-rep red-key properties: autCount, max-in-orbit, and full coverage of `linkedRedSet`
  have hred_aut_max : ∀ (i : ℕ) (hi : i < reps.length), ∀ ra ∈ (reps.get ⟨i, hi⟩).redKeys,
      0 < ra.1 ∧ isSubmask ra.1 (reps.get ⟨i, hi⟩).gRep = true ∧
      isLinkedMask (reps.get ⟨i, hi⟩).gRep ra.1 = true ∧
      ra.2 = autCount n (reps.get ⟨i, hi⟩).gRep ra.1 ∧
      (∀ α ∈ stabG i hi, actMask hn6 α ra.1 ≤ ra.1) ∧
      ((stabG i hi).image (fun α => actMask hn6 α ra.1)).card =
        (reps.get ⟨i, hi⟩).auts.length / ra.2 := by
    intro i hi ra hra
    have hck := (hrep_props i hi).2.2.2.2.2.1 ra hra
    have hauts := (hrep_props i hi).2.2.2.1
    unfold checkRedKey at hck
    dsimp only at hck
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hck
    have hr0 : 0 < ra.1 := hck.1.1.1.1
    have hsub : isSubmask ra.1 (reps.get ⟨i, hi⟩).gRep = true := hck.1.1.1.2
    have hglt_tmp := (hrep_props i hi).1
    have hr15 : ra.1 < 1 <<< 15 := by
      have h1 := isSubmask_lt hsub hglt_tmp
      have hsz : sizeAt n ≤ 15 := by unfold sizeAt; interval_cases n <;> decide
      rw [Nat.shiftLeft_eq, one_mul] at h1 ⊢
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) hsz)
    have hlink : isLinkedMask (reps.get ⟨i, hi⟩).gRep ra.1 = true :=
      isLinkedFast_sound hr15 hck.1.1.2
    have ha0 : 0 < ra.2 := hck.1.2
    have hcnt : (checkAutOrbit n ra.1 (reps.get ⟨i, hi⟩).auts 0 true).1 = ra.2 := hck.2.1.1
    have hmax : (checkAutOrbit n ra.1 (reps.get ⟨i, hi⟩).auts 0 true).2 = true := hck.2.1.2
    have hdiv : (reps.get ⟨i, hi⟩).auts.length / ra.2 * ra.2 = (reps.get ⟨i, hi⟩).auts.length := hck.2.2
    rcases checkAutOrbit_spec n ra.1 (reps.get ⟨i, hi⟩).auts 0 true with ⟨hco1, hco2⟩
    rw [hco1, Nat.zero_add] at hcnt
    have hmax_all : ∀ p ∈ (reps.get ⟨i, hi⟩).auts, relabelMaskFast n p ra.1 ≤ ra.1 := (hco2.mp hmax).2
    have haut_eq : ra.2 = autCount n (reps.get ⟨i, hi⟩).gRep ra.1 := by
      unfold autCount
      rw [← hcnt, hauts, List.filter_filter]
      congr 1; congr 1; funext p; exact Bool.and_comm _ _
    have hmax_stab : ∀ α ∈ stabG i hi, actMask hn6 α ra.1 ≤ ra.1 := by
      intro α hα
      rcases (hstabG_mem_iff i hi α).mp hα with ⟨p, hp, hv, rfl⟩
      rw [← relabelMask_eq_actMask hn6 hv, ← relabelMaskFast_eq hn2 hn6 hv]
      exact hmax_all p hp
    have hglt := (hrep_props i hi).1
    have hrlt : ra.1 < 1 <<< sizeAt n := isSubmask_lt hsub hglt
    have horb_mul := card_orbit_subgroup hn6 hrlt (stabG i hi)
      (fun α hα β hβ => by
        rw [Finset.mem_filter] at hα hβ ⊢
        exact ⟨Finset.mem_univ _, by rw [actMask_mul, hβ.2, hα.2]⟩)
      (fun α hα => by
        rw [Finset.mem_filter] at hα ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        calc actMask hn6 α⁻¹ (reps.get ⟨i, hi⟩).gRep
            = actMask hn6 α⁻¹ (actMask hn6 α (reps.get ⟨i, hi⟩).gRep) := by rw [hα.2]
          _ = actMask hn6 (α⁻¹ * α) (reps.get ⟨i, hi⟩).gRep := (actMask_mul hn6 _ _).symm
          _ = (reps.get ⟨i, hi⟩).gRep := by rw [inv_mul_cancel, actMask_one hn6 hglt])
    dsimp only at horb_mul
    have hstab_eq : ((stabG i hi).filter (fun α => actMask hn6 α ra.1 = ra.1)).card = ra.2 := by
      rw [haut_eq, autCount_eq_card_stab hn2 hn6]
      congr 1; ext α; simp [stabG, and_comm]
    rw [hstab_eq, hstabG_card i hi] at horb_mul
    have horb_card : ((stabG i hi).image (fun α => actMask hn6 α ra.1)).card =
        (reps.get ⟨i, hi⟩).auts.length / ra.2 := by
      have hmul : ((stabG i hi).image (fun α => actMask hn6 α ra.1)).card * ra.2 =
          ((reps.get ⟨i, hi⟩).auts.length / ra.2) * ra.2 := by rw [horb_mul, hdiv]
      exact Nat.eq_of_mul_eq_mul_right ha0 hmul
    exact ⟨hr0, hsub, hlink, haut_eq, hmax_stab, horb_card⟩
  -- Full coverage of `linkedRedSet n rep.gRep` by `stabG`-orbits of `rep.redKeys`
  have hred_cover : ∀ (i : ℕ) (hi : i < reps.length), ∀ r ∈ linkedRedSet n (reps.get ⟨i, hi⟩).gRep,
      ∃ ra ∈ (reps.get ⟨i, hi⟩).redKeys, ∃ α ∈ stabG i hi, actMask hn6 α ra.1 = r := by
    intro i hi
    let rep := reps.get ⟨i, hi⟩
    let orbR : ℕ → Finset ℕ := fun r => (stabG i hi).image (fun α => actMask hn6 α r)
    let Rfin : Finset ℕ := (rep.redKeys.map Prod.fst).toFinset
    have hglt := (hrep_props i hi).1
    have hsub_u : Rfin.biUnion orbR ⊆ linkedRedSet n rep.gRep := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨r, hrR, hxorb⟩
      rw [List.mem_toFinset, List.mem_map] at hrR
      rcases hrR with ⟨ra, hra, rfl⟩
      rcases Finset.mem_image.mp hxorb with ⟨α, hα, rfl⟩
      have hp := hred_aut_max i hi ra hra
      have hαg : actMask hn6 α rep.gRep = rep.gRep := (Finset.mem_filter.mp hα).2
      unfold linkedRedSet
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨actMask_lt hn6 α ra.1, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨actMask_preserves_pos hn6 α (isSubmask_lt hp.2.1 hglt) hp.1, ?_⟩, ?_⟩
      · rw [← hαg]; exact actMask_preserves_submask hn6 α hp.2.1
      · rw [← hαg]; exact actMask_preserves_linked hn6 α hp.2.1 hglt hp.2.2.1
    have hdisj : Set.PairwiseDisjoint (Rfin : Set ℕ) orbR := by
      intro r1 hr1 r2 hr2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨α1, hα1, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨α2, hα2, heq⟩
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hr1 hr2
      rcases hr1 with ⟨ra1, hra1, rfl⟩
      rcases hr2 with ⟨ra2, hra2, rfl⟩
      have h1 := hred_aut_max i hi ra1 hra1
      have h2 := hred_aut_max i hi ra2 hra2
      have hstab_mul : ∀ α ∈ stabG i hi, ∀ β ∈ stabG i hi, α * β ∈ stabG i hi := fun α hα β hβ => by
        rw [Finset.mem_filter] at hα hβ ⊢
        exact ⟨Finset.mem_univ _, by rw [actMask_mul, hβ.2, hα.2]⟩
      have hstab_inv : ∀ α ∈ stabG i hi, α⁻¹ ∈ stabG i hi := fun α hα => by
        rw [Finset.mem_filter] at hα ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        calc actMask hn6 α⁻¹ rep.gRep = actMask hn6 α⁻¹ (actMask hn6 α rep.gRep) := by rw [hα.2]
          _ = actMask hn6 (α⁻¹ * α) rep.gRep := (actMask_mul hn6 _ _).symm
          _ = rep.gRep := by rw [inv_mul_cancel, actMask_one hn6 hglt]
      have hle1 : ra1.1 ≤ ra2.1 := by
        have hmem := hstab_mul α1⁻¹ (hstab_inv α1 hα1) α2 hα2
        have hact := h2.2.2.2.2.1 (α1⁻¹ * α2) hmem
        have heq1 : actMask hn6 (α1⁻¹ * α2) ra2.1 = ra1.1 := by
          rw [actMask_mul, heq, ← actMask_mul, inv_mul_cancel, actMask_one hn6 (isSubmask_lt h1.2.1 hglt)]
        omega
      have hle2 : ra2.1 ≤ ra1.1 := by
        have hmem := hstab_mul α2⁻¹ (hstab_inv α2 hα2) α1 hα1
        have hact := h1.2.2.2.2.1 (α2⁻¹ * α1) hmem
        have heq2 : actMask hn6 (α2⁻¹ * α1) ra1.1 = ra2.1 := by
          rw [actMask_mul, ← heq, ← actMask_mul, inv_mul_cancel, actMask_one hn6 (isSubmask_lt h2.2.1 hglt)]
        omega
      exact hne (by omega)
    have hcard_u : (Rfin.biUnion orbR).card = (linkedRedSet n rep.gRep).card := by
      rw [Finset.card_biUnion hdisj]
      have hsum_eq : ∀ (L : List (ℕ × ℕ)),
          (L.map Prod.fst).Nodup →
          (∀ ra ∈ L, (orbR ra.1).card = rep.auts.length / ra.2) →
          ∑ r ∈ (L.map Prod.fst).toFinset, (orbR r).card = sumOrbSizes rep.auts.length L := by
        intro L
        induction L with
        | nil => intros; simp [sumOrbSizes]
        | cons ra rest ih =>
          intro hnd hcard
          simp only [List.map_cons, List.nodup_cons] at hnd
          simp only [List.map_cons, List.toFinset_cons, sumOrbSizes]
          rw [Finset.sum_insert (by simp [hnd.1]), hcard ra List.mem_cons_self,
            ih hnd.2 (fun x hx => hcard x (List.mem_cons_of_mem _ hx))]
      rw [hsum_eq rep.redKeys (hrep_props i hi).2.2.2.2.1 (fun ra hra => (hred_aut_max i hi ra hra).2.2.2.2.2),
        (hrep_props i hi).2.2.2.2.2.2]
    have heq_u : Rfin.biUnion orbR = linkedRedSet n rep.gRep :=
      Finset.eq_of_subset_of_card_le hsub_u (by omega)
    intro r hr
    rw [← heq_u] at hr
    rcases Finset.mem_biUnion.mp hr with ⟨r0, hr0, hrorb⟩
    rw [List.mem_toFinset, List.mem_map] at hr0
    rcases hr0 with ⟨ra, hra, rfl⟩
    rcases Finset.mem_image.mp hrorb with ⟨α, hα, hαeq⟩
    exact ⟨ra, hra, α, hα, hαeq⟩
  -- Helper: membership in `catalogKeys reps` gives an index `i < reps.length`
  have hmem_keys : ∀ k ∈ catalogKeys reps,
      ∃ (i : ℕ) (hi : i < reps.length) (ra : ℕ × ℕ),
        ra ∈ (reps.get ⟨i, hi⟩).redKeys ∧ k = ((reps.get ⟨i, hi⟩).gRep, ra.1) := by
    intro k hk
    unfold catalogKeys at hk
    rw [List.mem_flatMap] at hk
    rcases hk with ⟨rep, hrep, hk2⟩
    rcases List.mem_iff_get.mp hrep with ⟨⟨i, hi⟩, rfl⟩
    rw [List.mem_map] at hk2
    rcases hk2 with ⟨ra, hra, rfl⟩
    exact ⟨i, hi, ra, hra, rfl⟩
  -- Assemble all 5 conclusions!
  refine ⟨?_, ?_, ?_, ?_, fun i hi ra hra => (hred_aut_max i hi ra hra).2.2.2.1⟩
  · -- 1. `Nodup` of `catalogKeys reps`
    have hnd_g : (reps.map GraphRep.gRep).Nodup := by
      rw [List.nodup_iff_injective_get]
      intro ⟨i, hi⟩ ⟨j, hj⟩ heq
      simp only [List.get_eq_getElem, List.getElem_map] at heq
      have hij : i = j := hrep_iso_eq i (by simpa using hi) j (by simpa using hj) 1 (by
        rw [actMask_one hn6 (hrep_props i (by simpa using hi)).1]; exact heq)
      exact Fin.ext hij
    -- Prove Nodup of `flatMap` using `List.nodup_flatMap`
    unfold catalogKeys
    rw [List.nodup_flatMap]
    constructor
    · intro rep hrep
      rcases List.mem_iff_get.mp hrep with ⟨⟨i, hi⟩, rfl⟩
      have hnd_r := (hrep_props i hi).2.2.2.2.1
      have hmap_eq : (reps.get ⟨i, hi⟩).redKeys.map (fun ra => ((reps.get ⟨i, hi⟩).gRep, ra.1)) =
          ((reps.get ⟨i, hi⟩).redKeys.map Prod.fst).map (fun r => ((reps.get ⟨i, hi⟩).gRep, r)) := by
        rw [List.map_map]; rfl
      rw [hmap_eq]
      exact hnd_r.map (fun a b h => (Prod.mk.inj h).2)
    · rw [List.pairwise_iff_get]
      intro ⟨i, hi⟩ ⟨j, hj⟩ hlt
      dsimp only [Function.onFun]
      intro k hk1 hk2
      rw [List.mem_map] at hk1 hk2
      rcases hk1 with ⟨ra1, _, rfl⟩
      rcases hk2 with ⟨ra2, _, heq⟩
      have hg_eq : (reps.get ⟨j, hj⟩).gRep = (reps.get ⟨i, hi⟩).gRep := congrArg Prod.fst heq
      have hij := hrep_iso_eq j hj i hi 1 (by rw [actMask_one hn6 (hrep_props j hj).1]; exact hg_eq)
      have hlt' : i < j := hlt
      omega
  · -- 2. Every key in `catalogKeys reps` is `validColored`
    intro k hk
    rcases hmem_keys k hk with ⟨i, hi, ra, hra, rfl⟩
    have hp := hrep_props i hi
    have hr := hred_aut_max i hi ra hra
    unfold validColored
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨hn2, hn6⟩, hp.1⟩, hr.1⟩, hr.2.1⟩, hp.2.1⟩, hr.2.2.1⟩
  · -- 3. Distinct `S_n`-orbits
    intro k1 hk1 k2 hk2 ⟨σ, hσ1, hσ2⟩
    rcases hmem_keys k1 hk1 with ⟨i, hi, ra1, hra1, rfl⟩
    rcases hmem_keys k2 hk2 with ⟨j, hj, ra2, hra2, rfl⟩
    dsimp only at hσ1 hσ2
    have hij : i = j := hrep_iso_eq i hi j hj σ hσ1
    subst hij
    have hσ_stab : σ ∈ stabG i hi := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ1⟩
    have hglt := (hrep_props i hi).1
    have h1 := hred_aut_max i hi ra1 hra1
    have h2 := hred_aut_max i hi ra2 hra2
    have hle1 : ra2.1 ≤ ra1.1 := by rw [← hσ2]; exact h1.2.2.2.2.1 σ hσ_stab
    have hσinv : σ⁻¹ ∈ stabG i hi := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      calc actMask hn6 σ⁻¹ (reps.get ⟨i, hi⟩).gRep
          = actMask hn6 σ⁻¹ (actMask hn6 σ (reps.get ⟨i, hi⟩).gRep) := by rw [hσ1]
        _ = actMask hn6 (σ⁻¹ * σ) (reps.get ⟨i, hi⟩).gRep := (actMask_mul hn6 _ _).symm
        _ = (reps.get ⟨i, hi⟩).gRep := by rw [inv_mul_cancel, actMask_one hn6 hglt]
    have hle2 : ra1.1 ≤ ra2.1 := by
      have hact := h2.2.2.2.2.1 σ⁻¹ hσinv
      have heq : actMask hn6 σ⁻¹ ra2.1 = ra1.1 := by
        rw [← hσ2, ← actMask_mul, inv_mul_cancel, actMask_one hn6 (isSubmask_lt h1.2.1 hglt)]
      omega
    exact Prod.ext rfl (by omega)
  · -- 4. Full coverage of `validColoredSet n`
    intro ⟨g, r⟩ hp
    unfold validColoredSet at hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    have hvc := hp.2
    unfold validColored at hvc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hvc
    rcases hvc with ⟨⟨⟨⟨⟨⟨_, _⟩, hglt⟩, hr0⟩, hrg⟩, hconn⟩, hlink⟩
    obtain ⟨rid, hrid, perm, hv, hrel⟩ := hmap g hglt hconn
    rw [hrepG rid hrid, relabelMaskFast_eq hn2 hn6 hv, relabelMask_eq_actMask hn6 hv] at hrel
    let τ : Equiv.Perm (Fin n) := permEquiv n perm hv
    have hτg : actMask hn6 τ g = (reps.get ⟨rid, hrid⟩).gRep := hrel
    let r' := actMask hn6 τ r
    have hr'_mem : r' ∈ linkedRedSet n (reps.get ⟨rid, hrid⟩).gRep := by
      unfold linkedRedSet
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨actMask_lt hn6 τ r, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨actMask_preserves_pos hn6 τ (isSubmask_lt hrg hglt) hr0, ?_⟩, ?_⟩
      · rw [← hτg]; exact actMask_preserves_submask hn6 τ hrg
      · rw [← hτg]; exact actMask_preserves_linked hn6 τ hrg hglt hlink
    obtain ⟨ra, hra, α, hα, hαr⟩ := hred_cover rid hrid r' hr'_mem
    have hαg : actMask hn6 α (reps.get ⟨rid, hrid⟩).gRep = (reps.get ⟨rid, hrid⟩).gRep :=
      (Finset.mem_filter.mp hα).2
    refine ⟨((reps.get ⟨rid, hrid⟩).gRep, ra.1), ?_, τ⁻¹ * α, ?_, ?_⟩
    · unfold catalogKeys
      exact List.mem_flatMap.mpr ⟨reps.get ⟨rid, hrid⟩, List.get_mem _ _,
        List.mem_map.mpr ⟨ra, hra, rfl⟩⟩
    · rw [actMask_mul, hαg, ← hτg, ← actMask_mul, inv_mul_cancel, actMask_one hn6 hglt]
    · rw [actMask_mul, hαr, ← actMask_mul, inv_mul_cancel, actMask_one hn6 (isSubmask_lt hrg hglt)]

end ErdosNesetril

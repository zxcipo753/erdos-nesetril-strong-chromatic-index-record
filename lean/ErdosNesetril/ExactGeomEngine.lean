module

public import ErdosNesetril.ExactCatalogEngine
import Mathlib.Tactic

@[expose] public section

/-!
# Layer 2 Exact `5/4` Geometry Engine (`ExactGeomEngine`)

Purely structural (zero `WellFounded.fix`, zero `native_decide`) kernel verifiers and
mathematical soundness theorems for the shared geometric quantities of all 23,790 canonical
keys (computed and verified ONCE across all 5 sections `H, P1, P2, P3, P4`):
1. **Exact Moment Counts (`fastMoments234`, `fastMoments5`, `fastMoments6`)**:
   Computes `∑ σ : Equiv.Perm (Fin w.order), if w.matchPat (σ·g) (σ·r) then 1 else 0`
   in ~32–78 bitwise ops per key (instead of 720 full relabelings!).
2. **Backward `D`-Deletion Incidence (`delVert`, `checkDDelKey`, `evalDChildSum`, `sound_D_child`)**:
   Verifies one deletion witness `(kp, perm)` per vertex `x < n + 1` of a child key `k_c`
   and proves exact equality with the `S_{n+1}`-sum of all `D`-rule incidences into `k_c`
   via the `Aut(k_p)`-symmetrized weight table `W_D_sym(k_p, v)`.
3. **Backward `L/U`-Deletion Incidence (`delTwo`, `checkLUDelKey`, `evalLUChildSum`, `sound_LU_child`)**:
   Verifies one deletion witness `(kp, perm)` per red edge `{x, y}` (`x < y`) of a child key
   `k_c` and proves exact equality with the `S_{n+2}`-sum of all `L/U`-attachment incidences
   into `k_c` via the scaled weight table `2 * |Aut(k_p)| * W_LU_att(k_p)`.
-/

namespace ErdosNesetril

/-! ### Part 2A: Exact Fast Moment Counters (`n = 2..6`) -/

lemma MomentWord.order_ge_2 (w : MomentWord) : 2 ≤ w.order := by cases w <;> decide
lemma MomentWord.order_le_6 (w : MomentWord) : w.order ≤ 6 := by cases w <;> decide

/-- Direct permutation-based predicate matching `w.matchPat (σ⁻¹ · g) (σ⁻¹ · r)` where `σ = permEquiv p`. -/
def matchPerm (w : MomentWord) (g r p : ℕ) : Bool :=
  let v0 := p &&& 7
  let v1 := (p >>> 3) &&& 7
  let v2 := (p >>> 6) &&& 7
  let v3 := (p >>> 9) &&& 7
  let v4 := (p >>> 12) &&& 7
  let v5 := (p >>> 15) &&& 7
  match w with
  | .w1  => hasEdge r v0 v1
  | .wt  => hasEdge r v0 v1 && hasEdge g v0 v2 && hasEdge g v1 v2
  | .wm  => hasEdge r v0 v1 && hasEdge g v2 v3 &&
            (hasEdge g v0 v2 || hasEdge g v1 v2) && (hasEdge g v0 v3 || hasEdge g v1 v3)
  | .ws  => hasEdge r v0 v1 && hasEdge r v2 v3
  | .wtt => hasEdge r v0 v1 && hasEdge g v0 v2 && hasEdge g v1 v2 &&
            hasEdge g v0 v3 && hasEdge g v1 v3
  | .wmt => hasEdge r v0 v1 && hasEdge g v2 v3 &&
            (hasEdge g v0 v2 || hasEdge g v1 v2) && (hasEdge g v0 v3 || hasEdge g v1 v3) &&
            hasEdge g v0 v4 && hasEdge g v1 v4
  | .wst => hasEdge r v0 v1 && hasEdge r v2 v3 && hasEdge g v0 v4 && hasEdge g v1 v4
  | .wmm => hasEdge r v0 v1 &&
            hasEdge g v2 v3 && (hasEdge g v0 v2 || hasEdge g v1 v2) && (hasEdge g v0 v3 || hasEdge g v1 v3) &&
            hasEdge g v4 v5 && (hasEdge g v0 v4 || hasEdge g v1 v4) && (hasEdge g v0 v5 || hasEdge g v1 v5)
  | .wms => hasEdge r v0 v1 &&
            hasEdge g v2 v3 && (hasEdge g v0 v2 || hasEdge g v1 v2) && (hasEdge g v0 v3 || hasEdge g v1 v3) &&
            hasEdge r v4 v5
  | .wss => hasEdge r v0 v1 && hasEdge r v2 v3 && hasEdge r v4 v5

private lemma actMask_inv_hasEdge {n : ℕ} (hn : n ≤ 6) (σ : Equiv.Perm (Fin n)) (m : ℕ)
    (a b : Fin n) :
    hasEdge (actMask hn σ⁻¹ m) a.1 b.1 = hasEdge m (σ a).1 (σ b).1 := by
  have h := actMask_hasEdge hn σ⁻¹ m (σ a) (σ b)
  have ha : σ⁻¹ (σ a) = a := Equiv.symm_apply_apply σ a
  have hb : σ⁻¹ (σ b) = b := Equiv.symm_apply_apply σ b
  rw [ha, hb] at h
  exact h

lemma matchPerm_eq (w : MomentWord) {g r p : ℕ} (hv : isValidPerm w.order p = true) :
    matchPerm w g r p =
      w.matchPat (actMask (w.order_le_6) (permEquiv w.order p hv)⁻¹ g)
                 (actMask (w.order_le_6) (permEquiv w.order p hv)⁻¹ r) := by
  let σ := permEquiv w.order p hv
  have hv_eq : ∀ (i : Fin w.order), (σ i).1 = pAt p i.1 := fun _ => rfl
  have heG : ∀ (a b : Fin w.order),
      hasEdge (actMask w.order_le_6 σ⁻¹ g) a.1 b.1 = hasEdge g (pAt p a.1) (pAt p b.1) := fun a b => by
    rw [actMask_inv_hasEdge, hv_eq, hv_eq]
  have heR : ∀ (a b : Fin w.order),
      hasEdge (actMask w.order_le_6 σ⁻¹ r) a.1 b.1 = hasEdge r (pAt p a.1) (pAt p b.1) := fun a b => by
    rw [actMask_inv_hasEdge, hv_eq, hv_eq]
  have hp0 : p &&& 7 = pAt p 0 := by simp [pAt]
  have hp1 : (p >>> 3) &&& 7 = pAt p 1 := rfl
  have hp2 : (p >>> 6) &&& 7 = pAt p 2 := rfl
  have hp3 : (p >>> 9) &&& 7 = pAt p 3 := rfl
  have hp4 : (p >>> 12) &&& 7 = pAt p 4 := rfl
  have hp5 : (p >>> 15) &&& 7 = pAt p 5 := rfl
  cases w
  · -- w1
    dsimp only [matchPerm, MomentWord.matchPat]
    rw [hp0, hp1, ← heR ⟨0, by decide⟩ ⟨1, by decide⟩]
  · -- wt
    dsimp only [matchPerm, MomentWord.matchPat]
    rw [hp0, hp1, hp2, ← heR ⟨0, by decide⟩ ⟨1, by decide⟩,
      ← heG ⟨0, by decide⟩ ⟨2, by decide⟩, ← heG ⟨1, by decide⟩ ⟨2, by decide⟩]
  · -- wm
    dsimp only [matchPerm, MomentWord.matchPat]
    rw [hp0, hp1, hp2, hp3, ← heR ⟨0, by decide⟩ ⟨1, by decide⟩,
      ← heG ⟨2, by decide⟩ ⟨3, by decide⟩,
      ← heG ⟨0, by decide⟩ ⟨2, by decide⟩, ← heG ⟨1, by decide⟩ ⟨2, by decide⟩,
      ← heG ⟨0, by decide⟩ ⟨3, by decide⟩, ← heG ⟨1, by decide⟩ ⟨3, by decide⟩]
  · -- ws
    dsimp only [matchPerm, MomentWord.matchPat]
    rw [hp0, hp1, hp2, hp3, ← heR ⟨0, by decide⟩ ⟨1, by decide⟩,
      ← heR ⟨2, by decide⟩ ⟨3, by decide⟩]
  · -- wtt
    dsimp only [matchPerm, MomentWord.matchPat]
    rw [hp0, hp1, hp2, hp3, ← heR ⟨0, by decide⟩ ⟨1, by decide⟩,
      ← heG ⟨0, by decide⟩ ⟨2, by decide⟩, ← heG ⟨1, by decide⟩ ⟨2, by decide⟩,
      ← heG ⟨0, by decide⟩ ⟨3, by decide⟩, ← heG ⟨1, by decide⟩ ⟨3, by decide⟩]
  · -- wmt
    dsimp only [matchPerm, MomentWord.matchPat]
    rw [hp0, hp1, hp2, hp3, hp4, ← heR ⟨0, by decide⟩ ⟨1, by decide⟩,
      ← heG ⟨2, by decide⟩ ⟨3, by decide⟩,
      ← heG ⟨0, by decide⟩ ⟨2, by decide⟩, ← heG ⟨1, by decide⟩ ⟨2, by decide⟩,
      ← heG ⟨0, by decide⟩ ⟨3, by decide⟩, ← heG ⟨1, by decide⟩ ⟨3, by decide⟩,
      ← heG ⟨0, by decide⟩ ⟨4, by decide⟩, ← heG ⟨1, by decide⟩ ⟨4, by decide⟩]
  · -- wst
    dsimp only [matchPerm, MomentWord.matchPat]
    rw [hp0, hp1, hp2, hp3, hp4, ← heR ⟨0, by decide⟩ ⟨1, by decide⟩,
      ← heR ⟨2, by decide⟩ ⟨3, by decide⟩,
      ← heG ⟨0, by decide⟩ ⟨4, by decide⟩, ← heG ⟨1, by decide⟩ ⟨4, by decide⟩]
  · -- wmm
    dsimp only [matchPerm, MomentWord.matchPat]
    rw [hp0, hp1, hp2, hp3, hp4, hp5, ← heR ⟨0, by decide⟩ ⟨1, by decide⟩,
      ← heG ⟨2, by decide⟩ ⟨3, by decide⟩,
      ← heG ⟨0, by decide⟩ ⟨2, by decide⟩, ← heG ⟨1, by decide⟩ ⟨2, by decide⟩,
      ← heG ⟨0, by decide⟩ ⟨3, by decide⟩, ← heG ⟨1, by decide⟩ ⟨3, by decide⟩,
      ← heG ⟨4, by decide⟩ ⟨5, by decide⟩,
      ← heG ⟨0, by decide⟩ ⟨4, by decide⟩, ← heG ⟨1, by decide⟩ ⟨4, by decide⟩,
      ← heG ⟨0, by decide⟩ ⟨5, by decide⟩, ← heG ⟨1, by decide⟩ ⟨5, by decide⟩]
  · -- wms
    dsimp only [matchPerm, MomentWord.matchPat]
    rw [hp0, hp1, hp2, hp3, hp4, hp5, ← heR ⟨0, by decide⟩ ⟨1, by decide⟩,
      ← heG ⟨2, by decide⟩ ⟨3, by decide⟩,
      ← heG ⟨0, by decide⟩ ⟨2, by decide⟩, ← heG ⟨1, by decide⟩ ⟨2, by decide⟩,
      ← heG ⟨0, by decide⟩ ⟨3, by decide⟩, ← heG ⟨1, by decide⟩ ⟨3, by decide⟩,
      ← heR ⟨4, by decide⟩ ⟨5, by decide⟩]
  · -- wss
    dsimp only [matchPerm, MomentWord.matchPat]
    rw [hp0, hp1, hp2, hp3, hp4, hp5, ← heR ⟨0, by decide⟩ ⟨1, by decide⟩,
      ← heR ⟨2, by decide⟩ ⟨3, by decide⟩, ← heR ⟨4, by decide⟩ ⟨5, by decide⟩]

lemma sum_perm_moment_eq_filter (w : MomentWord) (g r : ℕ) :
    (∑ σ : Equiv.Perm (Fin w.order),
      if w.matchPat (actMask w.order_le_6 σ g) (actMask w.order_le_6 σ r) then (1 : ℝ) else 0) =
    (((genPerms w.order).filter (fun p => matchPerm w g r p)).length : ℝ) := by
  have hinv : (∑ σ : Equiv.Perm (Fin w.order),
      if w.matchPat (actMask w.order_le_6 σ g) (actMask w.order_le_6 σ r) then (1 : ℝ) else 0) =
      ∑ σ : Equiv.Perm (Fin w.order),
      if w.matchPat (actMask w.order_le_6 σ⁻¹ g) (actMask w.order_le_6 σ⁻¹ r) then (1 : ℝ) else 0 :=
    (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin w.order))) _).symm
  rw [hinv]
  have hspec := genPerms_spec w.order_ge_2 w.order_le_6
  rw [← (genPermsEquiv w.order_ge_2 w.order_le_6).sum_comp]
  rw [← List.toFinset_card_of_nodup (hspec.1.filter _), Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  rw [List.toFinset_filter]
  rw [Finset.sum_filter]
  rw [← Finset.sum_coe_sort (genPerms w.order).toFinset]
  apply Finset.sum_congr rfl
  intro ⟨p, hp⟩ _
  have hpm : p ∈ genPerms w.order := List.mem_toFinset.mp hp
  have hv := (hspec.2.2 p hpm).1
  change (if w.matchPat (actMask w.order_le_6 (permEquiv w.order p hv)⁻¹ g)
      (actMask w.order_le_6 (permEquiv w.order p hv)⁻¹ r) = true then (1 : ℝ) else 0) =
    if matchPerm w g r p = true then (1 : ℝ) else 0
  rw [matchPerm_eq w hv]

/-! #### Fast Guarded Evaluators for `n = 5` (32 ops/key) and `n = 6` (78 ops/key) -/

@[inline] def pack5 (v0 v1 v2 v3 v4 : ℕ) : ℕ :=
  v0 ||| (v1 <<< 3) ||| (v2 <<< 6) ||| (v3 <<< 9) ||| (v4 <<< 12)

@[inline] def pack6 (v0 v1 v2 v3 v4 v5 : ℕ) : ℕ :=
  v0 ||| (v1 <<< 3) ||| (v2 <<< 6) ||| (v3 <<< 9) ||| (v4 <<< 12) ||| (v5 <<< 15)

/-- All 20 ordered pairs `(v0, v1)` on `Fin 5`, each paired with the 3 triples `(v2, a, b)`
(`a < b`, `{v0, v1, v2, a, b} = {0..4}`). Purely structural, zero `WellFounded.fix`. -/
def pairs5 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (List.range 5).flatMap fun v0 =>
    ((List.range 5).filter (fun v1 => v1 != v0)).map fun v1 =>
      let rem := (List.range 5).filter (fun x => x != v0 && x != v1)
      let triples := rem.map fun v2 =>
        let rest := rem.filter (fun x => x != v2)
        match rest with
        | [a, b] => (v2, a, b)
        | _ => (0, 0, 0)
      (v0, v1, triples)

/-- All 30 ordered pairs `(v0, v1)` on `Fin 6`, each paired with the 6 ordered pairs of
unordered pairs `(p1, p2, q1, q2)` (`p1 < p2`, `q1 < q2`, `{v0,v1,p1,p2,q1,q2} = {0..5}`). -/
def pairs6 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
  (List.range 6).flatMap fun v0 =>
    ((List.range 6).filter (fun v1 => v1 != v0)).map fun v1 =>
      let rem := (List.range 6).filter (fun x => x != v0 && x != v1)
      let quads := match rem with
        | [a, b, c, d] =>
          [(a, b, c, d), (a, c, b, d), (a, d, b, c),
           (b, c, a, d), (b, d, a, c), (c, d, a, b)]
        | _ => []
      (v0, v1, quads)

/-- Flat expansion of `pairs5` into all 120 packed permutations of `Fin 5`
(placing triangle vertex `v2` at position 4 and edge `{a, b}` at positions `2, 3` to match `wmt`/`wst`). -/
def expandPairs5 : List ℕ :=
  pairs5.flatMap fun ⟨v0, v1, triples⟩ =>
    triples.flatMap fun ⟨v2, a, b⟩ =>
      [pack5 v0 v1 a b v2, pack5 v0 v1 b a v2]

/-- Flat expansion of `pairs6` into all 720 packed permutations of `Fin 6`. -/
def expandPairs6 : List ℕ :=
  pairs6.flatMap fun ⟨v0, v1, quads⟩ =>
    quads.flatMap fun ⟨p1, p2, q1, q2⟩ =>
      [pack6 v0 v1 p1 p2 q1 q2, pack6 v0 v1 p2 p1 q1 q2,
       pack6 v0 v1 p1 p2 q2 q1, pack6 v0 v1 p2 p1 q2 q1]

/-- Purely structural radix-16 counting pass (zero `let rec`, zero `WellFounded.fix`). -/
def radixPass16 (shift : ℕ) (L : List ℕ) : List ℕ :=
  (List.range 16).flatMap fun d => L.filter (fun x => ((x >>> shift) &&& 15) == d)

private lemma radixPass16_perm (shift : ℕ) (L : List ℕ) : (radixPass16 shift L).Perm L := by
  rw [List.perm_iff_count]
  intro a
  unfold radixPass16
  rw [List.count_flatMap]
  let d0 := (a >>> shift) &&& 15
  have hd0 : d0 < 16 := by
    have : (a >>> shift) &&& 15 = (a >>> shift) % 16 := Nat.and_two_pow_sub_one_eq_mod _ 4
    dsimp only [d0]; omega
  have hsum : ∀ (ds : List ℕ), ds.Nodup →
      (ds.map (fun d => List.count a (L.filter (fun x => ((x >>> shift) &&& 15) == d)))).sum =
      if d0 ∈ ds then List.count a L else 0 := by
    intro ds
    induction ds with
    | nil => intro _; simp
    | cons d rest ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons, ih hnd.2, List.mem_cons]
      have hcnt : List.count a (L.filter (fun x => ((x >>> shift) &&& 15) == d)) =
          if d0 = d then List.count a L else 0 := by
        clear ih
        induction L with
        | nil => simp
        | cons x xs ihL =>
          simp only [List.filter_cons, List.count_cons, beq_iff_eq]
          by_cases hx : ((x >>> shift) &&& 15) = d
          · simp only [hx, ↓reduceIte, List.count_cons, beq_iff_eq, ihL]
            by_cases hxa : x = a
            · subst hxa; simp [d0, hx]
            · simp [hxa]
          · simp only [hx, ↓reduceIte, ihL]
            by_cases hxa : x = a
            · subst hxa; simp [d0, hx]
            · simp [hxa]
      rw [hcnt]
      by_cases h : d0 = d
      · subst h; simp [hnd.1]
      · simp [h]
  change (List.map (fun d => List.count a (L.filter (fun x => ((x >>> shift) &&& 15) == d))) (List.range 16)).sum = List.count a L
  rw [hsum (List.range 16) List.nodup_range]
  simp [List.mem_range, hd0]

def radixSort20 (L : List ℕ) : List ℕ :=
  radixPass16 16 (radixPass16 12 (radixPass16 8 (radixPass16 4 (radixPass16 0 L))))

lemma radixSort20_perm (L : List ℕ) : (radixSort20 L).Perm L :=
  (radixPass16_perm 16 _).trans <| (radixPass16_perm 12 _).trans <|
    (radixPass16_perm 8 _).trans <| (radixPass16_perm 4 _).trans (radixPass16_perm 0 L)

set_option maxRecDepth 200000 in
private lemma expandPairs5_eq_genPerms5 : radixSort20 expandPairs5 = genPerms 5 := by decide +kernel

set_option maxRecDepth 400000 in
private lemma expandPairs6_eq_genPerms6 : radixSort20 expandPairs6 = genPerms 6 := by decide +kernel

lemma expandPairs5_perm : expandPairs5.Perm (genPerms 5) :=
  (radixSort20_perm expandPairs5).symm.trans (by rw [expandPairs5_eq_genPerms5])

lemma expandPairs6_perm : expandPairs6.Perm (genPerms 6) :=
  (radixSort20_perm expandPairs6).symm.trans (by rw [expandPairs6_eq_genPerms6])

/-- Fast simultaneous `(raw_wmt, raw_wst)` counter for `n = 5` (~32 ops/key!). -/
def fastMoments5 (g r : ℕ) : ℕ × ℕ :=
  pairs5.foldl (fun acc ⟨v0, v1, triples⟩ =>
    if hasEdge r v0 v1 then
      triples.foldl (fun acc2 ⟨v2, a, b⟩ =>
        if hasEdge g v0 v2 && hasEdge g v1 v2 then
          let cmt := if hasEdge g a b && (hasEdge g v0 a || hasEdge g v1 a) &&
                        (hasEdge g v0 b || hasEdge g v1 b) then acc2.1 + 2 else acc2.1
          let cst := if hasEdge r a b then acc2.2 + 2 else acc2.2
          (cmt, cst)
        else acc2) acc
    else acc) (0, 0)

/-- Fast simultaneous `(raw_wmm, raw_wms, raw_wss)` counter for `n = 6` (~78 ops/key!). -/
def fastMoments6 (g r : ℕ) : ℕ × ℕ × ℕ :=
  pairs6.foldl (fun acc ⟨v0, v1, quads⟩ =>
    if hasEdge r v0 v1 then
      quads.foldl (fun acc2 ⟨p1, p2, q1, q2⟩ =>
        let m1 := hasEdge g p1 p2 && (hasEdge g v0 p1 || hasEdge g v1 p1) &&
                  (hasEdge g v0 p2 || hasEdge g v1 p2)
        let m2 := hasEdge g q1 q2 && (hasEdge g v0 q1 || hasEdge g v1 q1) &&
                  (hasEdge g v0 q2 || hasEdge g v1 q2)
        let r1 := hasEdge r p1 p2
        let r2 := hasEdge r q1 q2
        let cmm := if m1 && m2 then acc2.1 + 4 else acc2.1
        let cms := if m1 && r2 then acc2.2.1 + 4 else acc2.2.1
        let css := if r1 && r2 then acc2.2.2 + 4 else acc2.2.2
        (cmm, cms, css)) acc
    else acc) (0, 0, 0)

private lemma pairs5_lt :
    pairs5.all (fun ⟨v0, v1, ts⟩ => decide (v0 < 8 ∧ v1 < 8) &&
      ts.all (fun ⟨v2, a, b⟩ => decide (v2 < 8 ∧ a < 8 ∧ b < 8))) = true := by decide +kernel

private lemma pairs6_lt :
    pairs6.all (fun ⟨v0, v1, qs⟩ => decide (v0 < 8 ∧ v1 < 8) &&
      qs.all (fun ⟨p1, p2, q1, q2⟩ => decide (p1 < 8 ∧ p2 < 8 ∧ q1 < 8 ∧ q2 < 8))) = true := by decide +kernel

private lemma testBit_lt_8 {v : ℕ} (hv : v < 8) (k : ℕ) (hk : 3 ≤ k) : v.testBit k = false := by
  have hv' : v < 2 ^ 3 := hv
  exact testBit_false_of_lt_pow (lt_of_lt_of_le hv' (Nat.pow_le_pow_right (by omega) hk))

private lemma pack5_bits {v0 v1 v2 v3 v4 : ℕ}
    (h0 : v0 < 8) (h1 : v1 < 8) (h2 : v2 < 8) (h3 : v3 < 8) (h4 : v4 < 8) :
    (pack5 v0 v1 v2 v3 v4 &&& 7) = v0 ∧
    ((pack5 v0 v1 v2 v3 v4 >>> 3) &&& 7) = v1 ∧
    ((pack5 v0 v1 v2 v3 v4 >>> 6) &&& 7) = v2 ∧
    ((pack5 v0 v1 v2 v3 v4 >>> 9) &&& 7) = v3 ∧
    ((pack5 v0 v1 v2 v3 v4 >>> 12) &&& 7) = v4 := by
  have h7 : (7 : ℕ) = 2 ^ 3 - 1 := rfl
  unfold pack5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro k; rw [h7, Nat.testBit_and, Nat.testBit_two_pow_sub_one]; by_cases hk : k < 3)
  · simp only [hk, decide_true, Bool.and_true, Nat.testBit_or, Nat.testBit_shiftLeft,
      show ¬ (3 ≤ k) by omega, show ¬ (6 ≤ k) by omega, show ¬ (9 ≤ k) by omega, show ¬ (12 ≤ k) by omega,
      decide_false, Bool.false_and, Bool.or_false]
  · simp only [hk, decide_false, Bool.and_false, testBit_lt_8 h0 k (by omega)]
  · simp only [hk, decide_true, Bool.and_true, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft,
      testBit_lt_8 h0 (3 + k) (by omega), show 3 ≤ 3 + k by omega, show ¬ (6 ≤ 3 + k) by omega,
      show ¬ (9 ≤ 3 + k) by omega, show ¬ (12 ≤ 3 + k) by omega, decide_true, decide_false,
      Bool.false_or, Bool.true_and, Bool.false_and, Bool.or_false, show 3 + k - 3 = k by omega]
  · simp only [hk, decide_false, Bool.and_false, testBit_lt_8 h1 k (by omega)]
  · simp only [hk, decide_true, Bool.and_true, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft,
      testBit_lt_8 h0 (6 + k) (by omega), show 3 ≤ 6 + k by omega, show 6 ≤ 6 + k by omega,
      show ¬ (9 ≤ 6 + k) by omega, show ¬ (12 ≤ 6 + k) by omega, decide_true, decide_false,
      show 6 + k - 3 = 3 + k by omega, testBit_lt_8 h1 (3 + k) (by omega), show 6 + k - 6 = k by omega,
      Bool.false_or, Bool.true_and, Bool.false_and, Bool.or_false]
  · simp only [hk, decide_false, Bool.and_false, testBit_lt_8 h2 k (by omega)]
  · simp only [hk, decide_true, Bool.and_true, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft,
      testBit_lt_8 h0 (9 + k) (by omega), show 3 ≤ 9 + k by omega, show 6 ≤ 9 + k by omega,
      show 9 ≤ 9 + k by omega, show ¬ (12 ≤ 9 + k) by omega, decide_true, decide_false,
      show 9 + k - 3 = 6 + k by omega, testBit_lt_8 h1 (6 + k) (by omega),
      show 9 + k - 6 = 3 + k by omega, testBit_lt_8 h2 (3 + k) (by omega),
      show 9 + k - 9 = k by omega, Bool.false_or, Bool.true_and, Bool.false_and, Bool.or_false]
  · simp only [hk, decide_false, Bool.and_false, testBit_lt_8 h3 k (by omega)]
  · simp only [hk, decide_true, Bool.and_true, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft,
      testBit_lt_8 h0 (12 + k) (by omega), show 3 ≤ 12 + k by omega, show 6 ≤ 12 + k by omega,
      show 9 ≤ 12 + k by omega, show 12 ≤ 12 + k by omega, decide_true,
      show 12 + k - 3 = 9 + k by omega, testBit_lt_8 h1 (9 + k) (by omega),
      show 12 + k - 6 = 6 + k by omega, testBit_lt_8 h2 (6 + k) (by omega),
      show 12 + k - 9 = 3 + k by omega, testBit_lt_8 h3 (3 + k) (by omega),
      show 12 + k - 12 = k by omega, Bool.false_or, Bool.true_and]
  · simp only [hk, decide_false, Bool.and_false, testBit_lt_8 h4 k (by omega)]

private lemma pack6_bits {v0 v1 v2 v3 v4 v5 : ℕ}
    (h0 : v0 < 8) (h1 : v1 < 8) (h2 : v2 < 8) (h3 : v3 < 8) (h4 : v4 < 8) (h5 : v5 < 8) :
    (pack6 v0 v1 v2 v3 v4 v5 &&& 7) = v0 ∧
    ((pack6 v0 v1 v2 v3 v4 v5 >>> 3) &&& 7) = v1 ∧
    ((pack6 v0 v1 v2 v3 v4 v5 >>> 6) &&& 7) = v2 ∧
    ((pack6 v0 v1 v2 v3 v4 v5 >>> 9) &&& 7) = v3 ∧
    ((pack6 v0 v1 v2 v3 v4 v5 >>> 12) &&& 7) = v4 ∧
    ((pack6 v0 v1 v2 v3 v4 v5 >>> 15) &&& 7) = v5 := by
  have h7 : (7 : ℕ) = 2 ^ 3 - 1 := rfl
  unfold pack6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro k; rw [h7, Nat.testBit_and, Nat.testBit_two_pow_sub_one]; by_cases hk : k < 3)
  · simp only [hk, decide_true, Bool.and_true, Nat.testBit_or, Nat.testBit_shiftLeft,
      show ¬ (3 ≤ k) by omega, show ¬ (6 ≤ k) by omega, show ¬ (9 ≤ k) by omega,
      show ¬ (12 ≤ k) by omega, show ¬ (15 ≤ k) by omega, decide_false, Bool.false_and, Bool.or_false]
  · simp only [hk, decide_false, Bool.and_false, testBit_lt_8 h0 k (by omega)]
  · simp only [hk, decide_true, Bool.and_true, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft,
      testBit_lt_8 h0 (3 + k) (by omega), show 3 ≤ 3 + k by omega, show ¬ (6 ≤ 3 + k) by omega,
      show ¬ (9 ≤ 3 + k) by omega, show ¬ (12 ≤ 3 + k) by omega, show ¬ (15 ≤ 3 + k) by omega,
      decide_true, decide_false, Bool.false_or, Bool.true_and, Bool.false_and, Bool.or_false,
      show 3 + k - 3 = k by omega]
  · simp only [hk, decide_false, Bool.and_false, testBit_lt_8 h1 k (by omega)]
  · simp only [hk, decide_true, Bool.and_true, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft,
      testBit_lt_8 h0 (6 + k) (by omega), show 3 ≤ 6 + k by omega, show 6 ≤ 6 + k by omega,
      show ¬ (9 ≤ 6 + k) by omega, show ¬ (12 ≤ 6 + k) by omega, show ¬ (15 ≤ 6 + k) by omega,
      decide_true, decide_false, show 6 + k - 3 = 3 + k by omega, testBit_lt_8 h1 (3 + k) (by omega),
      show 6 + k - 6 = k by omega, Bool.false_or, Bool.true_and, Bool.false_and, Bool.or_false]
  · simp only [hk, decide_false, Bool.and_false, testBit_lt_8 h2 k (by omega)]
  · simp only [hk, decide_true, Bool.and_true, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft,
      testBit_lt_8 h0 (9 + k) (by omega), show 3 ≤ 9 + k by omega, show 6 ≤ 9 + k by omega,
      show 9 ≤ 9 + k by omega, show ¬ (12 ≤ 9 + k) by omega, show ¬ (15 ≤ 9 + k) by omega,
      decide_true, decide_false, show 9 + k - 3 = 6 + k by omega, testBit_lt_8 h1 (6 + k) (by omega),
      show 9 + k - 6 = 3 + k by omega, testBit_lt_8 h2 (3 + k) (by omega), show 9 + k - 9 = k by omega,
      Bool.false_or, Bool.true_and, Bool.false_and, Bool.or_false]
  · simp only [hk, decide_false, Bool.and_false, testBit_lt_8 h3 k (by omega)]
  · simp only [hk, decide_true, Bool.and_true, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft,
      testBit_lt_8 h0 (12 + k) (by omega), show 3 ≤ 12 + k by omega, show 6 ≤ 12 + k by omega,
      show 9 ≤ 12 + k by omega, show 12 ≤ 12 + k by omega, show ¬ (15 ≤ 12 + k) by omega,
      decide_true, decide_false, show 12 + k - 3 = 9 + k by omega, testBit_lt_8 h1 (9 + k) (by omega),
      show 12 + k - 6 = 6 + k by omega, testBit_lt_8 h2 (6 + k) (by omega),
      show 12 + k - 9 = 3 + k by omega, testBit_lt_8 h3 (3 + k) (by omega),
      show 12 + k - 12 = k by omega, Bool.false_or, Bool.true_and, Bool.false_and, Bool.or_false]
  · simp only [hk, decide_false, Bool.and_false, testBit_lt_8 h4 k (by omega)]
  · simp only [hk, decide_true, Bool.and_true, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft,
      testBit_lt_8 h0 (15 + k) (by omega), show 3 ≤ 15 + k by omega, show 6 ≤ 15 + k by omega,
      show 9 ≤ 15 + k by omega, show 12 ≤ 15 + k by omega, show 15 ≤ 15 + k by omega, decide_true,
      show 15 + k - 3 = 12 + k by omega, testBit_lt_8 h1 (12 + k) (by omega),
      show 15 + k - 6 = 9 + k by omega, testBit_lt_8 h2 (9 + k) (by omega),
      show 15 + k - 9 = 6 + k by omega, testBit_lt_8 h3 (6 + k) (by omega),
      show 15 + k - 12 = 3 + k by omega, testBit_lt_8 h4 (3 + k) (by omega),
      show 15 + k - 15 = k by omega, Bool.false_or, Bool.true_and]
  · simp only [hk, decide_false, Bool.and_false, testBit_lt_8 h5 k (by omega)]

lemma fastMoments5_eq (g r : ℕ) :
    (fastMoments5 g r).1 = ((genPerms 5).filter (fun p => matchPerm .wmt g r p)).length ∧
    (fastMoments5 g r).2 = ((genPerms 5).filter (fun p => matchPerm .wst g r p)).length := by
  have hp1 : ((genPerms 5).filter (fun p => matchPerm .wmt g r p)).length =
      (expandPairs5.filter (fun p => matchPerm .wmt g r p)).length :=
    (expandPairs5_perm.filter _).length_eq.symm
  have hp2 : ((genPerms 5).filter (fun p => matchPerm .wst g r p)).length =
      (expandPairs5.filter (fun p => matchPerm .wst g r p)).length :=
    (expandPairs5_perm.filter _).length_eq.symm
  rw [hp1, hp2]
  have hgen : ∀ (L : List (ℕ × ℕ × List (ℕ × ℕ × ℕ))) (init : ℕ × ℕ),
      (∀ x ∈ L, x.1 < 8 ∧ x.2.1 < 8 ∧ ∀ t ∈ x.2.2, t.1 < 8 ∧ t.2.1 < 8 ∧ t.2.2 < 8) →
      let res := L.foldl (fun acc ⟨v0, v1, triples⟩ =>
        if hasEdge r v0 v1 then
          triples.foldl (fun acc2 ⟨v2, a, b⟩ =>
            if hasEdge g v0 v2 && hasEdge g v1 v2 then
              let cmt := if hasEdge g a b && (hasEdge g v0 a || hasEdge g v1 a) &&
                            (hasEdge g v0 b || hasEdge g v1 b) then acc2.1 + 2 else acc2.1
              let cst := if hasEdge r a b then acc2.2 + 2 else acc2.2
              (cmt, cst)
            else acc2) acc
        else acc) init
      let flat := L.flatMap fun ⟨v0, v1, triples⟩ =>
        triples.flatMap fun ⟨v2, a, b⟩ => [pack5 v0 v1 a b v2, pack5 v0 v1 b a v2]
      res.1 = init.1 + (flat.filter (fun p => matchPerm .wmt g r p)).length ∧
      res.2 = init.2 + (flat.filter (fun p => matchPerm .wst g r p)).length := by
    intro L
    induction L with
    | nil => intro init _; simp
    | cons x xs ih =>
      intro init hlt
      rcases x with ⟨v0, v1, triples⟩
      have hx := hlt (v0, v1, triples) List.mem_cons_self
      have hxs : ∀ y ∈ xs, y.1 < 8 ∧ y.2.1 < 8 ∧ ∀ t ∈ y.2.2, t.1 < 8 ∧ t.2.1 < 8 ∧ t.2.2 < 8 :=
        fun y hy => hlt y (List.mem_cons_of_mem _ hy)
      simp only [List.foldl_cons, List.flatMap_cons, List.filter_append, List.length_append]
      have hinner : ∀ (T : List (ℕ × ℕ × ℕ)) (a0 : ℕ × ℕ),
          (∀ t ∈ T, t.1 < 8 ∧ t.2.1 < 8 ∧ t.2.2 < 8) →
          let rT := if hasEdge r v0 v1 then
            T.foldl (fun acc2 ⟨v2, a, b⟩ =>
              if hasEdge g v0 v2 && hasEdge g v1 v2 then
                let cmt := if hasEdge g a b && (hasEdge g v0 a || hasEdge g v1 a) &&
                              (hasEdge g v0 b || hasEdge g v1 b) then acc2.1 + 2 else acc2.1
                let cst := if hasEdge r a b then acc2.2 + 2 else acc2.2
                (cmt, cst)
              else acc2) a0 else a0
          let fT := T.flatMap fun ⟨v2, a, b⟩ => [pack5 v0 v1 a b v2, pack5 v0 v1 b a v2]
          rT.1 = a0.1 + (fT.filter (fun p => matchPerm .wmt g r p)).length ∧
          rT.2 = a0.2 + (fT.filter (fun p => matchPerm .wst g r p)).length := by
        intro T
        induction T with
        | nil => intro a0 _; split_ifs <;> simp
        | cons t ts iht =>
          intro a0 hT
          rcases t with ⟨v2, a, b⟩
          have ht := hT (v2, a, b) List.mem_cons_self
          have hts : ∀ u ∈ ts, u.1 < 8 ∧ u.2.1 < 8 ∧ u.2.2 < 8 :=
            fun u hu => hT u (List.mem_cons_of_mem _ hu)
          have hb1 := pack5_bits hx.1 hx.2.1 ht.2.1 ht.2.2 ht.1
          have hb2 := pack5_bits hx.1 hx.2.1 ht.2.2 ht.2.1 ht.1
          have hmt1 : matchPerm .wmt g r (pack5 v0 v1 a b v2) =
              (hasEdge r v0 v1 && hasEdge g v0 v2 && hasEdge g v1 v2 &&
               (hasEdge g a b && (hasEdge g v0 a || hasEdge g v1 a) && (hasEdge g v0 b || hasEdge g v1 b))) := by
            unfold matchPerm; dsimp only
            rw [hb1.1, hb1.2.1, hb1.2.2.1, hb1.2.2.2.1, hb1.2.2.2.2]
            cases hasEdge r v0 v1 <;> cases hasEdge g v0 v2 <;> cases hasEdge g v1 v2 <;>
              cases hasEdge g a b <;> cases (hasEdge g v0 a || hasEdge g v1 a) <;>
              cases (hasEdge g v0 b || hasEdge g v1 b) <;> rfl
          have hmt2 : matchPerm .wmt g r (pack5 v0 v1 b a v2) =
              (hasEdge r v0 v1 && hasEdge g v0 v2 && hasEdge g v1 v2 &&
               (hasEdge g a b && (hasEdge g v0 a || hasEdge g v1 a) && (hasEdge g v0 b || hasEdge g v1 b))) := by
            unfold matchPerm; dsimp only
            rw [hb2.1, hb2.2.1, hb2.2.2.1, hb2.2.2.2.1, hb2.2.2.2.2, hasEdge_symm g b a]
            cases hasEdge r v0 v1 <;> cases hasEdge g v0 v2 <;> cases hasEdge g v1 v2 <;>
              cases hasEdge g a b <;> cases (hasEdge g v0 a || hasEdge g v1 a) <;>
              cases (hasEdge g v0 b || hasEdge g v1 b) <;> rfl
          have hst1 : matchPerm .wst g r (pack5 v0 v1 a b v2) =
              (hasEdge r v0 v1 && hasEdge g v0 v2 && hasEdge g v1 v2 && hasEdge r a b) := by
            unfold matchPerm; dsimp only
            rw [hb1.1, hb1.2.1, hb1.2.2.1, hb1.2.2.2.1, hb1.2.2.2.2]
            cases hasEdge r v0 v1 <;> cases hasEdge g v0 v2 <;> cases hasEdge g v1 v2 <;>
              cases hasEdge r a b <;> rfl
          have hst2 : matchPerm .wst g r (pack5 v0 v1 b a v2) =
              (hasEdge r v0 v1 && hasEdge g v0 v2 && hasEdge g v1 v2 && hasEdge r a b) := by
            unfold matchPerm; dsimp only
            rw [hb2.1, hb2.2.1, hb2.2.2.1, hb2.2.2.2.1, hb2.2.2.2.2, hasEdge_symm r b a]
            cases hasEdge r v0 v1 <;> cases hasEdge g v0 v2 <;> cases hasEdge g v1 v2 <;>
              cases hasEdge r a b <;> rfl
          simp only [List.flatMap_cons, List.filter_append, List.length_append, List.filter_cons,
            List.filter_nil, hmt1, hmt2, hst1, hst2]
          by_cases hr01 : hasEdge r v0 v1 = true
          · simp only [hr01, ↓reduceIte, List.foldl_cons, Bool.true_and]
            set b1 := hasEdge g v0 v2
            set b2 := hasEdge g v1 v2
            set bmt := hasEdge g a b && (hasEdge g v0 a || hasEdge g v1 a) && (hasEdge g v0 b || hasEdge g v1 b)
            set bst := hasEdge r a b
            have hrec := iht (if (b1 && b2) = true then
              (if bmt = true then a0.1 + 2 else a0.1, if bst = true then a0.2 + 2 else a0.2) else a0) hts
            simp only [hr01, ↓reduceIte] at hrec
            rw [hrec.1, hrec.2]
            cases b1 <;> cases b2 <;> cases bmt <;> cases bst <;>
              (simp only [Bool.and_true, Bool.and_false,
                Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil];
               constructor <;> omega)
          · have hr01f : hasEdge r v0 v1 = false := Bool.eq_false_iff.mpr hr01
            simp only [hr01f, Bool.false_eq_true, ↓reduceIte, Bool.false_and, List.length_nil, Nat.zero_add]
            have hrec := iht a0 hts
            simp only [hr01f, Bool.false_eq_true, ↓reduceIte] at hrec
            exact hrec
      have h1 := hinner triples init hx.2.2
      have h2 := ih (if hasEdge r v0 v1 then
        triples.foldl (fun acc2 ⟨v2, a, b⟩ =>
          if hasEdge g v0 v2 && hasEdge g v1 v2 then
            let cmt := if hasEdge g a b && (hasEdge g v0 a || hasEdge g v1 a) &&
                          (hasEdge g v0 b || hasEdge g v1 b) then acc2.1 + 2 else acc2.1
            let cst := if hasEdge r a b then acc2.2 + 2 else acc2.2
            (cmt, cst)
          else acc2) init else init) hxs
      dsimp only at h1 h2 ⊢
      rw [h2.1, h2.2, h1.1, h1.2]
      constructor <;> omega
  have hall : ∀ x ∈ pairs5, x.1 < 8 ∧ x.2.1 < 8 ∧ ∀ t ∈ x.2.2, t.1 < 8 ∧ t.2.1 < 8 ∧ t.2.2 < 8 := by
    intro x hx
    have h := List.all_eq_true.mp pairs5_lt x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  simpa [fastMoments5, expandPairs5] using hgen pairs5 (0, 0) hall

lemma fastMoments6_eq (g r : ℕ) :
    (fastMoments6 g r).1 = ((genPerms 6).filter (fun p => matchPerm .wmm g r p)).length ∧
    (fastMoments6 g r).2.1 = ((genPerms 6).filter (fun p => matchPerm .wms g r p)).length ∧
    (fastMoments6 g r).2.2 = ((genPerms 6).filter (fun p => matchPerm .wss g r p)).length := by
  have hp1 : ((genPerms 6).filter (fun p => matchPerm .wmm g r p)).length =
      (expandPairs6.filter (fun p => matchPerm .wmm g r p)).length :=
    (expandPairs6_perm.filter _).length_eq.symm
  have hp2 : ((genPerms 6).filter (fun p => matchPerm .wms g r p)).length =
      (expandPairs6.filter (fun p => matchPerm .wms g r p)).length :=
    (expandPairs6_perm.filter _).length_eq.symm
  have hp3 : ((genPerms 6).filter (fun p => matchPerm .wss g r p)).length =
      (expandPairs6.filter (fun p => matchPerm .wss g r p)).length :=
    (expandPairs6_perm.filter _).length_eq.symm
  rw [hp1, hp2, hp3]
  have hgen : ∀ (L : List (ℕ × ℕ × List (ℕ × ℕ × ℕ × ℕ))) (init : ℕ × ℕ × ℕ),
      (∀ x ∈ L, x.1 < 8 ∧ x.2.1 < 8 ∧ ∀ q ∈ x.2.2, q.1 < 8 ∧ q.2.1 < 8 ∧ q.2.2.1 < 8 ∧ q.2.2.2 < 8) →
      let res := L.foldl (fun acc ⟨v0, v1, quads⟩ =>
        if hasEdge r v0 v1 then
          quads.foldl (fun acc2 ⟨p1, p2, q1, q2⟩ =>
            let m1 := hasEdge g p1 p2 && (hasEdge g v0 p1 || hasEdge g v1 p1) &&
                      (hasEdge g v0 p2 || hasEdge g v1 p2)
            let m2 := hasEdge g q1 q2 && (hasEdge g v0 q1 || hasEdge g v1 q1) &&
                      (hasEdge g v0 q2 || hasEdge g v1 q2)
            let r1 := hasEdge r p1 p2
            let r2 := hasEdge r q1 q2
            (if m1 && m2 then acc2.1 + 4 else acc2.1,
             if m1 && r2 then acc2.2.1 + 4 else acc2.2.1,
             if r1 && r2 then acc2.2.2 + 4 else acc2.2.2)) acc
        else acc) init
      let flat := L.flatMap fun ⟨v0, v1, quads⟩ =>
        quads.flatMap fun ⟨p1, p2, q1, q2⟩ =>
          [pack6 v0 v1 p1 p2 q1 q2, pack6 v0 v1 p2 p1 q1 q2,
           pack6 v0 v1 p1 p2 q2 q1, pack6 v0 v1 p2 p1 q2 q1]
      res.1 = init.1 + (flat.filter (fun p => matchPerm .wmm g r p)).length ∧
      res.2.1 = init.2.1 + (flat.filter (fun p => matchPerm .wms g r p)).length ∧
      res.2.2 = init.2.2 + (flat.filter (fun p => matchPerm .wss g r p)).length := by
    intro L
    induction L with
    | nil => intro init _; simp
    | cons x xs ih =>
      intro init hlt
      rcases x with ⟨v0, v1, quads⟩
      have hx := hlt (v0, v1, quads) List.mem_cons_self
      have hxs : ∀ y ∈ xs, y.1 < 8 ∧ y.2.1 < 8 ∧ ∀ q ∈ y.2.2, q.1 < 8 ∧ q.2.1 < 8 ∧ q.2.2.1 < 8 ∧ q.2.2.2 < 8 :=
        fun y hy => hlt y (List.mem_cons_of_mem _ hy)
      simp only [List.foldl_cons, List.flatMap_cons, List.filter_append, List.length_append]
      have hinner : ∀ (Q : List (ℕ × ℕ × ℕ × ℕ)) (a0 : ℕ × ℕ × ℕ),
          (∀ q ∈ Q, q.1 < 8 ∧ q.2.1 < 8 ∧ q.2.2.1 < 8 ∧ q.2.2.2 < 8) →
          let rQ := if hasEdge r v0 v1 then
            Q.foldl (fun acc2 ⟨p1, p2, q1, q2⟩ =>
              let m1 := hasEdge g p1 p2 && (hasEdge g v0 p1 || hasEdge g v1 p1) &&
                        (hasEdge g v0 p2 || hasEdge g v1 p2)
              let m2 := hasEdge g q1 q2 && (hasEdge g v0 q1 || hasEdge g v1 q1) &&
                        (hasEdge g v0 q2 || hasEdge g v1 q2)
              let r1 := hasEdge r p1 p2
              let r2 := hasEdge r q1 q2
              (if m1 && m2 then acc2.1 + 4 else acc2.1,
               if m1 && r2 then acc2.2.1 + 4 else acc2.2.1,
               if r1 && r2 then acc2.2.2 + 4 else acc2.2.2)) a0 else a0
          let fQ := Q.flatMap fun ⟨p1, p2, q1, q2⟩ =>
            [pack6 v0 v1 p1 p2 q1 q2, pack6 v0 v1 p2 p1 q1 q2,
             pack6 v0 v1 p1 p2 q2 q1, pack6 v0 v1 p2 p1 q2 q1]
          rQ.1 = a0.1 + (fQ.filter (fun p => matchPerm .wmm g r p)).length ∧
          rQ.2.1 = a0.2.1 + (fQ.filter (fun p => matchPerm .wms g r p)).length ∧
          rQ.2.2 = a0.2.2 + (fQ.filter (fun p => matchPerm .wss g r p)).length := by
        intro Q
        induction Q with
        | nil => intro a0 _; split_ifs <;> simp
        | cons q qs ihq =>
          intro a0 hQ
          rcases q with ⟨p1, p2, q1, q2⟩
          have hq := hQ (p1, p2, q1, q2) List.mem_cons_self
          have hqs : ∀ u ∈ qs, u.1 < 8 ∧ u.2.1 < 8 ∧ u.2.2.1 < 8 ∧ u.2.2.2 < 8 :=
            fun u hu => hQ u (List.mem_cons_of_mem _ hu)
          let m1 := hasEdge g p1 p2 && (hasEdge g v0 p1 || hasEdge g v1 p1) && (hasEdge g v0 p2 || hasEdge g v1 p2)
          let m2 := hasEdge g q1 q2 && (hasEdge g v0 q1 || hasEdge g v1 q1) && (hasEdge g v0 q2 || hasEdge g v1 q2)
          let r1 := hasEdge r p1 p2
          let r2 := hasEdge r q1 q2
          have hb1 := pack6_bits hx.1 hx.2.1 hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
          have hb2 := pack6_bits hx.1 hx.2.1 hq.2.1 hq.1 hq.2.2.1 hq.2.2.2
          have hb3 := pack6_bits hx.1 hx.2.1 hq.1 hq.2.1 hq.2.2.2 hq.2.2.1
          have hb4 := pack6_bits hx.1 hx.2.1 hq.2.1 hq.1 hq.2.2.2 hq.2.2.1
          have hsym_m : ∀ a b,
              (hasEdge g b a && (hasEdge g v0 b || hasEdge g v1 b) && (hasEdge g v0 a || hasEdge g v1 a)) =
              (hasEdge g a b && (hasEdge g v0 a || hasEdge g v1 a) && (hasEdge g v0 b || hasEdge g v1 b)) := by
            intro a b; rw [hasEdge_symm g b a]
            cases hasEdge g a b <;> cases (hasEdge g v0 a || hasEdge g v1 a) <;>
              cases (hasEdge g v0 b || hasEdge g v1 b) <;> rfl
          have hmm : ∀ x ∈ ([pack6 v0 v1 p1 p2 q1 q2, pack6 v0 v1 p2 p1 q1 q2,
              pack6 v0 v1 p1 p2 q2 q1, pack6 v0 v1 p2 p1 q2 q1] : List ℕ),
              matchPerm .wmm g r x = (hasEdge r v0 v1 && m1 && m2) := by
            intro x hx'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
            rcases hx' with rfl | rfl | rfl | rfl <;>
              (unfold matchPerm; dsimp only [m1, m2]
               first | rw [hb1.1, hb1.2.1, hb1.2.2.1, hb1.2.2.2.1, hb1.2.2.2.2.1, hb1.2.2.2.2.2]
                     | rw [hb2.1, hb2.2.1, hb2.2.2.1, hb2.2.2.2.1, hb2.2.2.2.2.1, hb2.2.2.2.2.2, hasEdge_symm g p2 p1]
                     | rw [hb3.1, hb3.2.1, hb3.2.2.1, hb3.2.2.2.1, hb3.2.2.2.2.1, hb3.2.2.2.2.2, hasEdge_symm g q2 q1]
                     | rw [hb4.1, hb4.2.1, hb4.2.2.1, hb4.2.2.2.1, hb4.2.2.2.2.1, hb4.2.2.2.2.2, hasEdge_symm g p2 p1, hasEdge_symm g q2 q1]
               cases hasEdge r v0 v1 <;> cases hasEdge g p1 p2 <;>
                 cases (hasEdge g v0 p1 || hasEdge g v1 p1) <;> cases (hasEdge g v0 p2 || hasEdge g v1 p2) <;>
                 cases hasEdge g q1 q2 <;> cases (hasEdge g v0 q1 || hasEdge g v1 q1) <;>
                 cases (hasEdge g v0 q2 || hasEdge g v1 q2) <;> rfl)
          have hms : ∀ x ∈ ([pack6 v0 v1 p1 p2 q1 q2, pack6 v0 v1 p2 p1 q1 q2,
              pack6 v0 v1 p1 p2 q2 q1, pack6 v0 v1 p2 p1 q2 q1] : List ℕ),
              matchPerm .wms g r x = (hasEdge r v0 v1 && m1 && r2) := by
            intro x hx'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
            rcases hx' with rfl | rfl | rfl | rfl <;>
              (unfold matchPerm; dsimp only [m1, r2]
               first | rw [hb1.1, hb1.2.1, hb1.2.2.1, hb1.2.2.2.1, hb1.2.2.2.2.1, hb1.2.2.2.2.2]
                     | rw [hb2.1, hb2.2.1, hb2.2.2.1, hb2.2.2.2.1, hb2.2.2.2.2.1, hb2.2.2.2.2.2, hasEdge_symm g p2 p1]
                     | rw [hb3.1, hb3.2.1, hb3.2.2.1, hb3.2.2.2.1, hb3.2.2.2.2.1, hb3.2.2.2.2.2, hasEdge_symm r q2 q1]
                     | rw [hb4.1, hb4.2.1, hb4.2.2.1, hb4.2.2.2.1, hb4.2.2.2.2.1, hb4.2.2.2.2.2, hasEdge_symm g p2 p1, hasEdge_symm r q2 q1]
               cases hasEdge r v0 v1 <;> cases hasEdge g p1 p2 <;>
                 cases (hasEdge g v0 p1 || hasEdge g v1 p1) <;> cases (hasEdge g v0 p2 || hasEdge g v1 p2) <;>
                 cases hasEdge r q1 q2 <;> rfl)
          have hss : ∀ x ∈ ([pack6 v0 v1 p1 p2 q1 q2, pack6 v0 v1 p2 p1 q1 q2,
              pack6 v0 v1 p1 p2 q2 q1, pack6 v0 v1 p2 p1 q2 q1] : List ℕ),
              matchPerm .wss g r x = (hasEdge r v0 v1 && r1 && r2) := by
            intro x hx'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
            rcases hx' with rfl | rfl | rfl | rfl <;>
              (unfold matchPerm; dsimp only [r1, r2]
               first | rw [hb1.1, hb1.2.1, hb1.2.2.1, hb1.2.2.2.1, hb1.2.2.2.2.1, hb1.2.2.2.2.2]
                     | rw [hb2.1, hb2.2.1, hb2.2.2.1, hb2.2.2.2.1, hb2.2.2.2.2.1, hb2.2.2.2.2.2, hasEdge_symm r p2 p1]
                     | rw [hb3.1, hb3.2.1, hb3.2.2.1, hb3.2.2.2.1, hb3.2.2.2.2.1, hb3.2.2.2.2.2, hasEdge_symm r q2 q1]
                     | rw [hb4.1, hb4.2.1, hb4.2.2.1, hb4.2.2.2.1, hb4.2.2.2.2.1, hb4.2.2.2.2.2, hasEdge_symm r p2 p1, hasEdge_symm r q2 q1])
          have hm1' := hmm (pack6 v0 v1 p1 p2 q1 q2) (by simp)
          have hm2' := hmm (pack6 v0 v1 p2 p1 q1 q2) (by simp)
          have hm3' := hmm (pack6 v0 v1 p1 p2 q2 q1) (by simp)
          have hm4' := hmm (pack6 v0 v1 p2 p1 q2 q1) (by simp)
          have hs1' := hms (pack6 v0 v1 p1 p2 q1 q2) (by simp)
          have hs2' := hms (pack6 v0 v1 p2 p1 q1 q2) (by simp)
          have hs3' := hms (pack6 v0 v1 p1 p2 q2 q1) (by simp)
          have hs4' := hms (pack6 v0 v1 p2 p1 q2 q1) (by simp)
          have hz1' := hss (pack6 v0 v1 p1 p2 q1 q2) (by simp)
          have hz2' := hss (pack6 v0 v1 p2 p1 q1 q2) (by simp)
          have hz3' := hss (pack6 v0 v1 p1 p2 q2 q1) (by simp)
          have hz4' := hss (pack6 v0 v1 p2 p1 q2 q1) (by simp)
          simp only [List.flatMap_cons, List.filter_append, List.length_append, List.filter_cons,
            List.filter_nil, hm1', hm2', hm3', hm4', hs1', hs2', hs3', hs4', hz1', hz2', hz3', hz4']
          by_cases hr01 : hasEdge r v0 v1 = true
          · simp only [hr01, ↓reduceIte, List.foldl_cons, Bool.true_and]
            have hrec := ihq (if (m1 && m2) = true then a0.1 + 4 else a0.1,
              if (m1 && r2) = true then a0.2.1 + 4 else a0.2.1,
              if (r1 && r2) = true then a0.2.2 + 4 else a0.2.2) hqs
            simp only [hr01, ↓reduceIte] at hrec
            rw [hrec.1, hrec.2.1, hrec.2.2]
            cases m1 <;> cases m2 <;> cases r1 <;> cases r2 <;> (simp; try omega)
          · have hr01f : hasEdge r v0 v1 = false := Bool.eq_false_iff.mpr hr01
            simp only [hr01f, Bool.false_eq_true, ↓reduceIte, Bool.false_and, List.length_nil, Nat.zero_add]
            have hrec := ihq a0 hqs
            simp only [hr01f, Bool.false_eq_true, ↓reduceIte] at hrec
            exact hrec
      have h1 := hinner quads init hx.2.2
      have h2 := ih (if hasEdge r v0 v1 then
        quads.foldl (fun acc2 ⟨p1, p2, q1, q2⟩ =>
          let m1 := hasEdge g p1 p2 && (hasEdge g v0 p1 || hasEdge g v1 p1) && (hasEdge g v0 p2 || hasEdge g v1 p2)
          let m2 := hasEdge g q1 q2 && (hasEdge g v0 q1 || hasEdge g v1 q1) && (hasEdge g v0 q2 || hasEdge g v1 q2)
          let r1 := hasEdge r p1 p2
          let r2 := hasEdge r q1 q2
          (if m1 && m2 then acc2.1 + 4 else acc2.1,
           if m1 && r2 then acc2.2.1 + 4 else acc2.2.1,
           if r1 && r2 then acc2.2.2 + 4 else acc2.2.2)) init else init) hxs
      dsimp only at h1 h2 ⊢
      rw [h2.1, h2.2.1, h2.2.2, h1.1, h1.2.1, h1.2.2]
      refine ⟨by omega, by omega, by omega⟩
  have hall : ∀ x ∈ pairs6, x.1 < 8 ∧ x.2.1 < 8 ∧ ∀ q ∈ x.2.2, q.1 < 8 ∧ q.2.1 < 8 ∧ q.2.2.1 < 8 ∧ q.2.2.2 < 8 := by
    intro x hx
    have h := List.all_eq_true.mp pairs6_lt x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  simpa [fastMoments6, expandPairs6] using hgen pairs6 (0, 0, 0) hall

/-! ### Part 2B: Vertex Deletion (`delVert`) and Red-Edge Deletion (`delTwo`) -/

/-- Insert vertex index `x`: maps `i < n` to its original vertex in `0..n` skipping `x`. -/
@[inline] def insVert (x i : ℕ) : ℕ := if i < x then i else i + 1

/-- Single-bit step for `delVert`. -/
@[inline] def delBitStep (g x a b bitIdx acc : ℕ) : ℕ :=
  if hasEdge g (insVert x a) (insVert x b) then acc ||| (1 <<< bitIdx) else acc

/-- Delete vertex `x < n1` from an `n1`-vertex bitmask `g` (`3 ≤ n1 ≤ 6`), producing an
`(n1 - 1)`-vertex bitmask. Linear AST of depth ≤ 10! -/
def delVert (n1 x g : ℕ) : ℕ :=
  let s0 := delBitStep g x 0 1 0 0
  if n1 ≤ 3 then s0
  else
    let s2 := delBitStep g x 1 2 2 (delBitStep g x 0 2 1 s0)
    if n1 ≤ 4 then s2
    else
      let s5 := delBitStep g x 2 3 5 (delBitStep g x 1 3 4 (delBitStep g x 0 3 3 s2))
      if n1 ≤ 5 then s5
      else
        delBitStep g x 3 4 9 (delBitStep g x 2 4 8 (delBitStep g x 1 4 7 (delBitStep g x 0 4 6 s5)))

lemma delVert_testBit {n1 x g k : ℕ} (hn3 : 3 ≤ n1) (hn6 : n1 ≤ 6) :
    (delVert n1 x g).testBit k = true ↔
      k < sizeAt (n1 - 1) ∧ hasEdge g (insVert x (pairEnd k).1) (insVert x (pairEnd k).2) = true := by
  have hstep : ∀ a b idx acc,
      (delBitStep g x a b idx acc).testBit k = true ↔
        acc.testBit k = true ∨ (idx = k ∧ hasEdge g (insVert x a) (insVert x b) = true) := by
    intro a b idx acc
    unfold delBitStep
    split_ifs with he
    · rw [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft_eq]
      simp only [he, and_true]
    · simp [he]
  have hpe_check : ∀ a b, a < b → b < 5 → pairEnd (pairIdx a b) = (a, b) := by
    intro a b hab hb
    have h := pairEnd_pairIdx (by omega : a < 6) (by omega : b < 6) (by omega)
    simpa [hab] using h
  interval_cases n1
  · unfold delVert
    simp only [le_refl, ↓reduceIte, hstep, Nat.zero_testBit, Bool.false_eq_true, false_or, sizeAt]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨by decide, h⟩
    · rintro ⟨hk, h⟩; interval_cases k; exact ⟨rfl, h⟩
  · unfold delVert
    simp only [show ¬ (4 ≤ 3) by omega, le_refl, ↓reduceIte, hstep, Nat.zero_testBit,
      Bool.false_eq_true, false_or, sizeAt]
    constructor
    · rintro ((⟨rfl, h⟩ | ⟨rfl, h⟩) | ⟨rfl, h⟩) <;> exact ⟨by decide, h⟩
    · rintro ⟨hk, h⟩; interval_cases k <;> simp_all [pairEnd]
  · unfold delVert
    simp only [show ¬ (5 ≤ 3) by omega, show ¬ (5 ≤ 4) by omega, le_refl, ↓reduceIte, hstep,
      Nat.zero_testBit, Bool.false_eq_true, false_or, sizeAt]
    constructor
    · rintro (((((⟨rfl, h⟩ | ⟨rfl, h⟩) | ⟨rfl, h⟩) | ⟨rfl, h⟩) | ⟨rfl, h⟩) | ⟨rfl, h⟩) <;> exact ⟨by decide, h⟩
    · rintro ⟨hk, h⟩; interval_cases k <;> simp_all [pairEnd]
  · unfold delVert
    simp only [show ¬ (6 ≤ 3) by omega, show ¬ (6 ≤ 4) by omega, show ¬ (6 ≤ 5) by omega,
      ↓reduceIte, hstep, Nat.zero_testBit, Bool.false_eq_true, false_or, sizeAt]
    constructor
    · rintro (((((((((⟨rfl, h⟩ | ⟨rfl, h⟩) | ⟨rfl, h⟩) | ⟨rfl, h⟩) | ⟨rfl, h⟩) | ⟨rfl, h⟩) | ⟨rfl, h⟩) | ⟨rfl, h⟩) | ⟨rfl, h⟩) | ⟨rfl, h⟩) <;> exact ⟨by decide, h⟩
    · rintro ⟨hk, h⟩
      interval_cases k
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨rfl, h⟩))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl, h⟩))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl, h⟩)))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl, h⟩))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl, h⟩)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl, h⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl, h⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨rfl, h⟩))
      · exact Or.inl (Or.inr ⟨rfl, h⟩)
      · exact Or.inr ⟨rfl, h⟩

lemma delVert_lt {n1 x g : ℕ} (hn3 : 3 ≤ n1) (hn6 : n1 ≤ 6) :
    delVert n1 x g < 1 <<< sizeAt (n1 - 1) := by
  rw [Nat.shiftLeft_eq, one_mul]
  apply Nat.lt_pow_two_of_testBit
  intro k hk
  by_contra h; simp only [Bool.not_eq_false] at h
  have := (delVert_testBit hn3 hn6).mp h
  omega

lemma hasEdge_delVert {n1 x g a b : ℕ} (hn3 : 3 ≤ n1) (hn6 : n1 ≤ 6)
    (ha : a < n1 - 1) (hb : b < n1 - 1) :
    hasEdge (delVert n1 x g) a b = hasEdge g (insVert x a) (insVert x b) := by
  apply Bool.eq_iff_iff.mpr
  by_cases hab : a = b
  · subst hab; simp [hasEdge_irrefl]
  · have hins_ne : insVert x a ≠ insVert x b := by unfold insVert; split_ifs <;> omega
    rw [hasEdge_iff_testBit, delVert_testBit hn3 hn6]
    have hlt : pairIdx a b < sizeAt (n1 - 1) := pairIdx_lt_sizeAt ha hb hab
    have hpe := pairEnd_pairIdx (by omega : a < 6) (by omega : b < 6) hab
    simp only [hab, ne_eq, not_false_eq_true, true_and, hlt]
    by_cases hltab : a < b
    · simp only [hltab, ↓reduceIte] at hpe; rw [hpe]
    · simp only [hltab, ↓reduceIte] at hpe; rw [hpe, hasEdge_symm]

/-- Delete two vertices `x < y < n2` from an `n2`-vertex bitmask `g` (`4 ≤ n2 ≤ 6`). -/
@[inline] def delTwo (n2 x y g : ℕ) : ℕ :=
  delVert (n2 - 1) x (delVert n2 y g)

@[inline] def insTwo (x y i : ℕ) : ℕ :=
  insVert y (insVert x i)

lemma delTwo_lt {n2 x y g : ℕ} (hn4 : 4 ≤ n2) (hn6 : n2 ≤ 6) :
    delTwo n2 x y g < 1 <<< sizeAt (n2 - 2) := by
  unfold delTwo
  have h := delVert_lt (n1 := n2 - 1) (x := x) (g := delVert n2 y g) (by omega) (by omega)
  simpa [show n2 - 1 - 1 = n2 - 2 by omega] using h

lemma hasEdge_delTwo {n2 x y g a b : ℕ} (hn4 : 4 ≤ n2) (hn6 : n2 ≤ 6)
    (ha : a < n2 - 2) (hb : b < n2 - 2) :
    hasEdge (delTwo n2 x y g) a b = hasEdge g (insTwo x y a) (insTwo x y b) := by
  unfold delTwo insTwo
  rw [hasEdge_delVert (by omega) (by omega) (by omega) (by omega)]
  have hia : insVert x a < n2 - 1 := by unfold insVert; split_ifs <;> omega
  have hib : insVert x b < n2 - 1 := by unfold insVert; split_ifs <;> omega
  exact hasEdge_delVert (by omega) (by omega) hia hib

/-! ### Part 2C: `D`-Deletion Kernel Verifier & Soundness (`sound_D_child`) -/

/-- Check one `D`-deletion witness `w` for vertex `x < n + 1` of child `(g_c, r_c)`. -/
def checkDDelEntry (n : ℕ) (keyPackTree : Tree16 ℕ) (g_c r_c x w : ℕ) : Bool :=
  let gd := delVert (n + 1) x g_c
  let rd := delVert (n + 1) x r_c
  if w == 0 then
    !(validColored n gd rd)
  else
    let packed := w - 1
    let kp := packed >>> 18
    let perm := packed &&& 262143
    let kpInfo := keyPackTree.get4 0 kp
    let kpn := kpInfo &&& 7
    let kpg := (kpInfo >>> 3) &&& 32767
    let kpr := (kpInfo >>> 18) &&& 32767
    decide (kp < 729) && (kpn == n) && isValidPerm n perm &&
    (relabelBothFast n perm gd rd == (kpg, kpr))

/-- Check all `n + 1` deletion witnesses for a child key `(n + 1, g_c, r_c)` (pure `List.rec`). -/
def checkDDelList (n : ℕ) (keyPackTree : Tree16 ℕ) (g_c r_c : ℕ) : ℕ → List ℕ → Bool
  | x, [] => x == n + 1
  | x, w :: ws => checkDDelEntry n keyPackTree g_c r_c x w && checkDDelList n keyPackTree g_c r_c (x + 1) ws

/-- Evaluate the `D`-child sum over `wDSym : Tree16 ℤ` (indexed at `kp * 5 + v`) from verified
deletion witnesses `wits` of child `(n + 1, g_c, r_c)` (pure `Nat.rec` / `List.rec`). -/
def sumNeighborsD (wDSym : Tree16 ℤ) (g_c x kp perm : ℕ) : ℕ → ℤ
  | 0 => 0
  | i + 1 =>
    let cur := if hasEdge g_c (insVert x i) x then wDSym.get3 0 (kp * 5 + pAt perm i) else 0
    cur + sumNeighborsD wDSym g_c x kp perm i

def evalDChildList (n : ℕ) (wDSym : Tree16 ℤ) (g_c : ℕ) : ℕ → List ℕ → ℤ
  | _, [] => 0
  | x, w :: ws =>
    let cur : ℤ :=
      if w == 0 then 0
      else
        let packed := w - 1
        sumNeighborsD wDSym g_c x (packed >>> 18) (packed &&& 262143) n
    cur + evalDChildList n wDSym g_c (x + 1) ws

lemma insVert_lt {n : ℕ} (x : Fin (n + 1)) (i : Fin n) : insVert x.1 i.1 < n + 1 := by
  unfold insVert; split_ifs <;> omega

/-- Permutation insertion equivalence: `Equiv.Perm (Fin (n + 1)) ≃ Fin (n + 1) × Equiv.Perm (Fin n)`
splitting `σ` into `x = σ⁻¹ n` and the restricted permutation `τ` on `Fin n` via `insVert x`. -/
def permSplitLast (n : ℕ) : Equiv.Perm (Fin (n + 1)) ≃ Fin (n + 1) × Equiv.Perm (Fin n) :=
  let insFin (x : Fin (n + 1)) : Fin n → Fin (n + 1) :=
    fun i => ⟨insVert x.1 i.1, insVert_lt x i⟩
  let delFin (x : Fin (n + 1)) (y : Fin (n + 1)) (h : y ≠ x) : Fin n :=
    ⟨if y.1 < x.1 then y.1 else y.1 - 1, by
      have hne : y.1 ≠ x.1 := fun heq => h (Fin.ext heq)
      split_ifs <;> omega⟩
  have hins_ne : ∀ (x : Fin (n + 1)) (i : Fin n), insFin x i ≠ x := fun x i h => by
    have := congrArg Fin.val h; dsimp only [insFin, insVert] at this; split_ifs at this <;> omega
  have hdel_ins : ∀ (x : Fin (n + 1)) (i : Fin n), delFin x (insFin x i) (hins_ne x i) = i := fun x i => by
    apply Fin.ext; dsimp only [delFin, insFin, insVert]; split_ifs <;> omega
  have hins_del : ∀ (x y : Fin (n + 1)) (h : y ≠ x), insFin x (delFin x y h) = y := fun x y h => by
    have hne : y.1 ≠ x.1 := fun heq => h (Fin.ext heq)
    apply Fin.ext; dsimp only [delFin, insFin, insVert]; split_ifs <;> omega
  { toFun := fun σ =>
      let x := σ.symm ⟨n, by omega⟩
      let τ : Equiv.Perm (Fin n) :=
        { toFun := fun i => ⟨(σ (insFin x i)).1, by
            have hne : σ (insFin x i) ≠ ⟨n, by omega⟩ := fun heq =>
              hins_ne x i (by simpa [x] using congrArg σ.symm heq)
            have : (σ (insFin x i)).1 ≠ n := fun h => hne (Fin.ext h)
            omega⟩
          invFun := fun j => delFin x (σ.symm ⟨j.1, by omega⟩) (fun heq => by
            have := congrArg Fin.val (σ.symm.injective heq); dsimp only at this; omega)
          left_inv := fun i => by
            apply Fin.ext
            have h := congrArg Fin.val (hdel_ins x i)
            dsimp only [delFin] at h ⊢
            simpa using h
          right_inv := fun j => by
            apply Fin.ext
            have h := hins_del x (σ.symm ⟨j.1, by omega⟩) (fun heq => by
              have := congrArg Fin.val (σ.symm.injective heq); dsimp only at this; omega)
            have h2 := congrArg (fun z => (σ z).1) h
            simpa using h2 }
      (x, τ)
    invFun := fun ⟨x, τ⟩ =>
      { toFun := fun y =>
          if h : y = x then ⟨n, by omega⟩
          else ⟨(τ (delFin x y h)).1, by omega⟩
        invFun := fun z =>
          if h : z.1 < n then insFin x (τ.symm ⟨z.1, h⟩) else x
        left_inv := fun y => by
          by_cases h : y = x
          · subst h; simp
          · simp only [h, ↓reduceDIte, (τ (delFin x y h)).2, Fin.eta, Equiv.symm_apply_apply, hins_del x y h]
        right_inv := fun z => by
          by_cases h : z.1 < n
          · simp only [h, ↓reduceDIte, hins_ne, hdel_ins, Equiv.apply_symm_apply]
          · have hzn : z = ⟨n, by omega⟩ := Fin.ext (by dsimp only; omega)
            simp [hzn] }
    left_inv := fun σ => by
      ext y; dsimp only [Equiv.coe_fn_mk]
      split_ifs with h
      · subst h; simp
      · have h1 : insFin (σ.symm ⟨n, by omega⟩) (delFin (σ.symm ⟨n, by omega⟩) y h) = y := hins_del _ y h
        exact congrArg (fun z => (σ z).1) h1
    right_inv := fun ⟨x, τ⟩ => by
      apply Prod.ext
      · simp
      · ext i; simp [hins_ne, hdel_ins] }

/-- Restriction of a `(n + 1)`-vertex bitmask to its first `n` vertices (`&&& ((1 <<< sizeAt n) - 1)`). -/
@[inline] def restrictMask (n g : ℕ) : ℕ := g &&& ((1 <<< sizeAt n) - 1)

lemma restrictMask_actMask_splitLast {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5)
    (g : ℕ) (x : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    let σ := (permSplitLast n).symm (x, τ)
    restrictMask n (actMask (by omega : n + 1 ≤ 6) σ g) =
      actMask (by omega : n ≤ 6) τ (delVert (n + 1) x.1 g) := by
  intro σ
  have hσ_ins : ∀ i : Fin n, σ ⟨insVert x.1 i.1, insVert_lt x i⟩ = ⟨(τ i).1, by omega⟩ := by
    intro i
    dsimp only [σ, permSplitLast, Equiv.coe_fn_symm_mk]
    have hne : (⟨insVert x.1 i.1, insVert_lt x i⟩ : Fin (n + 1)) ≠ x := by
      intro h; have := congrArg Fin.val h; dsimp only [insVert] at this; split_ifs at this <;> omega
    change (if h : (⟨insVert x.1 i.1, insVert_lt x i⟩ : Fin (n + 1)) = x then _ else _) = _
    rw [dite_eq_right_of_eq_false (eq_false hne)]
    apply Fin.ext; dsimp only
    exact congrArg (fun z => (τ z).1) (Fin.ext (by dsimp only [insVert]; split_ifs <;> omega))
  apply Nat.eq_of_testBit_eq; intro k
  unfold restrictMask
  rw [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  by_cases hk : k < sizeAt n
  · simp only [hk, decide_true, Bool.and_true]
    rcases pairEnd_lt_of_lt_sizeAt (by omega : n ≤ 6) hk with ⟨h1, h2, hidx⟩
    let a : Fin n := ⟨(pairEnd k).1, by omega⟩
    let b : Fin n := ⟨(pairEnd k).2, h2⟩
    have ha' : (τ.symm a).1 < n := (τ.symm a).2
    have hb' : (τ.symm b).1 < n := (τ.symm b).2
    have hL : hasEdge (actMask (by omega : n + 1 ≤ 6) σ g) a.1 b.1 =
        hasEdge g (insVert x.1 (τ.symm a).1) (insVert x.1 (τ.symm b).1) := by
      have h := actMask_hasEdge (by omega : n + 1 ≤ 6) σ g
        ⟨insVert x.1 (τ.symm a).1, insVert_lt x (τ.symm a)⟩
        ⟨insVert x.1 (τ.symm b).1, insVert_lt x (τ.symm b)⟩
      rw [hσ_ins (τ.symm a), hσ_ins (τ.symm b)] at h
      have hta : (τ (τ.symm a)).1 = a.1 := congrArg Fin.val (Equiv.apply_symm_apply τ a)
      have htb : (τ (τ.symm b)).1 = b.1 := congrArg Fin.val (Equiv.apply_symm_apply τ b)
      dsimp only at h
      rw [hta, htb] at h
      exact h
    have hR : hasEdge (actMask (by omega : n ≤ 6) τ (delVert (n + 1) x.1 g)) a.1 b.1 =
        hasEdge g (insVert x.1 (τ.symm a).1) (insVert x.1 (τ.symm b).1) := by
      have h := actMask_hasEdge (by omega : n ≤ 6) τ (delVert (n + 1) x.1 g) (τ.symm a) (τ.symm b)
      simp only [Equiv.apply_symm_apply] at h
      rw [h, hasEdge_delVert (by omega) (by omega) ha' hb']
    have heq := hL.trans hR.symm
    have hne_ab : a.1 ≠ b.1 := by dsimp [a, b]; omega
    apply Bool.eq_iff_iff.mpr
    have h1' := hasEdge_iff_testBit (actMask (by omega : n + 1 ≤ 6) σ g) a.1 b.1
    have h2' := hasEdge_iff_testBit (actMask (by omega : n ≤ 6) τ (delVert (n + 1) x.1 g)) a.1 b.1
    dsimp only [a, b] at h1' h2' heq hne_ab
    simp only [hne_ab, ne_eq, not_false_eq_true, true_and, hidx] at h1' h2'
    rw [← h1', ← h2', heq]
  · simp only [hk, decide_false, Bool.and_false]
    symm
    apply testBit_false_of_lt_pow
    have hlt := actMask_lt (by omega : n ≤ 6) τ (delVert (n + 1) x.1 g)
    rw [Nat.shiftLeft_eq, one_mul] at hlt
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))

lemma hasEdge_last_actMask_splitLast {n : ℕ} (hn5 : n ≤ 5) (g : ℕ)
    (x : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) (v : Fin n) :
    let σ := (permSplitLast n).symm (x, τ)
    hasEdge (actMask (by omega : n + 1 ≤ 6) σ g) v.1 n =
      hasEdge g (insVert x.1 (τ.symm v).1) x.1 := by
  intro σ
  have hσ_ins : σ ⟨insVert x.1 (τ.symm v).1, insVert_lt x (τ.symm v)⟩ = ⟨v.1, by omega⟩ := by
    dsimp only [σ, permSplitLast, Equiv.coe_fn_symm_mk]
    have hne : (⟨insVert x.1 (τ.symm v).1, insVert_lt x (τ.symm v)⟩ : Fin (n + 1)) ≠ x := by
      intro h; have := congrArg Fin.val h; dsimp only [insVert] at this; split_ifs at this <;> omega
    change (if h : (⟨insVert x.1 (τ.symm v).1, insVert_lt x (τ.symm v)⟩ : Fin (n + 1)) = x then _ else _) = _
    rw [dite_eq_right_of_eq_false (eq_false hne)]
    apply Fin.ext; dsimp only
    have hdel : (⟨if insVert x.1 (τ.symm v).1 < x.1 then insVert x.1 (τ.symm v).1 else insVert x.1 (τ.symm v).1 - 1,
        by unfold insVert; split_ifs <;> omega⟩ : Fin n) = τ.symm v := by
      apply Fin.ext; dsimp only [insVert]; split_ifs <;> omega
    rw [hdel, Equiv.apply_symm_apply]
  have hσ_x : σ x = ⟨n, by omega⟩ := by
    dsimp only [σ, permSplitLast, Equiv.coe_fn_symm_mk]; simp
  have h := actMask_hasEdge (by omega : n + 1 ≤ 6) σ g
    ⟨insVert x.1 (τ.symm v).1, insVert_lt x (τ.symm v)⟩ x
  rw [hσ_ins, hσ_x] at h
  exact h

/-- **Soundness of Backward `D`-Deletion (`sound_D_child`)**:
For any canonical child key `(n + 1, g_c, r_c)` whose witness list `wits` passes `checkDDelList`,
the exact `S_{n+1}`-sum of all `D`-rule weights over all parent keys `kp ∈ [lo_n, lo_n + parentKeys.length)`
equals `evalDChildList n wDSym g_c 0 wits`! -/
theorem sound_D_child {n lo_n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5)
    (parentKeys : List (ℕ × ℕ))
    (hvalid : ∀ k ∈ parentKeys, validColored n k.1 k.2 = true)
    (hdisj : ∀ k1 ∈ parentKeys, ∀ k2 ∈ parentKeys,
      (∃ τ : Equiv.Perm (Fin n), actMask (by omega : n ≤ 6) τ k1.1 = k2.1 ∧ actMask (by omega : n ≤ 6) τ k1.2 = k2.2) →
      k1 = k2)
    (hnd : parentKeys.Nodup)
    (keyPackTree : Tree16 ℕ)
    (hpack : ∀ (idx : Fin parentKeys.length),
      let info := keyPackTree.get4 0 (lo_n + idx.1)
      (info &&& 7) = n ∧ ((info >>> 3) &&& 32767) = (parentKeys.get idx).1 ∧
      ((info >>> 18) &&& 32767) = (parentKeys.get idx).2)
    (hpack_n : ∀ kp < 729, ((keyPackTree.get4 0 kp) &&& 7) = n → lo_n ≤ kp ∧ kp < lo_n + parentKeys.length)
    (wD : ℕ → ℕ → ℤ)
    (wDSym : Tree16 ℤ)
    (hwDSym : ∀ (idx : Fin parentKeys.length) (v : Fin n),
      wDSym.get3 0 ((lo_n + idx.1) * 5 + v.1) =
        ∑ α ∈ Finset.univ.filter (fun α : Equiv.Perm (Fin n) =>
          actMask (by omega : n ≤ 6) α (parentKeys.get idx).1 = (parentKeys.get idx).1 ∧
          actMask (by omega : n ≤ 6) α (parentKeys.get idx).2 = (parentKeys.get idx).2),
          wD (lo_n + idx.1) (α v).1)
    {g_c r_c : ℕ} (hrg_c : isSubmask r_c g_c = true)
    (wits : List ℕ) (hwits : checkDDelList n keyPackTree g_c r_c 0 wits = true) :
    (∑ σ : Equiv.Perm (Fin (n + 1)),
      ∑ idx : Fin parentKeys.length,
        if restrictMask n (actMask (by omega : n + 1 ≤ 6) σ g_c) = (parentKeys.get idx).1 ∧
           restrictMask n (actMask (by omega : n + 1 ≤ 6) σ r_c) = (parentKeys.get idx).2 then
          ∑ v : Fin n, if hasEdge (actMask (by omega : n + 1 ≤ 6) σ g_c) v.1 n then (wD (lo_n + idx.1) v.1 : ℝ) else 0
        else 0) =
    (evalDChildList n wDSym g_c 0 wits : ℝ) := by
  -- Extract length & per-entry properties of `wits`
  have hw_props : ∀ (start : ℕ) (L : List ℕ),
      checkDDelList n keyPackTree g_c r_c start L = true →
      start + L.length = n + 1 ∧
      ∀ (i : ℕ) (hi : i < L.length),
        checkDDelEntry n keyPackTree g_c r_c (start + i) (L.get ⟨i, hi⟩) = true := by
    intro start L
    induction L generalizing start with
    | nil =>
      intro h; unfold checkDDelList at h; rw [beq_iff_eq] at h
      exact ⟨by omega, fun i hi => by simp at hi⟩
    | cons w ws ih =>
      intro h; unfold checkDDelList at h; simp only [Bool.and_eq_true] at h
      rcases ih (start + 1) h.2 with ⟨hlen, hrec⟩
      refine ⟨by simp; omega, fun i hi => ?_⟩
      cases i with
      | zero => simpa using h.1
      | succ i' => simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec i' (by simpa using hi)
  have hlen : wits.length = n + 1 := by simpa using (hw_props 0 wits hwits).1
  have hentry : ∀ x : Fin (n + 1),
      checkDDelEntry n keyPackTree g_c r_c x.1 (wits.get ⟨x.1, by omega⟩) = true := fun x => by
    simpa using (hw_props 0 wits hwits).2 x.1 (by omega)
  -- Express `evalDChildList` as a sum over `x : Fin (n + 1)`
  have heval_sum : ∀ (start : ℕ) (L : List ℕ),
      evalDChildList n wDSym g_c start L =
        ∑ i : Fin L.length,
          let w := L.get i
          if w == 0 then (0 : ℤ)
          else sumNeighborsD wDSym g_c (start + i.1) ((w - 1) >>> 18) ((w - 1) &&& 262143) n := by
    intro start L
    induction L generalizing start with
    | nil => simp [evalDChildList]
    | cons w ws ih =>
      simp only [evalDChildList, ih (start + 1), List.length_cons]
      rw [Fin.sum_univ_succ]
      simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ,
        Fin.val_zero, Fin.val_succ, Nat.add_zero]
      congr 1
      apply Finset.sum_congr rfl; intro i _
      rw [show start + 1 + i.1 = start + (i.1 + 1) by omega]
  have hsumNbr : ∀ (x kp perm : ℕ) (m : ℕ),
      sumNeighborsD wDSym g_c x kp perm m =
        ∑ i : Fin m, if hasEdge g_c (insVert x i.1) x then wDSym.get3 0 (kp * 5 + pAt perm i.1) else 0 := by
    intro x kp perm m
    induction m with
    | zero => simp [sumNeighborsD]
    | succ m' ih =>
      simp only [sumNeighborsD, ih, Fin.sum_univ_castSucc, add_comm]; rfl
  -- Split LHS sum over `Equiv.Perm (Fin (n+1))` using `permSplitLast`
  rw [← (permSplitLast n).symm.sum_comp, Fintype.sum_prod_type]
  rw [heval_sum 0 wits, Int.cast_sum]
  -- Reindex Fin wits.length to Fin (n + 1)
  have hfin_eq : (∑ i : Fin wits.length,
      Int.cast (R := ℝ) (if (wits.get i == 0) = true then (0 : ℤ)
        else sumNeighborsD wDSym g_c (0 + i.1) ((wits.get i - 1) >>> 18) ((wits.get i - 1) &&& 262143) n)) =
      ∑ x : Fin (n + 1),
      Int.cast (R := ℝ) (if (wits.get ⟨x.1, by omega⟩ == 0) = true then (0 : ℤ)
        else sumNeighborsD wDSym g_c x.1 ((wits.get ⟨x.1, by omega⟩ - 1) >>> 18) ((wits.get ⟨x.1, by omega⟩ - 1) &&& 262143) n) := by
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun i => by simp
  dsimp only at hfin_eq ⊢
  rw [hfin_eq]
  apply Finset.sum_congr rfl
  intro x _
  let w := wits.get ⟨x.1, by omega⟩
  have he : checkDDelEntry n keyPackTree g_c r_c x.1 w = true := hentry x
  dsimp only [checkDDelEntry] at he
  let gd := delVert (n + 1) x.1 g_c
  let rd := delVert (n + 1) x.1 r_c
  have hsub_d : isSubmask rd gd = true := by
    rw [isSubmask_iff_testBit]; intro k hk
    have h1 := (delVert_testBit (by omega : 3 ≤ n + 1) (by omega : n + 1 ≤ 6)).mp hk
    rw [delVert_testBit (by omega : 3 ≤ n + 1) (by omega : n + 1 ≤ 6)]
    refine ⟨h1.1, ?_⟩
    rw [hasEdge_iff_testBit] at h1 ⊢
    exact ⟨h1.2.1, (isSubmask_iff_testBit r_c g_c).mp hrg_c _ h1.2.2⟩
  have hgd_lt : gd < 1 <<< sizeAt n := delVert_lt (by omega : 3 ≤ n + 1) (by omega : n + 1 ≤ 6)
  have hrd_lt : rd < 1 <<< sizeAt n := delVert_lt (by omega : 3 ≤ n + 1) (by omega : n + 1 ≤ 6)
  -- Rewrite inner terms via `restrictMask_actMask_splitLast` and `hasEdge_last_actMask_splitLast`
  have hrew : (∑ τ : Equiv.Perm (Fin n),
      ∑ idx : Fin parentKeys.length,
        if restrictMask n (actMask (by omega : n + 1 ≤ 6) ((permSplitLast n).symm (x, τ)) g_c) = (parentKeys.get idx).1 ∧
           restrictMask n (actMask (by omega : n + 1 ≤ 6) ((permSplitLast n).symm (x, τ)) r_c) = (parentKeys.get idx).2 then
          ∑ v : Fin n, if hasEdge (actMask (by omega : n + 1 ≤ 6) ((permSplitLast n).symm (x, τ)) g_c) v.1 n
            then (wD (lo_n + idx.1) v.1 : ℝ) else 0
        else 0) =
      ∑ τ : Equiv.Perm (Fin n),
      ∑ idx : Fin parentKeys.length,
        if actMask (by omega : n ≤ 6) τ gd = (parentKeys.get idx).1 ∧
           actMask (by omega : n ≤ 6) τ rd = (parentKeys.get idx).2 then
          ∑ v : Fin n, if hasEdge g_c (insVert x.1 (τ.symm v).1) x.1 then (wD (lo_n + idx.1) v.1 : ℝ) else 0
        else 0 := by
    apply Finset.sum_congr rfl; intro τ _
    apply Finset.sum_congr rfl; intro idx _
    rw [restrictMask_actMask_splitLast hn2 hn5 g_c x τ,
        restrictMask_actMask_splitLast hn2 hn5 r_c x τ]
    congr 1; apply Finset.sum_congr rfl; intro v _
    rw [hasEdge_last_actMask_splitLast hn5 g_c x τ v]
  rw [hrew]
  change _ = Int.cast (R := ℝ) (if (w == 0) = true then (0 : ℤ)
    else sumNeighborsD wDSym g_c x.1 ((w - 1) >>> 18) ((w - 1) &&& 262143) n)
  by_cases hw0 : (w == 0) = true
  · simp only [hw0, ↓reduceIte] at he ⊢
    have hinv_vc : validColored n gd rd = false := by simpa using he
    simp only [Int.cast_zero]
    apply Finset.sum_eq_zero; intro τ _
    apply Finset.sum_eq_zero; intro idx _
    rw [ite_eq_right_iff]; rintro ⟨hgτ, hrτ⟩
    exfalso
    have hvk := hvalid (parentKeys.get idx) (List.get_mem _ _)
    unfold validColored at hvk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hvk
    rcases hvk with ⟨⟨⟨⟨⟨⟨_, _⟩, hkg⟩, hkr0⟩, hkrg⟩, hkconn⟩, hklink⟩
    have hgd_eq : gd = actMask (by omega : n ≤ 6) τ⁻¹ (parentKeys.get idx).1 := by
      rw [← hgτ, ← actMask_mul, inv_mul_cancel, actMask_one (by omega) hgd_lt]
    have hrd_eq : rd = actMask (by omega : n ≤ 6) τ⁻¹ (parentKeys.get idx).2 := by
      rw [← hrτ, ← actMask_mul, inv_mul_cancel, actMask_one (by omega) hrd_lt]
    have hvc_true : validColored n gd rd = true := by
      unfold validColored
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [hgd_eq, hrd_eq]
      exact ⟨⟨⟨⟨⟨⟨hn2, by omega⟩, actMask_lt _ _ _⟩,
        actMask_preserves_pos _ _ (isSubmask_lt hkrg hkg) hkr0⟩,
        actMask_preserves_submask _ _ hkrg⟩,
        actMask_preserves_connected (by omega) _ _ hkconn⟩,
        actMask_preserves_linked _ _ hkrg hkg hklink⟩
    rw [hvc_true] at hinv_vc; exact absurd hinv_vc (by decide)
  · simp only [hw0, Bool.false_eq_true, ↓reduceIte] at he ⊢
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
    have hkplt : ((w - 1) >>> 18) < 729 := he.1.1.1
    have hkpn : ((keyPackTree.get4 0 ((w - 1) >>> 18)) &&& 7) = n := he.1.1.2
    have hperm_v : isValidPerm n ((w - 1) &&& 262143) = true := he.1.2
    have hrel_g : (relabelBothFast n ((w - 1) &&& 262143) gd rd).1 =
        (((keyPackTree.get4 0 ((w - 1) >>> 18)) >>> 3) &&& 32767) := congrArg Prod.fst he.2
    have hrel_r : (relabelBothFast n ((w - 1) &&& 262143) gd rd).2 =
        (((keyPackTree.get4 0 ((w - 1) >>> 18)) >>> 18) &&& 32767) := congrArg Prod.snd he.2
    let kp := (w - 1) >>> 18
    let perm := (w - 1) &&& 262143
    have hkp_rng := hpack_n kp hkplt hkpn
    let idx₀ : Fin parentKeys.length := ⟨kp - lo_n, by omega⟩
    have hkp_eq : lo_n + idx₀.1 = kp := by dsimp [idx₀]; omega
    have hpk := hpack idx₀
    rw [hkp_eq] at hpk
    have hrel_both := relabelBothFast_eq hn2 (by omega) hperm_v hsub_d
    rw [relabelMask_eq_actMask (by omega) hperm_v, relabelMask_eq_actMask (by omega) hperm_v] at hrel_both
    let π : Equiv.Perm (Fin n) := permEquiv n perm hperm_v
    have hπg : actMask (by omega : n ≤ 6) π gd = (parentKeys.get idx₀).1 := by
      have := congrArg Prod.fst hrel_both; dsimp only at this; rw [← this, hrel_g, hpk.2.1]
    have hπr : actMask (by omega : n ≤ 6) π rd = (parentKeys.get idx₀).2 := by
      have := congrArg Prod.snd hrel_both; dsimp only at this; rw [← this, hrel_r, hpk.2.2]
    -- Collapse `∑ idx` to `idx₀` by orbit disjointness!
    have honly_idx0 : ∀ (τ : Equiv.Perm (Fin n)) (idx : Fin parentKeys.length),
        actMask (by omega : n ≤ 6) τ gd = (parentKeys.get idx).1 →
        actMask (by omega : n ≤ 6) τ rd = (parentKeys.get idx).2 →
        idx = idx₀ := by
      intro τ idx h1 h2
      have hk_eq : parentKeys.get idx₀ = parentKeys.get idx := by
        apply hdisj _ (List.get_mem _ _) _ (List.get_mem _ _)
        refine ⟨τ * π⁻¹, ?_, ?_⟩
        · rw [← hπg, ← actMask_mul, mul_assoc, inv_mul_cancel, mul_one, h1]
        · rw [← hπr, ← actMask_mul, mul_assoc, inv_mul_cancel, mul_one, h2]
      exact (List.nodup_iff_injective_get.mp hnd hk_eq).symm
    have hcol : ∀ τ : Equiv.Perm (Fin n),
        (∑ idx : Fin parentKeys.length,
          if actMask (by omega : n ≤ 6) τ gd = (parentKeys.get idx).1 ∧
             actMask (by omega : n ≤ 6) τ rd = (parentKeys.get idx).2 then
            ∑ v : Fin n, if hasEdge g_c (insVert x.1 (τ.symm v).1) x.1 then (wD (lo_n + idx.1) v.1 : ℝ) else 0
          else 0) =
        if actMask (by omega : n ≤ 6) τ gd = (parentKeys.get idx₀).1 ∧
           actMask (by omega : n ≤ 6) τ rd = (parentKeys.get idx₀).2 then
          ∑ v : Fin n, if hasEdge g_c (insVert x.1 (τ.symm v).1) x.1 then (wD kp v.1 : ℝ) else 0
        else 0 := by
      intro τ
      rw [Finset.sum_eq_single idx₀]
      · rw [hkp_eq]
      · intro idx _ hne
        rw [ite_eq_right_iff]; rintro ⟨h1, h2⟩; exact absurd (honly_idx0 τ idx h1 h2) hne
      · intro h; exact absurd (Finset.mem_univ idx₀) h
    simp_rw [hcol]
    -- Reindex `τ = α * π`!
    rw [← Equiv.sum_comp (Equiv.mulRight π)]
    change (∑ α : Equiv.Perm (Fin n),
        if actMask (by omega : n ≤ 6) (α * π) gd = (parentKeys.get idx₀).1 ∧
           actMask (by omega : n ≤ 6) (α * π) rd = (parentKeys.get idx₀).2 then
          ∑ v : Fin n, if hasEdge g_c (insVert x.1 ((α * π).symm v).1) x.1 then (wD kp v.1 : ℝ) else 0
        else 0) = Int.cast (R := ℝ) (sumNeighborsD wDSym g_c x.1 kp perm n)
    have hstab_iff : ∀ α : Equiv.Perm (Fin n),
        (actMask (by omega : n ≤ 6) (α * π) gd = (parentKeys.get idx₀).1 ∧
         actMask (by omega : n ≤ 6) (α * π) rd = (parentKeys.get idx₀).2) ↔
        (actMask (by omega : n ≤ 6) α (parentKeys.get idx₀).1 = (parentKeys.get idx₀).1 ∧
         actMask (by omega : n ≤ 6) α (parentKeys.get idx₀).2 = (parentKeys.get idx₀).2) := fun α => by
      simp only [actMask_mul, hπg, hπr]
    simp_rw [hstab_iff]
    rw [← Finset.sum_filter]
    -- Inside the sum over `v : Fin n`, reindex `v = α (π i)`!
    have hinner_v : ∀ α : Equiv.Perm (Fin n),
        (∑ v : Fin n, if hasEdge g_c (insVert x.1 ((α * π).symm v).1) x.1 then (wD kp v.1 : ℝ) else 0) =
        ∑ i : Fin n, if hasEdge g_c (insVert x.1 i.1) x.1 then (wD kp (α (π i)).1 : ℝ) else 0 := by
      intro α
      rw [← Equiv.sum_comp (α * π)]
      apply Finset.sum_congr rfl; intro i _
      simp only [Equiv.symm_apply_apply]; rfl
    simp_rw [hinner_v]
    rw [Finset.sum_comm, hsumNbr, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases he_ix : hasEdge g_c (insVert x.1 i.1) x.1 = true
    · simp only [he_ix, ↓reduceIte]
      have hpi : pAt perm i.1 = (π i).1 := rfl
      rw [hpi, ← hkp_eq, hwDSym idx₀ (π i), Int.cast_sum, hkp_eq]
    · simp [he_ix]

/-! ### Part 2D: `L/U`-Deletion Kernel Verifier & Soundness (`sound_LU_child`) -/

/-- All unordered pairs `(x, y)` with `0 ≤ x < y < n2` (purely structural). -/
def pairsUpTo (n2 : ℕ) : List (ℕ × ℕ) :=
  (List.range n2).flatMap fun x =>
    ((List.range n2).filter (fun y => decide (x < y))).map fun y => (x, y)

private lemma pairsUpTo_nodup {m : ℕ} (hm4 : 4 ≤ m) (hm6 : m ≤ 6) : (pairsUpTo m).Nodup := by
  have hdec : ∀ k ∈ ([4, 5, 6] : List ℕ), (pairsUpTo k).Nodup := by decide
  exact hdec m (by interval_cases m <;> simp)

/-- Check one `L/U`-deletion witness `w` for red edge `x < y` of child `(n + 2, g_c, r_c)`. -/
def checkLUDelEntry (n : ℕ) (keyPackTree : Tree16 ℕ) (g_c r_c x y w : ℕ) : Bool :=
  let gd := delTwo (n + 2) x y g_c
  let rd := delTwo (n + 2) x y r_c
  if w == 0 then
    !(validColored n gd rd)
  else
    let packed := w - 1
    let kp := packed >>> 18
    let perm := packed &&& 262143
    let kpInfo := keyPackTree.get4 0 kp
    let kpn := kpInfo &&& 7
    let kpg := (kpInfo >>> 3) &&& 32767
    let kpr := (kpInfo >>> 18) &&& 32767
    decide (kp < 53) && (kpn == n) && isValidPerm n perm &&
    (relabelBothFast n perm gd rd == (kpg, kpr))

/-- Walk `pairsUpTo (n + 2)` in lockstep with witness list `wits` (consuming one `w` per pair
with `hasEdge r_c x y = true`). Pure `List.rec` on `pairs`! -/
def checkLUDelWalk (n : ℕ) (keyPackTree : Tree16 ℕ) (g_c r_c : ℕ) :
    List (ℕ × ℕ) → List ℕ → Bool
  | [], [] => true
  | [], _ :: _ => false
  | (x, y) :: ps, ws =>
    if hasEdge r_c x y then
      match ws with
      | [] => false
      | w :: ws' => checkLUDelEntry n keyPackTree g_c r_c x y w && checkLUDelWalk n keyPackTree g_c r_c ps ws'
    else
      checkLUDelWalk n keyPackTree g_c r_c ps ws

def checkLUDelKey (n : ℕ) (keyPackTree : Tree16 ℕ) (g_c r_c : ℕ) (wits : List ℕ) : Bool :=
  checkLUDelWalk n keyPackTree g_c r_c (pairsUpTo (n + 2)) wits

/-- Evaluate the `L/U`-child sum over `wLUAttScaled : Tree16 ℤ` (indexed at `kp < 53`) from
verified witness list `wits`. Pure `List.rec`! -/
def evalLUChildList (wLUAttScaled : Tree16 ℤ) : List ℕ → ℤ
  | [] => 0
  | w :: ws =>
    let cur : ℤ := if w == 0 then 0 else wLUAttScaled.get2 0 ((w - 1) >>> 18)
    cur + evalLUChildList wLUAttScaled ws

/-- Split `Equiv.Perm (Fin (n + 2))` into the ordered distinct pair `(a, b) = (σ⁻¹ n, σ⁻¹ (n+1))`
and the remaining permutation `τ : Equiv.Perm (Fin n)` via `insTwo (min a b) (max a b)`. -/
def permSplitLastTwo (n : ℕ) :
    Equiv.Perm (Fin (n + 2)) ≃ {p : Fin (n + 2) × Fin (n + 2) // p.1 ≠ p.2} × Equiv.Perm (Fin n) :=
  -- Compose `permSplitLast (n + 1)` and `permSplitLast n`!
  let e1 := permSplitLast (n + 1)
  let e2 := permSplitLast n
  let pairEquiv : Fin (n + 2) × Fin (n + 1) ≃ {p : Fin (n + 2) × Fin (n + 2) // p.1 ≠ p.2} :=
    { toFun := fun ⟨b, a'⟩ =>
        ⟨(⟨insVert b.1 a'.1, by unfold insVert; split_ifs <;> omega⟩, b), fun h => by
          have := congrArg Fin.val h; dsimp only [insVert] at this; split_ifs at this <;> omega⟩
      invFun := fun ⟨⟨a, b⟩, hab⟩ =>
        (b, ⟨if a.1 < b.1 then a.1 else a.1 - 1, by
          have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h); split_ifs <;> omega⟩)
      left_inv := fun ⟨b, a'⟩ => by
        dsimp only; refine Prod.ext rfl (Fin.ext ?_); dsimp only [insVert]; split_ifs <;> omega
      right_inv := fun ⟨⟨a, b⟩, hab⟩ => by
        have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
        dsimp only; apply Subtype.ext; apply Prod.ext
        · apply Fin.ext; dsimp only [insVert]; split_ifs <;> omega
        · rfl }
  e1.trans ((Equiv.prodCongr (Equiv.refl _) e2).trans
    ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr pairEquiv (Equiv.refl _))))

lemma permSplitLastTwo_spec {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4) (g : ℕ)
    (a b : Fin (n + 2)) (hab : a ≠ b) (τ : Equiv.Perm (Fin n)) :
    let σ := (permSplitLastTwo n).symm (⟨(a, b), hab⟩, τ)
    let x := min a.1 b.1
    let y := max a.1 b.1
    restrictMask n (actMask (by omega : n + 2 ≤ 6) σ g) =
      actMask (by omega : n ≤ 6) τ (delTwo (n + 2) x y g) ∧
    hasEdge (actMask (by omega : n + 2 ≤ 6) σ g) n (n + 1) = hasEdge g a.1 b.1 := by
  intro σ x y
  let a' : Fin (n + 1) := ⟨if a.1 < b.1 then a.1 else a.1 - 1, by
    have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h); split_ifs <;> omega⟩
  have hσ_eq : σ = (permSplitLast (n + 1)).symm (b, (permSplitLast n).symm (a', τ)) := rfl
  have hdel_eq : delVert (n + 1) a'.1 (delVert (n + 2) b.1 g) = delTwo (n + 2) x y g := by
    unfold delTwo
    by_cases hlt : a.1 < b.1
    · have hx : x = a.1 := min_eq_left (by omega)
      have hy : y = b.1 := max_eq_right (by omega)
      have ha' : a'.1 = a.1 := by simp [a', hlt]
      rw [hx, hy, ha', show n + 2 - 1 = n + 1 by omega]
    · have hgt : b.1 < a.1 := by have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h); omega
      have hx : x = b.1 := min_eq_right (by omega)
      have hy : y = a.1 := max_eq_left (by omega)
      have ha' : a'.1 = a.1 - 1 := by simp [a', show ¬ (a.1 < b.1) by omega]
      rw [hx, hy, ha']
      apply Nat.eq_of_testBit_eq; intro k
      apply Bool.eq_iff_iff.mpr
      rw [delVert_testBit (by omega) (by omega), delVert_testBit (by omega) (by omega)]
      by_cases hk : k < sizeAt n
      · simp only [show n + 1 - 1 = n by omega, show n + 2 - 1 - 1 = n by omega, hk, true_and]
        rcases pairEnd_lt_of_lt_sizeAt (by omega : n ≤ 6) hk with ⟨h1, h2, _⟩
        have ha1 : insVert (a.1 - 1) (pairEnd k).1 < n + 1 := by unfold insVert; split_ifs <;> omega
        have hb1 : insVert (a.1 - 1) (pairEnd k).2 < n + 1 := by unfold insVert; split_ifs <;> omega
        have ha2 : insVert b.1 (pairEnd k).1 < n + 1 := by unfold insVert; split_ifs <;> omega
        have hb2 : insVert b.1 (pairEnd k).2 < n + 1 := by unfold insVert; split_ifs <;> omega
        rw [hasEdge_delVert (by omega) (by omega) ha1 hb1, hasEdge_delVert (by omega) (by omega) ha2 hb2]
        have hins_comm : ∀ i, insVert b.1 (insVert (a.1 - 1) i) = insVert a.1 (insVert b.1 i) := fun i => by
          unfold insVert; split_ifs <;> omega
        rw [hins_comm, hins_comm]
      · simp [show n + 1 - 1 = n by omega, hk]
  constructor
  · have hstep1 := restrictMask_actMask_splitLast (by omega : 2 ≤ n + 1) (by omega : n + 1 ≤ 5) g b ((permSplitLast n).symm (a', τ))
    have hstep2 := restrictMask_actMask_splitLast hn2 (by omega : n ≤ 5) (delVert (n + 2) b.1 g) a' τ
    have hrest : restrictMask n (restrictMask (n + 1) (actMask (by omega : n + 2 ≤ 6) σ g)) =
        restrictMask n (actMask (by omega : n + 2 ≤ 6) σ g) := by
      apply Nat.eq_of_testBit_eq; intro k
      unfold restrictMask
      rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and,
          Nat.shiftLeft_eq, one_mul, Nat.shiftLeft_eq, one_mul,
          Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
      have hle : sizeAt n ≤ sizeAt (n + 1) := by
        have hdec : ∀ m ≤ 4, sizeAt m ≤ sizeAt (m + 1) := fun m hm => by interval_cases m <;> decide
        exact hdec n hn4
      by_cases hk : k < sizeAt n
      · simp [hk, show k < sizeAt (n + 1) by omega]
      · simp [hk]
    rw [← hrest, hσ_eq, hstep1, hstep2, hdel_eq]
  · rw [hσ_eq]
    have h := hasEdge_last_actMask_splitLast (by omega : n + 1 ≤ 5) g b ((permSplitLast n).symm (a', τ)) ⟨n, by omega⟩
    dsimp only at h
    rw [h]
    have hsym : (((permSplitLast n).symm (a', τ)).symm ⟨n, by omega⟩) = a' := by
      have h1 : (permSplitLast n).symm (a', τ) a' = ⟨n, by omega⟩ := by
        dsimp only [permSplitLast, Equiv.coe_fn_symm_mk]; simp
      exact ((permSplitLast n).symm (a', τ)).symm_apply_eq.mpr h1.symm
    rw [hsym]
    have hins : insVert b.1 a'.1 = a.1 := by
      have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
      dsimp only [insVert, a']; split_ifs <;> omega
    rw [hins]

/-- **Soundness of Backward `L/U`-Deletion (`sound_LU_child`)**:
For any connected canonical child key `(n + 2, g_c, r_c)` (`n ∈ {2, 3, 4}`) whose witness list
`wits` passes `checkLUDelKey`, the exact `S_{n+2}`-sum of all `L/U`-attachment weights over all
parent keys `kp` of order `n` equals `evalLUChildList wLUAttScaled wits`! -/
theorem sound_LU_child {n lo_n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4)
    (parentKeys : List (ℕ × ℕ))
    (hvalid : ∀ k ∈ parentKeys, validColored n k.1 k.2 = true)
    (hdisj : ∀ k1 ∈ parentKeys, ∀ k2 ∈ parentKeys,
      (∃ τ : Equiv.Perm (Fin n), actMask (by omega : n ≤ 6) τ k1.1 = k2.1 ∧ actMask (by omega : n ≤ 6) τ k1.2 = k2.2) →
      k1 = k2)
    (hnd : parentKeys.Nodup)
    (keyPackTree : Tree16 ℕ)
    (hpack : ∀ (idx : Fin parentKeys.length),
      let info := keyPackTree.get4 0 (lo_n + idx.1)
      (info &&& 7) = n ∧ ((info >>> 3) &&& 32767) = (parentKeys.get idx).1 ∧
      ((info >>> 18) &&& 32767) = (parentKeys.get idx).2)
    (hpack_n : ∀ kp < 53, ((keyPackTree.get4 0 kp) &&& 7) = n → lo_n ≤ kp ∧ kp < lo_n + parentKeys.length)
    (wLU : ℕ → ℤ)
    (wLUAttScaled : Tree16 ℤ)
    (hwLU : ∀ (idx : Fin parentKeys.length),
      wLUAttScaled.get2 0 (lo_n + idx.1) =
        2 * (autCount n (parentKeys.get idx).1 (parentKeys.get idx).2 : ℤ) * wLU (lo_n + idx.1))
    {g_c r_c : ℕ} (hconn_c : isConnected (n + 2) g_c = true) (hrg_c : isSubmask r_c g_c = true)
    (wits : List ℕ) (hwits : checkLUDelKey n keyPackTree g_c r_c wits = true) :
    (∑ σ : Equiv.Perm (Fin (n + 2)),
      ∑ idx : Fin parentKeys.length,
        if restrictMask n (actMask (by omega : n + 2 ≤ 6) σ g_c) = (parentKeys.get idx).1 ∧
           restrictMask n (actMask (by omega : n + 2 ≤ 6) σ r_c) = (parentKeys.get idx).2 ∧
           hasEdge (actMask (by omega : n + 2 ≤ 6) σ r_c) n (n + 1) = true ∧
           (∃ u : Fin n, hasEdge (actMask (by omega : n + 2 ≤ 6) σ g_c) u.1 n = true ∨
                         hasEdge (actMask (by omega : n + 2 ≤ 6) σ g_c) u.1 (n + 1) = true) then
          (wLU (lo_n + idx.1) : ℝ)
        else 0) =
    (evalLUChildList wLUAttScaled wits : ℝ) := by
  -- First note: because `g_c` is connected (`n + 2 ≥ 4`), the cross-edge condition `∃ u < n, ...` is AUTOMATIC!
  have hcross_auto : ∀ σ : Equiv.Perm (Fin (n + 2)),
      ∃ u : Fin n, hasEdge (actMask (by omega : n + 2 ≤ 6) σ g_c) u.1 n = true ∨
                   hasEdge (actMask (by omega : n + 2 ≤ 6) σ g_c) u.1 (n + 1) = true := by
    intro σ
    have hconn' := actMask_preserves_connected (by omega : 1 ≤ n + 2) (by omega : n + 2 ≤ 6) σ hconn_c
    let T : Finset (Fin (n + 2)) := {⟨n, by omega⟩, ⟨n + 1, by omega⟩}
    have hTne : T.Nonempty := ⟨⟨n, by omega⟩, by simp [T]⟩
    have hTprop : T ≠ Finset.univ := by
      intro hTu
      have h0 : (⟨0, by omega⟩ : Fin (n + 2)) ∈ T := hTu ▸ Finset.mem_univ _
      simp [T, Fin.ext_iff] at h0; omega
    obtain ⟨v, hvT, u, huT, hvu⟩ := isConnected_has_cut_edge hconn' T hTne hTprop
    have hu_lt : u.1 < n := by
      simp only [T, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at huT
      omega
    refine ⟨⟨u.1, hu_lt⟩, ?_⟩
    simp only [T, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hvT
    rw [hasEdge_symm] at hvu
    rcases hvT with hv | hv
    · left; simpa [hv] using hvu
    · right; simpa [hv] using hvu
  -- Split sum over `σ` using `permSplitLastTwo n`
  rw [← (permSplitLastTwo n).symm.sum_comp, Fintype.sum_prod_type]
  -- Simplify inner sum using `permSplitLastTwo_spec` and `hcross_auto`
  have hterm : ∀ (p : {p : Fin (n + 2) × Fin (n + 2) // p.1 ≠ p.2}),
      (∑ τ : Equiv.Perm (Fin n),
        ∑ idx : Fin parentKeys.length,
          if restrictMask n (actMask (by omega : n + 2 ≤ 6) ((permSplitLastTwo n).symm (p, τ)) g_c) = (parentKeys.get idx).1 ∧
             restrictMask n (actMask (by omega : n + 2 ≤ 6) ((permSplitLastTwo n).symm (p, τ)) r_c) = (parentKeys.get idx).2 ∧
             hasEdge (actMask (by omega : n + 2 ≤ 6) ((permSplitLastTwo n).symm (p, τ)) r_c) n (n + 1) = true ∧
             (∃ u : Fin n, hasEdge (actMask (by omega : n + 2 ≤ 6) ((permSplitLastTwo n).symm (p, τ)) g_c) u.1 n = true ∨
                           hasEdge (actMask (by omega : n + 2 ≤ 6) ((permSplitLastTwo n).symm (p, τ)) g_c) u.1 (n + 1) = true) then
            (wLU (lo_n + idx.1) : ℝ)
          else 0) =
      if hasEdge r_c p.1.1.1 p.1.2.1 = true then
        ∑ τ : Equiv.Perm (Fin n),
          ∑ idx : Fin parentKeys.length,
            if actMask (by omega : n ≤ 6) τ (delTwo (n + 2) (min p.1.1.1 p.1.2.1) (max p.1.1.1 p.1.2.1) g_c) = (parentKeys.get idx).1 ∧
               actMask (by omega : n ≤ 6) τ (delTwo (n + 2) (min p.1.1.1 p.1.2.1) (max p.1.1.1 p.1.2.1) r_c) = (parentKeys.get idx).2 then
              (wLU (lo_n + idx.1) : ℝ)
            else 0
      else 0 := by
    intro ⟨⟨a, b⟩, hab⟩
    by_cases hrab : hasEdge r_c a.1 b.1 = true
    · simp only [hrab, ↓reduceIte]
      apply Finset.sum_congr rfl; intro τ _
      apply Finset.sum_congr rfl; intro idx _
      have hg := permSplitLastTwo_spec hn2 hn4 g_c a b hab τ
      have hr := permSplitLastTwo_spec hn2 hn4 r_c a b hab τ
      simp only [hg.1, hr.1, hr.2, hrab, hcross_auto, and_true]
    · simp only [hrab]
      apply Finset.sum_eq_zero; intro τ _
      apply Finset.sum_eq_zero; intro idx _
      have hr := permSplitLastTwo_spec hn2 hn4 r_c a b hab τ
      simp [hr.2, hrab]
  simp_rw [hterm]
  -- Define unordered-pair contribution `F_pair (x, y)` (for `x < y`)
  let F_pair : ℕ × ℕ → ℝ := fun ⟨x, y⟩ =>
    if hasEdge r_c x y = true then
      2 * ∑ τ : Equiv.Perm (Fin n),
        ∑ idx : Fin parentKeys.length,
          if actMask (by omega : n ≤ 6) τ (delTwo (n + 2) x y g_c) = (parentKeys.get idx).1 ∧
             actMask (by omega : n ≤ 6) τ (delTwo (n + 2) x y r_c) = (parentKeys.get idx).2 then
            (wLU (lo_n + idx.1) : ℝ)
          else 0
    else 0
  -- Pair up `(a, b)` with `(b, a)` to reduce sum over ordered distinct pairs to sum over `pairsUpTo (n + 2)`!
  have hpairs_eq : (∑ p : {p : Fin (n + 2) × Fin (n + 2) // p.1 ≠ p.2},
      if hasEdge r_c p.1.1.1 p.1.2.1 = true then
        ∑ τ : Equiv.Perm (Fin n),
          ∑ idx : Fin parentKeys.length,
            if actMask (by omega : n ≤ 6) τ (delTwo (n + 2) (min p.1.1.1 p.1.2.1) (max p.1.1.1 p.1.2.1) g_c) = (parentKeys.get idx).1 ∧
               actMask (by omega : n ≤ 6) τ (delTwo (n + 2) (min p.1.1.1 p.1.2.1) (max p.1.1.1 p.1.2.1) r_c) = (parentKeys.get idx).2 then
              (wLU (lo_n + idx.1) : ℝ)
            else 0
      else 0) =
      ((pairsUpTo (n + 2)).map F_pair).sum := by
    let upEquiv : {p : Fin (n + 2) × Fin (n + 2) // p.1 ≠ p.2} ≃
        {p : Fin (n + 2) × Fin (n + 2) // p.1.1 < p.2.1} × Bool :=
      { toFun := fun ⟨⟨a, b⟩, hab⟩ =>
          if h : a.1 < b.1 then (⟨(a, b), h⟩, false)
          else (⟨(b, a), by dsimp only; have : a.1 ≠ b.1 := fun heq => hab (Fin.ext heq); omega⟩, true)
        invFun := fun ⟨⟨⟨x, y⟩, hxy⟩, sw⟩ =>
          if sw then ⟨(y, x), fun h => by dsimp only at h hxy; have := congrArg Fin.val h; omega⟩
          else ⟨(x, y), fun h => by dsimp only at h hxy; have := congrArg Fin.val h; omega⟩
        left_inv := fun ⟨⟨a, b⟩, hab⟩ => by
          by_cases h : a.1 < b.1 <;> simp [h]
        right_inv := fun ⟨⟨⟨x, y⟩, hxy⟩, sw⟩ => by
          dsimp only at hxy
          cases sw <;> simp [hxy, show ¬ (y.1 < x.1) by omega] }
    rw [← upEquiv.symm.sum_comp, Fintype.sum_prod_type]
    have hbool : ∀ q : {p : Fin (n + 2) × Fin (n + 2) // p.1.1 < p.2.1},
        (∑ sw : Bool,
          let p := upEquiv.symm (q, sw)
          if hasEdge r_c p.1.1.1 p.1.2.1 = true then
            ∑ τ : Equiv.Perm (Fin n),
              ∑ idx : Fin parentKeys.length,
                if actMask (by omega : n ≤ 6) τ (delTwo (n + 2) (min p.1.1.1 p.1.2.1) (max p.1.1.1 p.1.2.1) g_c) = (parentKeys.get idx).1 ∧
                   actMask (by omega : n ≤ 6) τ (delTwo (n + 2) (min p.1.1.1 p.1.2.1) (max p.1.1.1 p.1.2.1) r_c) = (parentKeys.get idx).2 then
                  (wLU (lo_n + idx.1) : ℝ)
                else 0
          else 0) = F_pair (q.1.1.1, q.1.2.1) := by
      intro ⟨⟨x, y⟩, hxy⟩
      dsimp only at hxy
      simp only [Fintype.sum_bool, upEquiv, Equiv.coe_fn_symm_mk, ↓reduceIte, Bool.false_eq_true,
        F_pair, hasEdge_symm r_c y.1 x.1, min_eq_left (le_of_lt hxy), max_eq_right (le_of_lt hxy),
        min_eq_right (le_of_lt hxy), max_eq_left (le_of_lt hxy)]
      split_ifs <;> ring
    simp_rw [hbool]
    have hpu_nd : (pairsUpTo (n + 2)).Nodup := pairsUpTo_nodup (by omega) (by omega)
    rw [← List.sum_toFinset _ hpu_nd]
    refine Finset.sum_bij (fun q _ => (q.1.1.1, q.1.2.1)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro ⟨⟨x, y⟩, hxy⟩ _
      rw [List.mem_toFinset]; unfold pairsUpTo
      exact List.mem_flatMap.mpr ⟨x.1, List.mem_range.mpr x.2,
        List.mem_map.mpr ⟨y.1, List.mem_filter.mpr ⟨List.mem_range.mpr y.2, decide_eq_true hxy⟩, rfl⟩⟩
    · intro ⟨⟨x1, y1⟩, _⟩ _ ⟨⟨x2, y2⟩, _⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Subtype.ext (Prod.ext (Fin.ext heq.1) (Fin.ext heq.2))
    · intro ⟨x, y⟩ hxy
      rw [List.mem_toFinset] at hxy; unfold pairsUpTo at hxy
      rcases List.mem_flatMap.mp hxy with ⟨x', hx', h2⟩
      rcases List.mem_map.mp h2 with ⟨y', hy', heq⟩
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      rw [List.mem_range] at hx'
      rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hy'
      exact ⟨⟨(⟨x', hx'⟩, ⟨y', hy'.1⟩), hy'.2⟩, Finset.mem_univ _, rfl⟩
  rw [hpairs_eq]
  -- Now prove by structural induction on `(ps, ws)` that `checkLUDelWalk` implies `((ps.map F_pair).sum) = evalLUChildList`!
  have hwalk : ∀ (ps : List (ℕ × ℕ)) (ws : List ℕ),
      (∀ p ∈ ps, p.1 < p.2 ∧ p.2 < n + 2) →
      checkLUDelWalk n keyPackTree g_c r_c ps ws = true →
      (ps.map F_pair).sum = (evalLUChildList wLUAttScaled ws : ℝ) := by
    intro ps
    induction ps with
    | nil =>
      intro ws _ h
      cases ws with
      | nil => simp [evalLUChildList]
      | cons _ _ => simp [checkLUDelWalk] at h
    | cons p ps ih =>
      intro ws hp h
      rcases p with ⟨x, y⟩
      unfold checkLUDelWalk at h
      simp only [List.map_cons, List.sum_cons]
      by_cases hred : hasEdge r_c x y = true
      · simp only [hred, ↓reduceIte] at h
        cases ws with
        | nil => simp at h
        | cons w ws' =>
          simp only [Bool.and_eq_true] at h
          rw [ih ws' (fun q hq => hp q (List.mem_cons_of_mem _ hq)) h.2]
          simp only [evalLUChildList, Int.cast_add]
          congr 1
          -- Prove `F_pair (x, y) = if w == 0 then 0 else wLUAttScaled.get2 0 ((w - 1) >>> 18)`
          have he := h.1
          dsimp only [F_pair, checkLUDelEntry] at he ⊢
          simp only [hred, ↓reduceIte]
          let gd := delTwo (n + 2) x y g_c
          let rd := delTwo (n + 2) x y r_c
          have hsub_d : isSubmask rd gd = true := by
            rw [isSubmask_iff_testBit]; intro k hk
            dsimp only [rd] at hk; dsimp only [gd]
            unfold delTwo at hk ⊢
            rw [show n + 2 - 1 = n + 1 by omega] at hk ⊢
            have h1 := (delVert_testBit (by omega : 3 ≤ n + 1) (by omega : n + 1 ≤ 6)).mp hk
            rw [delVert_testBit (by omega : 3 ≤ n + 1) (by omega : n + 1 ≤ 6)]
            refine ⟨h1.1, ?_⟩
            have h1' := h1.2
            have ha := (pairEnd_lt_of_lt_sizeAt (by omega : n ≤ 6) h1.1)
            have ha1 : insVert x (pairEnd k).1 < n + 1 := by unfold insVert; split_ifs <;> omega
            have hb1 : insVert x (pairEnd k).2 < n + 1 := by unfold insVert; split_ifs <;> omega
            rw [hasEdge_delVert (by omega) (by omega) ha1 hb1] at h1' ⊢
            rw [hasEdge_iff_testBit] at h1' ⊢
            exact ⟨h1'.1, (isSubmask_iff_testBit r_c g_c).mp hrg_c _ h1'.2⟩
          have hgd_lt : gd < 1 <<< sizeAt n := delTwo_lt (by omega : 4 ≤ n + 2) (by omega : n + 2 ≤ 6)
          have hrd_lt : rd < 1 <<< sizeAt n := delTwo_lt (by omega : 4 ≤ n + 2) (by omega : n + 2 ≤ 6)
          by_cases hw0 : (w == 0) = true
          · simp only [hw0, ↓reduceIte] at he ⊢
            have hinv_vc : validColored n gd rd = false := by simpa using he
            simp only [Int.cast_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
            apply Finset.sum_eq_zero; intro τ _
            apply Finset.sum_eq_zero; intro idx _
            rw [ite_eq_right_iff]; rintro ⟨hgτ, hrτ⟩
            exfalso
            have hvk := hvalid (parentKeys.get idx) (List.get_mem _ _)
            unfold validColored at hvk
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hvk
            rcases hvk with ⟨⟨⟨⟨⟨⟨_, _⟩, hkg⟩, hkr0⟩, hkrg⟩, hkconn⟩, hklink⟩
            have hgd_eq : gd = actMask (by omega : n ≤ 6) τ⁻¹ (parentKeys.get idx).1 := by
              rw [← hgτ, ← actMask_mul, inv_mul_cancel, actMask_one (by omega) hgd_lt]
            have hrd_eq : rd = actMask (by omega : n ≤ 6) τ⁻¹ (parentKeys.get idx).2 := by
              rw [← hrτ, ← actMask_mul, inv_mul_cancel, actMask_one (by omega) hrd_lt]
            have hvc_true : validColored n gd rd = true := by
              unfold validColored; simp only [Bool.and_eq_true, decide_eq_true_eq]
              rw [hgd_eq, hrd_eq]
              exact ⟨⟨⟨⟨⟨⟨hn2, by omega⟩, actMask_lt _ _ _⟩,
                actMask_preserves_pos _ _ (isSubmask_lt hkrg hkg) hkr0⟩,
                actMask_preserves_submask _ _ hkrg⟩,
                actMask_preserves_connected (by omega) _ _ hkconn⟩,
                actMask_preserves_linked _ _ hkrg hkg hklink⟩
            rw [hvc_true] at hinv_vc; exact absurd hinv_vc (by decide)
          · simp only [hw0, Bool.false_eq_true, ↓reduceIte] at he ⊢
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
            have hkplt : ((w - 1) >>> 18) < 53 := he.1.1.1
            have hkpn : ((keyPackTree.get4 0 ((w - 1) >>> 18)) &&& 7) = n := he.1.1.2
            have hperm_v : isValidPerm n ((w - 1) &&& 262143) = true := he.1.2
            have hrel_g : (relabelBothFast n ((w - 1) &&& 262143) gd rd).1 =
                (((keyPackTree.get4 0 ((w - 1) >>> 18)) >>> 3) &&& 32767) := congrArg Prod.fst he.2
            have hrel_r : (relabelBothFast n ((w - 1) &&& 262143) gd rd).2 =
                (((keyPackTree.get4 0 ((w - 1) >>> 18)) >>> 18) &&& 32767) := congrArg Prod.snd he.2
            let kp := (w - 1) >>> 18
            let perm := (w - 1) &&& 262143
            have hkp_rng := hpack_n kp hkplt hkpn
            let idx₀ : Fin parentKeys.length := ⟨kp - lo_n, by omega⟩
            have hkp_eq : lo_n + idx₀.1 = kp := by dsimp [idx₀]; omega
            have hpk := hpack idx₀
            rw [hkp_eq] at hpk
            have hrel_both := relabelBothFast_eq hn2 (by omega) hperm_v hsub_d
            rw [relabelMask_eq_actMask (by omega) hperm_v, relabelMask_eq_actMask (by omega) hperm_v] at hrel_both
            let π : Equiv.Perm (Fin n) := permEquiv n perm hperm_v
            have hπg : actMask (by omega : n ≤ 6) π gd = (parentKeys.get idx₀).1 := by
              have := congrArg Prod.fst hrel_both; dsimp only at this; rw [← this, hrel_g, hpk.2.1]
            have hπr : actMask (by omega : n ≤ 6) π rd = (parentKeys.get idx₀).2 := by
              have := congrArg Prod.snd hrel_both; dsimp only at this; rw [← this, hrel_r, hpk.2.2]
            have honly_idx0 : ∀ (τ : Equiv.Perm (Fin n)) (idx : Fin parentKeys.length),
                actMask (by omega : n ≤ 6) τ gd = (parentKeys.get idx).1 →
                actMask (by omega : n ≤ 6) τ rd = (parentKeys.get idx).2 →
                idx = idx₀ := by
              intro τ idx h1 h2
              have hk_eq : parentKeys.get idx₀ = parentKeys.get idx := by
                apply hdisj _ (List.get_mem _ _) _ (List.get_mem _ _)
                refine ⟨τ * π⁻¹, ?_, ?_⟩
                · rw [← hπg, ← actMask_mul, mul_assoc, inv_mul_cancel, mul_one, h1]
                · rw [← hπr, ← actMask_mul, mul_assoc, inv_mul_cancel, mul_one, h2]
              exact (List.nodup_iff_injective_get.mp hnd hk_eq).symm
            have hcol : ∀ τ : Equiv.Perm (Fin n),
                (∑ idx : Fin parentKeys.length,
                  if actMask (by omega : n ≤ 6) τ gd = (parentKeys.get idx).1 ∧
                     actMask (by omega : n ≤ 6) τ rd = (parentKeys.get idx).2 then
                    (wLU (lo_n + idx.1) : ℝ)
                  else 0) =
                if actMask (by omega : n ≤ 6) τ gd = (parentKeys.get idx₀).1 ∧
                   actMask (by omega : n ≤ 6) τ rd = (parentKeys.get idx₀).2 then
                  (wLU kp : ℝ)
                else 0 := by
              intro τ
              rw [Finset.sum_eq_single idx₀]
              · rw [hkp_eq]
              · intro idx _ hne
                rw [ite_eq_right_iff]; rintro ⟨h1, h2⟩; exact absurd (honly_idx0 τ idx h1 h2) hne
              · intro h'; exact absurd (Finset.mem_univ idx₀) h'
            have hsum_col : (∑ τ : Equiv.Perm (Fin n),
                ∑ idx : Fin parentKeys.length,
                  if actMask (by omega : n ≤ 6) τ gd = (parentKeys.get idx).1 ∧
                     actMask (by omega : n ≤ 6) τ rd = (parentKeys.get idx).2 then
                    (wLU (lo_n + idx.1) : ℝ)
                  else 0) =
                ∑ τ : Equiv.Perm (Fin n),
                  if actMask (by omega : n ≤ 6) τ gd = (parentKeys.get idx₀).1 ∧
                     actMask (by omega : n ≤ 6) τ rd = (parentKeys.get idx₀).2 then
                    (wLU kp : ℝ)
                  else 0 := Finset.sum_congr rfl fun τ _ => hcol τ
            change 2 * (∑ τ : Equiv.Perm (Fin n),
                ∑ idx : Fin parentKeys.length,
                  if actMask (by omega : n ≤ 6) τ gd = (parentKeys.get idx).1 ∧
                     actMask (by omega : n ≤ 6) τ rd = (parentKeys.get idx).2 then
                    (wLU (lo_n + idx.1) : ℝ)
                  else 0) = _
            rw [hsum_col]
            rw [← Equiv.sum_comp (Equiv.mulRight π)]
            change 2 * (∑ α : Equiv.Perm (Fin n),
                if actMask (by omega : n ≤ 6) (α * π) gd = (parentKeys.get idx₀).1 ∧
                   actMask (by omega : n ≤ 6) (α * π) rd = (parentKeys.get idx₀).2 then
                  (wLU kp : ℝ)
                else 0) = _
            have hstab_iff : ∀ α : Equiv.Perm (Fin n),
                (actMask (by omega : n ≤ 6) (α * π) gd = (parentKeys.get idx₀).1 ∧
                 actMask (by omega : n ≤ 6) (α * π) rd = (parentKeys.get idx₀).2) ↔
                (actMask (by omega : n ≤ 6) α (parentKeys.get idx₀).1 = (parentKeys.get idx₀).1 ∧
                 actMask (by omega : n ≤ 6) α (parentKeys.get idx₀).2 = (parentKeys.get idx₀).2) := fun α => by
              simp only [actMask_mul, hπg, hπr]
            simp_rw [hstab_iff]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
              ← autCount_eq_card_stab hn2 (by omega : n ≤ 6)]
            change 2 * ((autCount n (parentKeys.get idx₀).1 (parentKeys.get idx₀).2 : ℝ) * (wLU kp : ℝ)) =
              ((wLUAttScaled.get2 (0 : ℤ) kp : ℤ) : ℝ)
            rw [← hkp_eq, hwLU idx₀]
            push_cast; ring
      · simp only [hred, Bool.false_eq_true, ↓reduceIte] at h
        have hF0 : F_pair (x, y) = 0 := by simp [F_pair, hred]
        rw [hF0, zero_add]
        exact ih ws (fun q hq => hp q (List.mem_cons_of_mem _ hq)) h
  apply hwalk (pairsUpTo (n + 2)) wits _ hwits
  intro ⟨x, y⟩ hxy
  unfold pairsUpTo at hxy
  rcases List.mem_flatMap.mp hxy with ⟨x', hx', h2⟩
  rcases List.mem_map.mp h2 with ⟨y', hy', heq⟩
  simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hy'
  exact ⟨hy'.2, hy'.1⟩

end ErdosNesetril

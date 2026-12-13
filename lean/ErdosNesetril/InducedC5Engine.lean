module

public import ErdosNesetril.MarkedCounts
import Mathlib.Tactic

@[expose] public section

/-!
# Kernel-Checked Reflective Engine for Marked Induced-`C₅` Certificates

Pure `Nat`/`Int`/`List` certificate verifier (ZERO `native_decide`, ZERO `Array`,
ZERO mutable tree updates) using:
1. Column-oriented `MarkedS` records (zero `getD` overhead, `(a + b)^2` inductive PSD proof).
2. Explicit permutation witnesses `(keyId, perm)` verified on the fly via `applyPermPat`.
3. 3-pass radix-16 bucket grouping (`Buckets16` flat struct, O(1) pattern dispatch).
4. Linear sorted-list merge across parallel shards + `totalLoss ≤ bound` check.
-/

namespace ErdosNesetril

/-! ### Decoding `encodePat` -/

def decN (p : ℕ) : ℕ := p &&& 7
def decG (p : ℕ) : ℕ := (p >>> 3) &&& 32767
def decE (p : ℕ) : ℕ := (p >>> 18) &&& 15
def decF (p : ℕ) : ℕ := (p >>> 22) &&& 15

def validPatCode (p : ℕ) : Bool :=
  validMarked (decN p) (decG p) (decE p) (decF p)

lemma dec_encodePat {n g e f : ℕ} (hn : n < 8) (hg : g < 32768) (he : e < 16) (hf : f < 16) :
    decN (encodePat n g e f) = n ∧
    decG (encodePat n g e f) = g ∧
    decE (encodePat n g e f) = e ∧
    decF (encodePat n g e f) = f := by
  have hlt_tb : ∀ (x w k : ℕ), x < 2 ^ w → w ≤ k → x.testBit k = false := fun x w k hx hwk =>
    testBit_false_of_lt_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hwk))
  have hn' : n < 2 ^ 3 := by omega
  have hg' : g < 2 ^ 15 := by omega
  have he' : e < 2 ^ 4 := by omega
  have hf' : f < 2 ^ 4 := by omega
  have h1 : decN (encodePat n g e f) = n := by
    unfold decN encodePat
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hk : k < 3
    · have h7 : (7 : ℕ).testBit k = true := by interval_cases k <;> decide
      simp [h7, show ¬ (3 ≤ k) by omega, show ¬ (18 ≤ k) by omega, show ¬ (22 ≤ k) by omega]
    · simp [hlt_tb 7 3 k (by decide) (by omega), hlt_tb n 3 k hn' (by omega)]
  have h2 : decG (encodePat n g e f) = g := by
    unfold decG encodePat
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hk : k < 15
    · have hm : (32767 : ℕ).testBit k = true := by interval_cases k <;> decide
      simp [hm, hlt_tb n 3 (3 + k) hn' (by omega), show 3 ≤ 3 + k by omega,
        show ¬ (18 ≤ 3 + k) by omega, show ¬ (22 ≤ 3 + k) by omega]
    · simp [hlt_tb 32767 15 k (by decide) (by omega), hlt_tb g 15 k hg' (by omega)]
  have h3 : decE (encodePat n g e f) = e := by
    unfold decE encodePat
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hk : k < 4
    · have hm : (15 : ℕ).testBit k = true := by interval_cases k <;> decide
      simp [hm, hlt_tb n 3 (18 + k) hn' (by omega), hlt_tb g 15 (18 + k - 3) hg' (by omega),
        show 3 ≤ 18 + k by omega, show 18 ≤ 18 + k by omega, show ¬ (22 ≤ 18 + k) by omega]
    · simp [hlt_tb 15 4 k (by decide) (by omega), hlt_tb e 4 k he' (by omega)]
  have h4 : decF (encodePat n g e f) = f := by
    unfold decF encodePat
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hk : k < 4
    · have hm : (15 : ℕ).testBit k = true := by interval_cases k <;> decide
      simp [hm, hlt_tb n 3 (22 + k) hn' (by omega), hlt_tb g 15 (22 + k - 3) hg' (by omega),
        hlt_tb e 4 (22 + k - 18) he' (by omega),
        show 3 ≤ 22 + k by omega, show 18 ≤ 22 + k by omega, show 22 ≤ 22 + k by omega]
    · simp [hlt_tb 15 4 k (by decide) (by omega), hlt_tb f 4 k hf' (by omega)]
  exact ⟨h1, h2, h3, h4⟩

/-! ### Certificate Data Structures & Evaluators -/

abbrev RawTerm := ℕ × ℕ × ℕ × ℕ × ℤ
abbrev KeyTerm := ℕ × ℕ × ℤ

structure MarkedD where
  n : ℕ
  g : ℕ
  e : ℕ
  f : ℕ
  v : ℕ
  t : ℤ

structure MarkedA where
  n : ℕ
  g : ℕ
  e : ℕ
  f : ℕ
  t : ℤ

/-- Column-oriented PSD square family: each flag carries `(g, e, col)` where `col` has length `rank`. -/
structure MarkedS where
  k : ℕ
  m : ℕ
  rank : ℕ
  items : List (ℕ × ℕ × List ℤ)

structure MarkedShard where
  dRecs : List MarkedD
  aRecs : List MarkedA
  sRecs : List MarkedS

def scaleMult : ℤ := 10000000000
def scaleBig : ℤ := 10000000000000000000000

def dotCols : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + dotCols as bs
  | _, _ => 0

def evalRaw (Xval : ℕ → ℕ → ℕ → ℕ → ℝ) (L : List RawTerm) : ℝ :=
  (L.map fun (n, g, e, f, c) => (c : ℝ) * Xval n g e f).sum

def evalPat (Xval : ℕ → ℕ → ℕ → ℕ → ℝ) (p : ℕ) : ℝ :=
  Xval (decN p) (decG p) (decE p) (decF p)

def evalKeyList (Xval : ℕ → ℕ → ℕ → ℕ → ℝ) (L : List KeyTerm) : ℝ :=
  (L.map fun (_, p, c) => (c : ℝ) * evalPat Xval p).sum

lemma evalRaw_nil (Xval : ℕ → ℕ → ℕ → ℕ → ℝ) : evalRaw Xval [] = 0 := rfl

lemma evalRaw_cons (Xval : ℕ → ℕ → ℕ → ℕ → ℝ) (x : RawTerm) (xs : List RawTerm) :
    evalRaw Xval (x :: xs) = (x.2.2.2.2 : ℝ) * Xval x.1 x.2.1 x.2.2.1 x.2.2.2.1 + evalRaw Xval xs := rfl

lemma evalRaw_append (Xval : ℕ → ℕ → ℕ → ℕ → ℝ) (L₁ L₂ : List RawTerm) :
    evalRaw Xval (L₁ ++ L₂) = evalRaw Xval L₁ + evalRaw Xval L₂ := by
  unfold evalRaw; rw [List.map_append, List.sum_append]

lemma evalKeyList_nil (Xval : ℕ → ℕ → ℕ → ℕ → ℝ) : evalKeyList Xval [] = 0 := rfl

lemma evalKeyList_cons (Xval : ℕ → ℕ → ℕ → ℕ → ℝ) (x : KeyTerm) (xs : List KeyTerm) :
    evalKeyList Xval (x :: xs) = (x.2.2 : ℝ) * evalPat Xval x.2.1 + evalKeyList Xval xs := rfl

lemma evalKeyList_append (Xval : ℕ → ℕ → ℕ → ℕ → ℝ) (L₁ L₂ : List KeyTerm) :
    evalKeyList Xval (L₁ ++ L₂) = evalKeyList Xval L₁ + evalKeyList Xval L₂ := by
  unfold evalKeyList; rw [List.map_append, List.sum_append]

/-! ### Record Emitters (D, A, S, Objective) -/

def emitDChildren (n g e f v : ℕ) (val : ℤ) : ℕ → List RawTerm → List RawTerm
  | 0, acc => acc
  | a + 1, acc =>
    let acc' := if ((a >>> v) &&& 1) == 1 then (n + 1, g ||| (a <<< sizeAt n), e, f, val) :: acc else acc
    emitDChildren n g e f v val a acc'

def emitD (d : MarkedD) (acc : List RawTerm) : Option (List RawTerm) :=
  if 2 ≤ d.n && d.n < 6 && d.g < (1 <<< sizeAt d.n) &&
     d.e < sizeAt d.n && d.f < sizeAt d.n && d.v < d.n then
    let val := d.t * scaleMult
    some ((d.n, d.g, d.e, d.f, -val) :: emitDChildren d.n d.g d.e d.f d.v val (1 <<< d.n) acc)
  else none

def emitA (a : MarkedA) (acc : List RawTerm) : Option (List RawTerm) :=
  if 2 ≤ a.n && a.n ≤ 6 && a.g < (1 <<< sizeAt a.n) &&
     a.e < sizeAt a.n && a.f < sizeAt a.n && 0 < a.t then
    let val := a.t * scaleMult
    some ((a.n, a.g, a.e, a.e, -val) :: (a.n, a.g, a.f, a.f, -val) :: (a.n, a.g, a.e, a.f, 2 * val) :: acc)
  else none

def emitSCross (n gbase e f : ℕ) (coef : ℤ) : List ℕ → List RawTerm → List RawTerm
  | [], acc => acc
  | extra :: rest, acc => emitSCross n gbase e f coef rest ((n, gbase ||| extra, e, f, coef) :: acc)

def emitSInner (k m : ℕ) (cm : List ℕ) (g₁ e₁ : ℕ) (c₁ : List ℤ) :
    List (ℕ × ℕ × List ℤ) → List RawTerm → List RawTerm
  | [], acc => acc
  | (g₂, e₂, c₂) :: rest, acc =>
    let coef := -2 * dotCols c₁ c₂
    let acc' := if coef == 0 then acc
      else emitSCross (k + 2 * m) (g₁ ||| liftMask k m g₂) e₁ (liftPair k m e₂) coef cm acc
    emitSInner k m cm g₁ e₁ c₁ rest acc'

def emitSOuter (k m : ℕ) (cm : List ℕ) : List (ℕ × ℕ × List ℤ) → List RawTerm → List RawTerm
  | [], acc => acc
  | (g₁, e₁, c₁) :: rest, acc =>
    let coef := -(dotCols c₁ c₁)
    let acc1 := if coef == 0 then acc
      else emitSCross (k + 2 * m) (g₁ ||| liftMask k m g₁) e₁ (liftPair k m e₁) coef cm acc
    let acc2 := emitSInner k m cm g₁ e₁ c₁ rest acc1
    emitSOuter k m cm rest acc2

def checkSItems (k m rank core : ℕ) : List (ℕ × ℕ × List ℤ) → Bool
  | [] => true
  | (g, e, col) :: rest =>
    g < (1 <<< sizeAt (k + m)) && e < sizeAt (k + m) &&
    (g &&& ((1 <<< sizeAt k) - 1)) == core && col.length == rank &&
    checkSItems k m rank core rest

def emitS (s : MarkedS) (acc : List RawTerm) : Option (List RawTerm) :=
  match s.items with
  | [] => some acc
  | (g0, _, _) :: _ =>
    let core := g0 &&& ((1 <<< sizeAt s.k) - 1)
    if 1 ≤ s.k && 2 ≤ s.k + s.m && s.k + 2 * s.m ≤ 6 &&
       checkSItems s.k s.m s.rank core s.items then
      some (emitSOuter s.k s.m (crossMasks s.k s.m) s.items acc)
    else none

def emitDList : List MarkedD → List RawTerm → Option (List RawTerm)
  | [], acc => some acc
  | d :: ds, acc =>
    match emitD d acc with
    | none => none
    | some acc' => emitDList ds acc'

def emitAList : List MarkedA → List RawTerm → Option (List RawTerm)
  | [], acc => some acc
  | a :: as, acc =>
    match emitA a acc with
    | none => none
    | some acc' => emitAList as acc'

def emitSList : List MarkedS → List RawTerm → Option (List RawTerm)
  | [], acc => some acc
  | s :: ss, acc =>
    match emitS s acc with
    | none => none
    | some acc' => emitSList ss acc'

def emitShard (sh : MarkedShard) : Option (List RawTerm) :=
  match emitDList sh.dRecs [] with
  | none => none
  | some acc1 =>
    match emitAList sh.aRecs acc1 with
    | none => none
    | some acc2 => emitSList sh.sRecs acc2

/-- Objective emitter for `scaleBig * (2 F + (num / den) * η)`. -/
def emitObjP (g : ℕ) (acc : List RawTerm) : List RawTerm :=
  match g with
  | 0 => acc
  | g' + 1 =>
    let acc1 :=
      if (g' &&& 33) == 33 && (g' &&& 30) != 0 then
        let acc0 := (4, g', 0, 5, -scaleBig) :: acc
        if (g' &&& 6) != 0 && (g' &&& 24) != 0 then (4, g', 0, 0, scaleBig) :: acc0 else acc0
      else acc
    emitObjP g' acc1

def emitObj (lamScaled : ℤ) : List RawTerm :=
  (3, 7, 0, 0, 2 * scaleBig) :: (5, 236, 3, 2, lamScaled) :: emitObjP 64 []

/-! ### Witness Unpacking, Routing & 3-Pass Radix-16 Grouping -/

/-- Unpack `k` 30-bit words from a big integer `chunk` into `acc` (least-significant word first). -/
def unpackWords : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | k + 1, chunk, acc =>
    (chunk &&& 1073741823) :: unpackWords k (chunk >>> 30) acc

/-- Unpack a list of `(count, packedNat)` chunks into a flat witness stream. -/
def unpackWits : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (cnt, chunk) :: rest => unpackWords cnt chunk (unpackWits rest)

/-- Route raw terms using `(keyId, perm)` witnesses (dropping unlinked zero terms!). -/
def routeRaw : List RawTerm → List ℕ → List KeyTerm → Option (List KeyTerm)
  | [], _, acc => some acc
  | (n, g, e, f, coef) :: rest, wits, acc =>
    if 2 ≤ n && n ≤ 6 && g < (1 <<< sizeAt n) && e < sizeAt n && f < sizeAt n then
      if isJoined g e f then
        match wits with
        | [] => none
        | w :: ws =>
          let keyId := w &&& 4095
          let perm := w >>> 12
          if isValidPerm n perm then
            routeRaw rest ws ((keyId, applyPermPat n perm g e f, coef) :: acc)
          else none
      else
        routeRaw rest wits acc
    else none

/-- Flat 16-way bucket container for O(1) radix dispatch without indexing or mutation. -/
structure Buckets16 (α : Type) where
  b0 : List α := []
  b1 : List α := []
  b2 : List α := []
  b3 : List α := []
  b4 : List α := []
  b5 : List α := []
  b6 : List α := []
  b7 : List α := []
  b8 : List α := []
  b9 : List α := []
  b10 : List α := []
  b11 : List α := []
  b12 : List α := []
  b13 : List α := []
  b14 : List α := []
  b15 : List α := []

def split16 (shift : ℕ) : List KeyTerm → Buckets16 KeyTerm → Buckets16 KeyTerm
  | [], bk => bk
  | x :: xs, bk =>
    let bk' :=
      match (x.1 >>> shift) &&& 15 with
      | 0  => { bk with b0  := x :: bk.b0 }
      | 1  => { bk with b1  := x :: bk.b1 }
      | 2  => { bk with b2  := x :: bk.b2 }
      | 3  => { bk with b3  := x :: bk.b3 }
      | 4  => { bk with b4  := x :: bk.b4 }
      | 5  => { bk with b5  := x :: bk.b5 }
      | 6  => { bk with b6  := x :: bk.b6 }
      | 7  => { bk with b7  := x :: bk.b7 }
      | 8  => { bk with b8  := x :: bk.b8 }
      | 9  => { bk with b9  := x :: bk.b9 }
      | 10 => { bk with b10 := x :: bk.b10 }
      | 11 => { bk with b11 := x :: bk.b11 }
      | 12 => { bk with b12 := x :: bk.b12 }
      | 13 => { bk with b13 := x :: bk.b13 }
      | 14 => { bk with b14 := x :: bk.b14 }
      | _  => { bk with b15 := x :: bk.b15 }
    split16 shift xs bk'

def sumSameLeaf (k pat : ℕ) : List KeyTerm → ℤ → Option ℤ
  | [], acc => some acc
  | (ki, pi, ci) :: rest, acc =>
    if ki == k && pi == pat then sumSameLeaf k pat rest (acc + ci) else none

def collapseLeaf (k : ℕ) (L : List KeyTerm) (tail : List KeyTerm) : Option (List KeyTerm) :=
  match L with
  | [] => some tail
  | (k0, p0, c0) :: rest =>
    if k0 == k && validPatCode p0 then
      match sumSameLeaf k p0 rest c0 with
      | none => none
      | some tot => if tot == 0 then some tail else some ((k, p0, tot) :: tail)
    else none

def bindOpt (f : List KeyTerm → Option (List KeyTerm)) : Option (List KeyTerm) → Option (List KeyTerm)
  | none => none
  | some xs => f xs

def collapseBuckets16 (base step : ℕ) (f : ℕ → List KeyTerm → List KeyTerm → Option (List KeyTerm))
    (bk : Buckets16 KeyTerm) (tail : List KeyTerm) : Option (List KeyTerm) :=
  bindOpt (f (base + 0  * step) bk.b0) <|
  bindOpt (f (base + 1  * step) bk.b1) <|
  bindOpt (f (base + 2  * step) bk.b2) <|
  bindOpt (f (base + 3  * step) bk.b3) <|
  bindOpt (f (base + 4  * step) bk.b4) <|
  bindOpt (f (base + 5  * step) bk.b5) <|
  bindOpt (f (base + 6  * step) bk.b6) <|
  bindOpt (f (base + 7  * step) bk.b7) <|
  bindOpt (f (base + 8  * step) bk.b8) <|
  bindOpt (f (base + 9  * step) bk.b9) <|
  bindOpt (f (base + 10 * step) bk.b10) <|
  bindOpt (f (base + 11 * step) bk.b11) <|
  bindOpt (f (base + 12 * step) bk.b12) <|
  bindOpt (f (base + 13 * step) bk.b13) <|
  bindOpt (f (base + 14 * step) bk.b14) <|
  f (base + 15 * step) bk.b15 tail

def radixLevel0 (base : ℕ) (L : List KeyTerm) (tail : List KeyTerm) : Option (List KeyTerm) :=
  match L with
  | [] => some tail
  | _ => collapseBuckets16 base 1 collapseLeaf (split16 0 L {}) tail

def radixLevel1 (base : ℕ) (L : List KeyTerm) (tail : List KeyTerm) : Option (List KeyTerm) :=
  match L with
  | [] => some tail
  | _ => collapseBuckets16 base 16 radixLevel0 (split16 4 L {}) tail

/-- 3-pass radix-16 grouping for keys `< 4096` (returns sorted deduplicated `List KeyTerm`). -/
def radixGroup (L : List KeyTerm) : Option (List KeyTerm) :=
  collapseBuckets16 0 256 radixLevel1 (split16 8 L {}) []

/-- Linear sorted-list merge adding coefficients for matching `(keyId, patCode)` entries. -/
def mergeSorted : List KeyTerm → List KeyTerm → Option (List KeyTerm)
  | [], ys => some ys
  | xs, [] => some xs
  | (k1, p1, c1) :: xs, (k2, p2, c2) :: ys =>
    if k1 < k2 then
      match mergeSorted xs ((k2, p2, c2) :: ys) with
      | none => none
      | some rest => some ((k1, p1, c1) :: rest)
    else if k2 < k1 then
      match mergeSorted ((k1, p1, c1) :: xs) ys with
      | none => none
      | some rest => some ((k2, p2, c2) :: rest)
    else
      if p1 == p2 then
        match mergeSorted xs ys with
        | none => none
        | some rest =>
          let c := c1 + c2
          if c == 0 then some rest else some ((k1, p1, c) :: rest)
      else none

def mergeAll : List (List KeyTerm) → Option (List KeyTerm)
  | [] => some []
  | L :: Ls =>
    match mergeAll Ls with
    | none => none
    | some acc => mergeSorted L acc

def allValidKeyList : List KeyTerm → Bool
  | [] => true
  | (_, p, _) :: rest => validPatCode p && allValidKeyList rest

def totalLoss : List KeyTerm → ℤ
  | [] => 0
  | (_, _, c) :: rest => (if c < 0 then -c else 0) + totalLoss rest

/-- Top-level decidable checker for one parallel shard (proves `evalKeyList X out ≤ 0`). -/
def checkShard (sh : MarkedShard) (witsPacked : List (ℕ × ℕ)) (out : List KeyTerm) : Bool :=
  match emitShard sh with
  | none => false
  | some raw =>
    match routeRaw raw (unpackWits witsPacked) [] with
    | none => false
    | some routed =>
      match radixGroup routed with
      | none => false
      | some grouped => grouped == out

/-- Top-level decidable checker for the objective shard (proves `scaleBig * L_λ = evalKeyList X out`). -/
def checkObjShard (lamScaled : ℤ) (witsPacked : List (ℕ × ℕ)) (out : List KeyTerm) : Bool :=
  match routeRaw (emitObj lamScaled) (unpackWits witsPacked) [] with
  | none => false
  | some routed =>
    match radixGroup routed with
    | none => false
    | some grouped => grouped == out

/-- Top-level decidable checker combining sorted shard outputs and verifying `totalLoss ≤ bound`. -/
def checkCombine (outs : List (List KeyTerm)) (lossBound : ℤ) : Bool :=
  match mergeAll outs with
  | none => false
  | some final => allValidKeyList final && decide (totalLoss final ≤ lossBound)

/-! ### Soundness Proofs -/

section Soundness

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma evalRaw_emitDChildren (Xval : ℕ → ℕ → ℕ → ℕ → ℝ) (n g e f v : ℕ) (val : ℤ)
    (m : ℕ) (acc : List RawTerm) :
    evalRaw Xval (emitDChildren n g e f v val m acc) =
      (val : ℝ) * (∑ a ∈ (Finset.range m).filter (fun a => ((a >>> v) &&& 1) == 1),
        Xval (n + 1) (g ||| (a <<< sizeAt n)) e f) + evalRaw Xval acc := by
  induction m generalizing acc with
  | zero => simp [emitDChildren]
  | succ k ih =>
    unfold emitDChildren
    rw [ih]
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.sum_insert (by simp), evalRaw_cons]; ring
    · rfl

omit [DecidableEq V] in
lemma evalRaw_emitD {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hreg : ∀ v : V, G.degree v = Δ) {w : Sym2 V → ℝ} {Z : ℝ}
    (d : MarkedD) (acc res : List RawTerm) (h : emitD d acc = some res) :
    evalRaw (X G Δ w Z) res = evalRaw (X G Δ w Z) acc := by
  unfold emitD at h
  split_ifs at h with hc
  simp only [Option.some.injEq] at h
  subst h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨hn2, hn6⟩, hg⟩, he⟩, hf⟩, hv⟩
  rw [evalRaw_cons, evalRaw_emitDChildren]
  have hdeg := X_degree (G := G) (w := w) (Z := Z) hΔ hreg hn2 hn6 hg he hf hv
  push_cast
  rw [← hdeg]; ring

omit [DecidableEq V] in
lemma evalRaw_emitA {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} {w : Sym2 V → ℝ} {Z : ℝ}
    (hZ : 0 < Z) (a : MarkedA) (acc res : List RawTerm) (h : emitA a acc = some res) :
    evalRaw (X G Δ w Z) res ≤ evalRaw (X G Δ w Z) acc := by
  unfold emitA at h
  split_ifs at h with hc
  simp only [Option.some.injEq] at h
  subst h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have ht : (0 : ℝ) < (a.t * scaleMult : ℤ) := by
    have : (0 : ℤ) < a.t * scaleMult := mul_pos hc.2 (by decide)
    exact_mod_cast this
  have hd := X_diff (G := G) (Δ := Δ) (w := w) hZ a.n a.g a.e a.f
  simp only [evalRaw_cons]
  push_cast at ht ⊢
  nlinarith

lemma evalRaw_emitSCross (Xval : ℕ → ℕ → ℕ → ℕ → ℝ) (n gbase e f : ℕ) (coef : ℤ)
    (L : List ℕ) (acc : List RawTerm) :
    evalRaw Xval (emitSCross n gbase e f coef L acc) =
      (coef : ℝ) * (L.map (fun extra => Xval n (gbase ||| extra) e f)).sum + evalRaw Xval acc := by
  induction L generalizing acc with
  | nil => simp [emitSCross]
  | cons x xs ih =>
    simp only [emitSCross, ih, List.map_cons, List.sum_cons, evalRaw_cons]
    ring

lemma dotCols_eq_sum (rank : ℕ) (c₁ c₂ : List ℤ) (h1 : c₁.length = rank) (h2 : c₂.length = rank) :
    (dotCols c₁ c₂ : ℝ) = ∑ r : Fin rank, (c₁.getD r.1 0 : ℝ) * (c₂.getD r.1 0 : ℝ) := by
  induction rank generalizing c₁ c₂ with
  | zero =>
    cases c₁ with
    | nil =>
      cases c₂ with
      | nil => simp [dotCols]
      | cons _ _ => simp at h2
    | cons _ _ => simp at h1
  | succ k ih =>
    cases c₁ with
    | nil => simp at h1
    | cons a as =>
      cases c₂ with
      | nil => simp at h2
      | cons b bs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
        rw [Fin.sum_univ_succ]
        simp only [dotCols, Int.cast_add, Int.cast_mul, Fin.val_zero, Fin.val_succ,
          List.getD_cons_zero, List.getD_cons_succ]
        rw [ih as bs h1 h2]

lemma evalRaw_emitSInner {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} {w : Sym2 V → ℝ} {Z : ℝ}
    {k m rank core : ℕ} (hk1 : 1 ≤ k) (hkm2 : 2 ≤ k + m) (hkm6 : k + 2 * m ≤ 6)
    (g₁ e₁ : ℕ) (c₁ : List ℤ)
    (hg₁ : g₁ < 1 <<< sizeAt (k + m)) (he₁ : e₁ < sizeAt (k + m))
    (hc₁_core : (g₁ &&& ((1 <<< sizeAt k) - 1)) = core) (hc₁_len : c₁.length = rank)
    (rest : List (ℕ × ℕ × List ℤ)) (hrest : checkSItems k m rank core rest = true)
    (acc : List RawTerm) :
    let f : ℕ → ℕ → (Fin k → V) → ℝ := fun g e u =>
      ∑ a : Fin m → V, if IsInducedMap G (k + m) g (extendRoot u a) then markW w (extendRoot u a) e else 0
    evalRaw (X G Δ w Z) (emitSInner k m (crossMasks k m) g₁ e₁ c₁ rest acc) =
      (-2 / (2 * Z * (Δ : ℝ) ^ (k + 2 * m - 2))) *
        (∑ r : Fin rank, ∑ u : Fin k → V,
          ((c₁.getD r.1 0 : ℝ) * f g₁ e₁ u) *
            (rest.map (fun it => (it.2.2.getD r.1 0 : ℝ) * f it.1 it.2.1 u)).sum) +
      evalRaw (X G Δ w Z) acc := by
  intro f
  induction rest generalizing acc with
  | nil => simp [emitSInner]
  | cons hd tl ih =>
    rcases hd with ⟨g₂, e₂, c₂⟩
    simp only [checkSItems, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrest
    rcases hrest with ⟨⟨⟨⟨hg₂, he₂⟩, hc₂_core⟩, hc₂_len⟩, htl⟩
    simp only [emitSInner]
    rw [ih htl]
    have hstep : evalRaw (X G Δ w Z)
        (if (-2 * dotCols c₁ c₂ == 0) = true then acc
         else emitSCross (k + 2 * m) (g₁ ||| liftMask k m g₂) e₁ (liftPair k m e₂)
                (-2 * dotCols c₁ c₂) (crossMasks k m) acc) =
        (-2 * (dotCols c₁ c₂ : ℝ)) *
          ((∑ u : Fin k → V, f g₁ e₁ u * f g₂ e₂ u) / (2 * Z * (Δ : ℝ) ^ (k + 2 * m - 2))) +
        evalRaw (X G Δ w Z) acc := by
      have hglue := Xsum_glue_eq_dot (G := G) w hk1 hkm2 hkm6 hg₁ hg₂ he₁ he₂ (hc₁_core.trans hc₂_core.symm)
      have hdiv : ∀ (L : List ℕ) (h : ℕ → ℝ) (c : ℝ),
          (L.map (fun x => h x / c)).sum = (L.map h).sum / c := by
        intro L h c; induction L with | nil => simp | cons x xs ihL => simp [ihL, add_div]
      split_ifs with h0
      · simp only [beq_iff_eq] at h0
        have h0r : (-2 * (dotCols c₁ c₂ : ℝ)) = 0 := by exact_mod_cast h0
        rw [h0r, zero_mul, zero_add]
      · rw [evalRaw_emitSCross]
        push_cast
        congr 1; congr 1
        unfold X
        rw [hdiv, hglue]
    rw [hstep, dotCols_eq_sum rank c₁ c₂ hc₁_len hc₂_len]
    simp only [List.map_cons, List.sum_cons]
    have hdist : (∑ r : Fin rank, ∑ u : Fin k → V,
        (c₁.getD r.1 0 : ℝ) * f g₁ e₁ u *
          ((c₂.getD r.1 0 : ℝ) * f g₂ e₂ u + (tl.map (fun it => (it.2.2.getD r.1 0 : ℝ) * f it.1 it.2.1 u)).sum)) =
      (∑ r : Fin rank, (c₁.getD r.1 0 : ℝ) * (c₂.getD r.1 0 : ℝ)) * (∑ u : Fin k → V, f g₁ e₁ u * f g₂ e₂ u) +
      ∑ r : Fin rank, ∑ u : Fin k → V,
        (c₁.getD r.1 0 : ℝ) * f g₁ e₁ u * (tl.map (fun it => (it.2.2.getD r.1 0 : ℝ) * f it.1 it.2.1 u)).sum := by
      rw [Finset.sum_mul]
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl; intro r _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u _; ring
    rw [hdist]; ring

lemma evalRaw_emitSOuter {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} {w : Sym2 V → ℝ} {Z : ℝ}
    {k m rank core : ℕ} (hk1 : 1 ≤ k) (hkm2 : 2 ≤ k + m) (hkm6 : k + 2 * m ≤ 6)
    (items : List (ℕ × ℕ × List ℤ)) (hitems : checkSItems k m rank core items = true)
    (acc : List RawTerm) :
    let f : ℕ → ℕ → (Fin k → V) → ℝ := fun g e u =>
      ∑ a : Fin m → V, if IsInducedMap G (k + m) g (extendRoot u a) then markW w (extendRoot u a) e else 0
    evalRaw (X G Δ w Z) (emitSOuter k m (crossMasks k m) items acc) =
      (-1 / (2 * Z * (Δ : ℝ) ^ (k + 2 * m - 2))) *
        (∑ r : Fin rank, ∑ u : Fin k → V,
          ((items.map (fun it => (it.2.2.getD r.1 0 : ℝ) * f it.1 it.2.1 u)).sum) ^ 2) +
      evalRaw (X G Δ w Z) acc := by
  intro f
  induction items generalizing acc with
  | nil => simp [emitSOuter]
  | cons hd tl ih =>
    rcases hd with ⟨g₁, e₁, c₁⟩
    simp only [checkSItems, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hitems
    rcases hitems with ⟨⟨⟨⟨hg₁, he₁⟩, hc₁_core⟩, hc₁_len⟩, htl⟩
    simp only [emitSOuter]
    rw [ih htl, evalRaw_emitSInner hk1 hkm2 hkm6 g₁ e₁ c₁ hg₁ he₁ hc₁_core hc₁_len tl htl]
    have hdiag : evalRaw (X G Δ w Z)
        (if (-dotCols c₁ c₁ == 0) = true then acc
         else emitSCross (k + 2 * m) (g₁ ||| liftMask k m g₁) e₁ (liftPair k m e₁)
                (-dotCols c₁ c₁) (crossMasks k m) acc) =
        (-(dotCols c₁ c₁ : ℝ)) *
          ((∑ u : Fin k → V, f g₁ e₁ u * f g₁ e₁ u) / (2 * Z * (Δ : ℝ) ^ (k + 2 * m - 2))) +
        evalRaw (X G Δ w Z) acc := by
      have hglue := Xsum_glue_eq_dot (G := G) w hk1 hkm2 hkm6 hg₁ hg₁ he₁ he₁ rfl
      have hdiv : ∀ (L : List ℕ) (h : ℕ → ℝ) (c : ℝ),
          (L.map (fun x => h x / c)).sum = (L.map h).sum / c := by
        intro L h c; induction L with | nil => simp | cons x xs ihL => simp [ihL, add_div]
      split_ifs with h0
      · simp only [beq_iff_eq] at h0
        have h0r : -(dotCols c₁ c₁ : ℝ) = 0 := by exact_mod_cast h0
        rw [h0r, zero_mul, zero_add]
      · rw [evalRaw_emitSCross]
        push_cast
        congr 1; congr 1
        unfold X
        rw [hdiv, hglue]
    rw [hdiag, dotCols_eq_sum rank c₁ c₁ hc₁_len hc₁_len]
    simp only [List.map_cons, List.sum_cons]
    have hsq : (∑ r : Fin rank, ∑ u : Fin k → V,
        ((c₁.getD r.1 0 : ℝ) * f g₁ e₁ u + (tl.map (fun it => (it.2.2.getD r.1 0 : ℝ) * f it.1 it.2.1 u)).sum) ^ 2) =
      (∑ r : Fin rank, (c₁.getD r.1 0 : ℝ) * (c₁.getD r.1 0 : ℝ)) * (∑ u : Fin k → V, f g₁ e₁ u * f g₁ e₁ u) +
      2 * (∑ r : Fin rank, ∑ u : Fin k → V,
        (c₁.getD r.1 0 : ℝ) * f g₁ e₁ u * (tl.map (fun it => (it.2.2.getD r.1 0 : ℝ) * f it.1 it.2.1 u)).sum) +
      ∑ r : Fin rank, ∑ u : Fin k → V,
        ((tl.map (fun it => (it.2.2.getD r.1 0 : ℝ) * f it.1 it.2.1 u)).sum) ^ 2 := by
      have hexp : ∀ (r : Fin rank) (u : Fin k → V),
          ((c₁.getD r.1 0 : ℝ) * f g₁ e₁ u + (tl.map (fun it => (it.2.2.getD r.1 0 : ℝ) * f it.1 it.2.1 u)).sum) ^ 2 =
          ((c₁.getD r.1 0 : ℝ) * (c₁.getD r.1 0 : ℝ)) * (f g₁ e₁ u * f g₁ e₁ u) +
          2 * ((c₁.getD r.1 0 : ℝ) * f g₁ e₁ u * (tl.map (fun it => (it.2.2.getD r.1 0 : ℝ) * f it.1 it.2.1 u)).sum) +
          ((tl.map (fun it => (it.2.2.getD r.1 0 : ℝ) * f it.1 it.2.1 u)).sum) ^ 2 := fun r u => by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_mul]
    rw [hsq]; ring

lemma evalRaw_emitS {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} {w : Sym2 V → ℝ} {Z : ℝ}
    (hZ : 0 < Z) (s : MarkedS) (acc res : List RawTerm) (h : emitS s acc = some res) :
    evalRaw (X G Δ w Z) res ≤ evalRaw (X G Δ w Z) acc := by
  unfold emitS at h
  cases hitems : s.items with
  | nil => simp [hitems] at h; subst h; exact le_refl _
  | cons hd tl =>
    rcases hd with ⟨g0, e0, c0⟩
    simp only [hitems] at h
    split_ifs at h with hc
    simp only [Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨hk1, hkm2⟩, hkm6⟩, hchk⟩
    rw [← hitems] at hchk ⊢
    rw [evalRaw_emitSOuter hk1 hkm2 hkm6 s.items hchk]
    have hnonpos : (-1 / (2 * Z * (Δ : ℝ) ^ (s.k + 2 * s.m - 2))) *
        (∑ r : Fin s.rank, ∑ u : Fin s.k → V,
          ((s.items.map (fun it => (it.2.2.getD r.1 0 : ℝ) *
            ∑ a : Fin s.m → V, if IsInducedMap G (s.k + s.m) it.1 (extendRoot u a)
              then markW w (extendRoot u a) it.2.1 else 0)).sum) ^ 2) ≤ 0 := by
      apply mul_nonpos_of_nonpos_of_nonneg
      · exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
      · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith

lemma evalRaw_emitShard {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hreg : ∀ v : V, G.degree v = Δ) {w : Sym2 V → ℝ} {Z : ℝ} (hZ : 0 < Z)
    (sh : MarkedShard) (raw : List RawTerm) (h : emitShard sh = some raw) :
    evalRaw (X G Δ w Z) raw ≤ 0 := by
  have hD : ∀ ds acc res, emitDList ds acc = some res → evalRaw (X G Δ w Z) res = evalRaw (X G Δ w Z) acc := by
    intro ds
    induction ds with
    | nil => intro acc res h; simp [emitDList] at h; subst h; rfl
    | cons d ds ih =>
      intro acc res h; unfold emitDList at h
      cases hd : emitD d acc with
      | none => simp [hd] at h
      | some acc' => simp only [hd] at h; rw [ih acc' res h, evalRaw_emitD hΔ hreg d acc acc' hd]
  have hA : ∀ as acc res, emitAList as acc = some res → evalRaw (X G Δ w Z) res ≤ evalRaw (X G Δ w Z) acc := by
    intro as
    induction as with
    | nil => intro acc res h; simp [emitAList] at h; subst h; exact le_refl _
    | cons a as ih =>
      intro acc res h; unfold emitAList at h
      cases ha : emitA a acc with
      | none => simp [ha] at h
      | some acc' => simp only [ha] at h; exact le_trans (ih acc' res h) (evalRaw_emitA hZ a acc acc' ha)
  have hS : ∀ ss acc res, emitSList ss acc = some res → evalRaw (X G Δ w Z) res ≤ evalRaw (X G Δ w Z) acc := by
    intro ss
    induction ss with
    | nil => intro acc res h; simp [emitSList] at h; subst h; exact le_refl _
    | cons s ss ih =>
      intro acc res h; unfold emitSList at h
      cases hs : emitS s acc with
      | none => simp [hs] at h
      | some acc' => simp only [hs] at h; exact le_trans (ih acc' res h) (evalRaw_emitS hZ s acc acc' hs)
  unfold emitShard at h
  cases h1 : emitDList sh.dRecs [] with
  | none => simp [h1] at h
  | some acc1 =>
    simp only [h1] at h
    cases h2 : emitAList sh.aRecs acc1 with
    | none => simp [h2] at h
    | some acc2 =>
      simp only [h2] at h
      calc evalRaw (X G Δ w Z) raw
          ≤ evalRaw (X G Δ w Z) acc2 := hS sh.sRecs acc2 raw h
        _ ≤ evalRaw (X G Δ w Z) acc1 := hA sh.aRecs acc1 acc2 h2
        _ = evalRaw (X G Δ w Z) [] := hD sh.dRecs [] acc1 h1
        _ = 0 := rfl

lemma evalRaw_emitObjP (Xval : ℕ → ℕ → ℕ → ℕ → ℝ) (m : ℕ) (acc : List RawTerm) :
    evalRaw Xval (emitObjP m acc) =
      (scaleBig : ℝ) * (∑ g ∈ ((Finset.range m).filter (fun g => (g &&& 33) == 33 && (g &&& 30) != 0)).filter
          (fun g => (g &&& 6) != 0 && (g &&& 24) != 0), Xval 4 g 0 0) -
      (scaleBig : ℝ) * (∑ g ∈ (Finset.range m).filter (fun g => (g &&& 33) == 33 && (g &&& 30) != 0),
          Xval 4 g 0 5) +
      evalRaw Xval acc := by
  induction m generalizing acc with
  | zero => simp [emitObjP]
  | succ k ih =>
    unfold emitObjP
    rw [ih]
    rw [Finset.range_add_one, Finset.filter_insert]
    cases hP : ((k &&& 33) == 33 && (k &&& 30) != 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte, Finset.filter_insert]
      rw [Finset.sum_insert (by simp)]
      cases hI : ((k &&& 6) != 0 && (k &&& 24) != 0)
      · simp only [Bool.false_eq_true, ↓reduceIte, evalRaw_cons]
        push_cast; ring
      · simp only [↓reduceIte, evalRaw_cons]
        rw [Finset.sum_insert (by simp)]
        push_cast; ring

lemma evalRaw_emitObj {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hreg : ∀ v : V, G.degree v = Δ) {Q : Finset (Sym2 V)} (hQ : IsStrongClique G Q)
    {w : Sym2 V → ℝ} (hsupp : ∀ e, e ∉ Q → w e = 0) (hZ : 0 < ∑ e ∈ Q, (w e) ^ 2)
    (lamScaled : ℤ) :
    let Z : ℝ := ∑ e ∈ Q, (w e) ^ 2
    let W : ℝ := ∑ e ∈ Q, w e
    let η : ℝ := (∑ e ∈ Q, ∑ f ∈ Q, (C_ef G e f : ℝ) * w e * w f) / (2 * (Δ : ℝ) ^ 3 * Z)
    evalRaw (X G Δ w Z) (emitObj lamScaled) =
      (scaleBig : ℝ) * (2 * ((∑ e ∈ Q, gamma G Δ e * (w e) ^ 2 - W ^ 2) / ((Δ : ℝ) ^ 2 * Z))) +
      (lamScaled : ℝ) * η := by
  intro Z W η
  unfold emitObj
  rw [evalRaw_cons, evalRaw_cons, evalRaw_emitObjP, evalRaw_nil, add_zero]
  dsimp only
  have hobj := X_objective hΔ hreg hQ hsupp hZ
  have hpent := X_pentagon (Δ := Δ) hQ.1 hsupp Z
  change ((2 * scaleBig : ℤ) : ℝ) * X G Δ w Z 3 7 0 0 +
      ((lamScaled : ℝ) * X G Δ w Z 5 236 3 2 +
        ((scaleBig : ℝ) * ∑ g ∈ maskI, X G Δ w Z 4 g 0 0 - (scaleBig : ℝ) * ∑ g ∈ maskP, X G Δ w Z 4 g 0 5)) = _
  rw [hpent]
  dsimp only [Z, W] at hobj
  rw [hobj]
  push_cast; ring

/-! ### Routing, Radix-16 & Merge Soundness -/

lemma evalRaw_routeRaw {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    {Q : Finset (Sym2 V)} (hQ : IsStrongClique G Q)
    {w : Sym2 V → ℝ} (hsupp : ∀ e, e ∉ Q → w e = 0) {Z : ℝ}
    (raw : List RawTerm) (wits : List ℕ) (acc res : List KeyTerm)
    (h : routeRaw raw wits acc = some res) :
    evalRaw (X G Δ w Z) raw + evalKeyList (X G Δ w Z) acc = evalKeyList (X G Δ w Z) res := by
  induction raw generalizing wits acc with
  | nil => simp [routeRaw] at h; subst h; simp [evalRaw_nil]
  | cons hd tl ih =>
    rcases hd with ⟨n, g, e, f, coef⟩
    unfold routeRaw at h
    split_ifs at h with hdom hjoin
    · cases wits with
      | nil => simp at h
      | cons wit ws =>
        simp only at h
        split_ifs at h with hperm
        rw [evalRaw_cons, ← ih ws _ h, evalKeyList_cons]
        dsimp only
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hdom
        rcases hdom with ⟨⟨⟨⟨hn2, hn6⟩, _⟩, he⟩, hf⟩
        have hpat : evalPat (X G Δ w Z) (applyPermPat n (wit >>> 12) g e f) = X G Δ w Z n g e f := by
          unfold evalPat applyPermPat
          dsimp only
          have hg' : relabelMask n (wit >>> 12) g < 32768 := by
            have h1 := relabelMask_lt (g := g) hn6 hperm
            have h2 : sizeAt n ≤ 15 := by interval_cases n <;> decide
            rw [Nat.shiftLeft_eq, one_mul] at h1
            exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) h2)
          have he' : relabelPair (wit >>> 12) e < 16 := by
            have h1 := relabelPair_lt hn6 hperm he
            have h2 : sizeAt n ≤ 15 := by interval_cases n <;> decide
            omega
          have hf' : relabelPair (wit >>> 12) f < 16 := by
            have h1 := relabelPair_lt hn6 hperm hf
            have h2 : sizeAt n ≤ 15 := by interval_cases n <;> decide
            omega
          by_cases hle : relabelPair (wit >>> 12) e ≤ relabelPair (wit >>> 12) f
          · simp only [hle, ↓reduceIte]
            rcases dec_encodePat (n := n) (by omega) hg' he' hf' with ⟨d1, d2, d3, d4⟩
            rw [d1, d2, d3, d4, X_perm hn6 hperm he hf]
          · simp only [hle, ↓reduceIte]
            rcases dec_encodePat (n := n) (by omega) hg' hf' he' with ⟨d1, d2, d3, d4⟩
            rw [d1, d2, d3, d4, X_swap, X_perm hn6 hperm he hf]
        rw [hpat]; ring
    · rw [evalRaw_cons, ← ih wits acc h]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hdom
      rcases hdom with ⟨⟨⟨⟨_, hn6⟩, _⟩, he⟩, hf⟩
      have hjoin_f : isJoined g e f = false := Bool.eq_false_iff.mpr hjoin
      rw [X_unlinked hQ hsupp hn6 he hf hjoin_f]; ring

def evalBuckets16 (Xval : ℕ → ℕ → ℕ → ℕ → ℝ) (bk : Buckets16 KeyTerm) : ℝ :=
  evalKeyList Xval bk.b0  + evalKeyList Xval bk.b1  + evalKeyList Xval bk.b2  + evalKeyList Xval bk.b3  +
  evalKeyList Xval bk.b4  + evalKeyList Xval bk.b5  + evalKeyList Xval bk.b6  + evalKeyList Xval bk.b7  +
  evalKeyList Xval bk.b8  + evalKeyList Xval bk.b9  + evalKeyList Xval bk.b10 + evalKeyList Xval bk.b11 +
  evalKeyList Xval bk.b12 + evalKeyList Xval bk.b13 + evalKeyList Xval bk.b14 + evalKeyList Xval bk.b15

lemma evalKeyList_split16 (Xval : ℕ → ℕ → ℕ → ℕ → ℝ) (shift : ℕ)
    (L : List KeyTerm) (bk : Buckets16 KeyTerm) :
    evalBuckets16 Xval (split16 shift L bk) = evalKeyList Xval L + evalBuckets16 Xval bk := by
  induction L generalizing bk with
  | nil => simp [split16, evalKeyList_nil]
  | cons x xs ih =>
    unfold split16
    rw [ih, evalKeyList_cons]
    have hstep : ∀ d : ℕ,
        evalBuckets16 Xval (match d with
          | 0  => { bk with b0  := x :: bk.b0 }
          | 1  => { bk with b1  := x :: bk.b1 }
          | 2  => { bk with b2  := x :: bk.b2 }
          | 3  => { bk with b3  := x :: bk.b3 }
          | 4  => { bk with b4  := x :: bk.b4 }
          | 5  => { bk with b5  := x :: bk.b5 }
          | 6  => { bk with b6  := x :: bk.b6 }
          | 7  => { bk with b7  := x :: bk.b7 }
          | 8  => { bk with b8  := x :: bk.b8 }
          | 9  => { bk with b9  := x :: bk.b9 }
          | 10 => { bk with b10 := x :: bk.b10 }
          | 11 => { bk with b11 := x :: bk.b11 }
          | 12 => { bk with b12 := x :: bk.b12 }
          | 13 => { bk with b13 := x :: bk.b13 }
          | 14 => { bk with b14 := x :: bk.b14 }
          | _  => { bk with b15 := x :: bk.b15 }) =
        (x.2.2 : ℝ) * evalPat Xval x.2.1 + evalBuckets16 Xval bk := by
      intro d
      match d with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | _ + 15 =>
        simp only [evalBuckets16, evalKeyList_cons]; ring
    rw [hstep ((x.1 >>> shift) &&& 15)]; ring

lemma evalKeyList_sumSameLeaf (Xval : ℕ → ℕ → ℕ → ℕ → ℝ) (k pat : ℕ)
    (L : List KeyTerm) (acc tot : ℤ) (h : sumSameLeaf k pat L acc = some tot) :
    evalKeyList Xval L + (acc : ℝ) * evalPat Xval pat = (tot : ℝ) * evalPat Xval pat := by
  induction L generalizing acc with
  | nil => simp [sumSameLeaf] at h; subst h; simp [evalKeyList_nil]
  | cons hd tl ih =>
    rcases hd with ⟨ki, pi, ci⟩
    unfold sumSameLeaf at h
    split_ifs at h with hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨_, rfl⟩
    rw [evalKeyList_cons]
    have := ih (acc + ci) h
    push_cast at this; linarith

lemma evalKeyList_collapseLeaf (Xval : ℕ → ℕ → ℕ → ℕ → ℝ) (k : ℕ)
    (L tail res : List KeyTerm) (h : collapseLeaf k L tail = some res) :
    evalKeyList Xval L + evalKeyList Xval tail = evalKeyList Xval res := by
  unfold collapseLeaf at h
  cases L with
  | nil => simp at h; subst h; simp [evalKeyList_nil]
  | cons hd tl =>
    rcases hd with ⟨k0, p0, c0⟩
    simp only at h
    split_ifs at h with hc
    cases hs : sumSameLeaf k p0 tl c0 with
    | none => simp [hs] at h
    | some tot =>
      simp only [hs] at h
      have hsum := evalKeyList_sumSameLeaf Xval k p0 tl c0 tot hs
      split_ifs at h with h0
      · simp only [Option.some.injEq] at h; subst h
        simp only [beq_iff_eq] at h0; subst h0
        rw [evalKeyList_cons]; simp at hsum; linarith
      · simp only [Option.some.injEq] at h; subst h
        rw [evalKeyList_cons, evalKeyList_cons]; linarith

lemma evalKeyList_collapseBuckets16 (Xval : ℕ → ℕ → ℕ → ℕ → ℝ) (base step : ℕ)
    (f : ℕ → List KeyTerm → List KeyTerm → Option (List KeyTerm))
    (hf : ∀ k L t r, f k L t = some r → evalKeyList Xval L + evalKeyList Xval t = evalKeyList Xval r)
    (bk : Buckets16 KeyTerm) (tail res : List KeyTerm)
    (h : collapseBuckets16 base step f bk tail = some res) :
    evalBuckets16 Xval bk + evalKeyList Xval tail = evalKeyList Xval res := by
  unfold collapseBuckets16 at h
  have hbind : ∀ (g : List KeyTerm → Option (List KeyTerm)) (o : Option (List KeyTerm)) (r : List KeyTerm),
      bindOpt g o = some r → ∃ mid, o = some mid ∧ g mid = some r := by
    intro g o r ho; cases o with | none => simp [bindOpt] at ho | some m => exact ⟨m, rfl, ho⟩
  rcases hbind _ _ _ h with ⟨m1, hm1, hg0⟩
  rcases hbind _ _ _ hm1 with ⟨m2, hm2, hg1⟩
  rcases hbind _ _ _ hm2 with ⟨m3, hm3, hg2⟩
  rcases hbind _ _ _ hm3 with ⟨m4, hm4, hg3⟩
  rcases hbind _ _ _ hm4 with ⟨m5, hm5, hg4⟩
  rcases hbind _ _ _ hm5 with ⟨m6, hm6, hg5⟩
  rcases hbind _ _ _ hm6 with ⟨m7, hm7, hg6⟩
  rcases hbind _ _ _ hm7 with ⟨m8, hm8, hg7⟩
  rcases hbind _ _ _ hm8 with ⟨m9, hm9, hg8⟩
  rcases hbind _ _ _ hm9 with ⟨m10, hm10, hg9⟩
  rcases hbind _ _ _ hm10 with ⟨m11, hm11, hg10⟩
  rcases hbind _ _ _ hm11 with ⟨m12, hm12, hg11⟩
  rcases hbind _ _ _ hm12 with ⟨m13, hm13, hg12⟩
  rcases hbind _ _ _ hm13 with ⟨m14, hm14, hg13⟩
  rcases hbind _ _ _ hm14 with ⟨m15, hm15, hg14⟩
  have e0  := hf _ _ _ _ hg0
  have e1  := hf _ _ _ _ hg1
  have e2  := hf _ _ _ _ hg2
  have e3  := hf _ _ _ _ hg3
  have e4  := hf _ _ _ _ hg4
  have e5  := hf _ _ _ _ hg5
  have e6  := hf _ _ _ _ hg6
  have e7  := hf _ _ _ _ hg7
  have e8  := hf _ _ _ _ hg8
  have e9  := hf _ _ _ _ hg9
  have e10 := hf _ _ _ _ hg10
  have e11 := hf _ _ _ _ hg11
  have e12 := hf _ _ _ _ hg12
  have e13 := hf _ _ _ _ hg13
  have e14 := hf _ _ _ _ hg14
  have e15 := hf _ _ _ _ hm15
  unfold evalBuckets16
  linarith

lemma evalKeyList_radixGroup (Xval : ℕ → ℕ → ℕ → ℕ → ℝ) (L out : List KeyTerm)
    (h : radixGroup L = some out) :
    evalKeyList Xval L = evalKeyList Xval out := by
  have hemp : evalBuckets16 Xval {} = 0 := by simp [evalBuckets16, evalKeyList_nil]
  have h0 : ∀ base L t r, radixLevel0 base L t = some r → evalKeyList Xval L + evalKeyList Xval t = evalKeyList Xval r := by
    intro base L t r hr
    unfold radixLevel0 at hr
    cases L with
    | nil => simp at hr; subst hr; simp [evalKeyList_nil]
    | cons x xs =>
      have hc := evalKeyList_collapseBuckets16 Xval base 1 collapseLeaf
        (evalKeyList_collapseLeaf Xval) _ t r hr
      have hs := evalKeyList_split16 Xval 0 (x :: xs) {}
      rw [hemp, add_zero] at hs
      linarith
  have h1 : ∀ base L t r, radixLevel1 base L t = some r → evalKeyList Xval L + evalKeyList Xval t = evalKeyList Xval r := by
    intro base L t r hr
    unfold radixLevel1 at hr
    cases L with
    | nil => simp at hr; subst hr; simp [evalKeyList_nil]
    | cons x xs =>
      have hc := evalKeyList_collapseBuckets16 Xval base 16 radixLevel0 h0 _ t r hr
      have hs := evalKeyList_split16 Xval 4 (x :: xs) {}
      rw [hemp, add_zero] at hs
      linarith
  unfold radixGroup at h
  have hc := evalKeyList_collapseBuckets16 Xval 0 256 radixLevel1 h1 _ [] out h
  have hs := evalKeyList_split16 Xval 8 L {}
  rw [hemp, add_zero] at hs
  rw [evalKeyList_nil, add_zero] at hc
  linarith

lemma evalKeyList_mergeSorted (Xval : ℕ → ℕ → ℕ → ℕ → ℝ) (xs ys res : List KeyTerm)
    (h : mergeSorted xs ys = some res) :
    evalKeyList Xval xs + evalKeyList Xval ys = evalKeyList Xval res := by
  induction xs generalizing ys res with
  | nil => simp [mergeSorted] at h; subst h; simp [evalKeyList_nil]
  | cons x xs ihx =>
    induction ys generalizing res with
    | nil => simp [mergeSorted] at h; subst h; simp [evalKeyList_nil]
    | cons y ys ihy =>
      rcases x with ⟨k1, p1, c1⟩
      rcases y with ⟨k2, p2, c2⟩
      unfold mergeSorted at h
      split_ifs at h with h1 h2 h3
      · cases hm : mergeSorted xs ((k2, p2, c2) :: ys) with
        | none => simp [hm] at h
        | some rest =>
          simp only [hm, Option.some.injEq] at h; subst h
          have := ihx ((k2, p2, c2) :: ys) rest hm
          rw [evalKeyList_cons (x := (k1, p1, c1)), evalKeyList_cons (x := (k1, p1, c1))]; linarith
      · cases hm : mergeSorted ((k1, p1, c1) :: xs) ys with
        | none => simp [hm] at h
        | some rest =>
          simp only [hm, Option.some.injEq] at h; subst h
          have := ihy rest hm
          rw [evalKeyList_cons (x := (k2, p2, c2)), evalKeyList_cons (x := (k2, p2, c2))]; linarith
      · simp only [beq_iff_eq] at h3; subst h3
        cases hm : mergeSorted xs ys with
        | none => simp [hm] at h
        | some rest =>
          simp only [hm] at h
          have := ihx ys rest hm
          split_ifs at h with h0
          · simp only [Option.some.injEq] at h; subst h
            simp only [beq_iff_eq] at h0
            have h0r : (c1 : ℝ) + (c2 : ℝ) = 0 := by exact_mod_cast h0
            rw [evalKeyList_cons, evalKeyList_cons]
            have : (c1 : ℝ) * evalPat Xval p1 + (c2 : ℝ) * evalPat Xval p1 = 0 := by
              rw [← add_mul, h0r, zero_mul]
            linarith
          · simp only [Option.some.injEq] at h; subst h
            rw [evalKeyList_cons, evalKeyList_cons, evalKeyList_cons]
            push_cast; linarith

lemma evalKeyList_mergeAll (Xval : ℕ → ℕ → ℕ → ℕ → ℝ) (Ls : List (List KeyTerm)) (res : List KeyTerm)
    (h : mergeAll Ls = some res) :
    (Ls.map (evalKeyList Xval)).sum = evalKeyList Xval res := by
  induction Ls generalizing res with
  | nil => simp [mergeAll] at h; subst h; rfl
  | cons L Ls ih =>
    unfold mergeAll at h
    cases hm : mergeAll Ls with
    | none => simp [hm] at h
    | some acc =>
      simp only [hm] at h
      rw [List.map_cons, List.sum_cons, ih acc hm, evalKeyList_mergeSorted Xval L acc res h]

lemma evalKeyList_ge_neg_totalLoss {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hreg : ∀ v : V, G.degree v ≤ Δ) {Q : Finset (Sym2 V)} (hQ : Q ⊆ G.edgeFinset)
    {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) (hsupp : ∀ e, e ∉ Q → w e = 0)
    (hZ : 0 < ∑ e ∈ Q, (w e) ^ 2)
    (L : List KeyTerm) (hval : allValidKeyList L = true) :
    -(totalLoss L : ℝ) ≤ evalKeyList (X G Δ w (∑ e ∈ Q, (w e) ^ 2)) L := by
  induction L with
  | nil => simp [totalLoss, evalKeyList_nil]
  | cons hd tl ih =>
    rcases hd with ⟨k, p, c⟩
    simp only [allValidKeyList, Bool.and_eq_true] at hval
    have h0 : 0 ≤ evalPat (X G Δ w (∑ e ∈ Q, (w e) ^ 2)) p := X_nonneg hZ hw _ _ _ _
    have h1 : evalPat (X G Δ w (∑ e ∈ Q, (w e) ^ 2)) p ≤ 1 := X_le_one hΔ hreg hQ hw hsupp hZ hval.1
    have htl := ih hval.2
    simp only [totalLoss, evalKeyList_cons, Int.cast_add]
    split_ifs with hneg
    · have hcr : (c : ℝ) < 0 := by exact_mod_cast hneg
      have hterm : (c : ℝ) ≤ (c : ℝ) * evalPat (X G Δ w (∑ e ∈ Q, (w e) ^ 2)) p := by nlinarith
      push_cast; linarith
    · have hcr : 0 ≤ (c : ℝ) := by exact_mod_cast (not_lt.mp hneg)
      have hterm : 0 ≤ (c : ℝ) * evalPat (X G Δ w (∑ e ∈ Q, (w e) ^ 2)) p := mul_nonneg hcr h0
      push_cast; linarith

/-! ### Top-Level Soundness Theorems for Parallel Shards + Combiner -/

theorem sound_checkShard {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hreg : ∀ v : V, G.degree v = Δ) {Q : Finset (Sym2 V)} (hQ : IsStrongClique G Q)
    {w : Sym2 V → ℝ} (hsupp : ∀ e, e ∉ Q → w e = 0) {Z : ℝ} (hZ : 0 < Z)
    {sh : MarkedShard} {witsPacked : List (ℕ × ℕ)} {out : List KeyTerm}
    (hchk : checkShard sh witsPacked out = true) :
    evalKeyList (X G Δ w Z) out ≤ 0 := by
  unfold checkShard at hchk
  cases h1 : emitShard sh with
  | none => simp [h1] at hchk
  | some raw =>
    simp only [h1] at hchk
    cases h2 : routeRaw raw (unpackWits witsPacked) [] with
    | none => simp [h2] at hchk
    | some routed =>
      simp only [h2] at hchk
      cases h3 : radixGroup routed with
      | none => simp [h3] at hchk
      | some grouped =>
        simp only [h3, beq_iff_eq] at hchk
        subst hchk
        have e1 := evalRaw_emitShard (w := w) hΔ hreg hZ sh raw h1
        have e2 := evalRaw_routeRaw (Δ := Δ) (Z := Z) hQ hsupp raw (unpackWits witsPacked) [] routed h2
        have e3 := evalKeyList_radixGroup (X G Δ w Z) routed grouped h3
        simp only [evalKeyList_nil, add_zero] at e2
        linarith

theorem sound_checkObjShard {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hreg : ∀ v : V, G.degree v = Δ) {Q : Finset (Sym2 V)} (hQ : IsStrongClique G Q)
    {w : Sym2 V → ℝ} (hsupp : ∀ e, e ∉ Q → w e = 0) (hZ : 0 < ∑ e ∈ Q, (w e) ^ 2)
    {lamScaled : ℤ} {witsPacked : List (ℕ × ℕ)} {out : List KeyTerm}
    (hchk : checkObjShard lamScaled witsPacked out = true) :
    let Z : ℝ := ∑ e ∈ Q, (w e) ^ 2
    let W : ℝ := ∑ e ∈ Q, w e
    let η : ℝ := (∑ e ∈ Q, ∑ f ∈ Q, (C_ef G e f : ℝ) * w e * w f) / (2 * (Δ : ℝ) ^ 3 * Z)
    evalKeyList (X G Δ w Z) out =
      (scaleBig : ℝ) * (2 * ((∑ e ∈ Q, gamma G Δ e * (w e) ^ 2 - W ^ 2) / ((Δ : ℝ) ^ 2 * Z))) +
      (lamScaled : ℝ) * η := by
  intro Z W η
  unfold checkObjShard at hchk
  cases h2 : routeRaw (emitObj lamScaled) (unpackWits witsPacked) [] with
  | none => simp [h2] at hchk
  | some routed =>
    simp only [h2] at hchk
    cases h3 : radixGroup routed with
    | none => simp [h3] at hchk
    | some grouped =>
      simp only [h3, beq_iff_eq] at hchk
      subst hchk
      have e1 := evalRaw_emitObj hΔ hreg hQ hsupp hZ lamScaled
      have e2 := evalRaw_routeRaw (Δ := Δ) (Z := Z) hQ hsupp (emitObj lamScaled) (unpackWits witsPacked) [] routed h2
      have e3 := evalKeyList_radixGroup (X G Δ w Z) routed grouped h3
      simp only [evalKeyList_nil, add_zero] at e2
      linarith

theorem sound_checkCombine {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hreg : ∀ v : V, G.degree v = Δ) {Q : Finset (Sym2 V)} (hQ : IsStrongClique G Q)
    {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) (hsupp : ∀ e, e ∉ Q → w e = 0)
    (hZ : 0 < ∑ e ∈ Q, (w e) ^ 2)
    {objOut : List KeyTerm} {shardOuts : List (List KeyTerm)} {lamScaled lossBound : ℤ}
    (hobj : let Z : ℝ := ∑ e ∈ Q, (w e) ^ 2
            let W : ℝ := ∑ e ∈ Q, w e
            let η : ℝ := (∑ e ∈ Q, ∑ f ∈ Q, (C_ef G e f : ℝ) * w e * w f) / (2 * (Δ : ℝ) ^ 3 * Z)
            evalKeyList (X G Δ w Z) objOut =
              (scaleBig : ℝ) * (2 * ((∑ e ∈ Q, gamma G Δ e * (w e) ^ 2 - W ^ 2) / ((Δ : ℝ) ^ 2 * Z))) +
              (lamScaled : ℝ) * η)
    (hshards : ∀ out ∈ shardOuts, evalKeyList (X G Δ w (∑ e ∈ Q, (w e) ^ 2)) out ≤ 0)
    (hcomb : checkCombine (objOut :: shardOuts) lossBound = true) :
    let Z : ℝ := ∑ e ∈ Q, (w e) ^ 2
    let W : ℝ := ∑ e ∈ Q, w e
    let η : ℝ := (∑ e ∈ Q, ∑ f ∈ Q, (C_ef G e f : ℝ) * w e * w f) / (2 * (Δ : ℝ) ^ 3 * Z)
    (-(lossBound : ℝ)) ≤
      (scaleBig : ℝ) * (2 * ((∑ e ∈ Q, gamma G Δ e * (w e) ^ 2 - W ^ 2) / ((Δ : ℝ) ^ 2 * Z))) +
      (lamScaled : ℝ) * η := by
  intro Z W η
  unfold checkCombine at hcomb
  cases hm : mergeAll (objOut :: shardOuts) with
  | none => simp [hm] at hcomb
  | some final =>
    simp only [hm, Bool.and_eq_true, decide_eq_true_eq] at hcomb
    rcases hcomb with ⟨hval, hle⟩
    have hm_eval := evalKeyList_mergeAll (X G Δ w Z) (objOut :: shardOuts) final hm
    have hlow := evalKeyList_ge_neg_totalLoss hΔ (fun v => le_of_eq (hreg v)) hQ.1 hw hsupp hZ final hval
    have hsh_nonpos : (shardOuts.map (evalKeyList (X G Δ w Z))).sum ≤ 0 := by
      have hle0 : ∀ x ∈ shardOuts.map (evalKeyList (X G Δ w Z)), x ≤ 0 := by
        intro x hx; rcases List.mem_map.mp hx with ⟨out, hout, rfl⟩; exact hshards out hout
      clear hm hm_eval hshards
      induction shardOuts with
      | nil => simp
      | cons s ss ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 : evalKeyList (X G Δ w Z) s ≤ 0 := hle0 _ List.mem_cons_self
        have h2 : (ss.map (evalKeyList (X G Δ w Z))).sum ≤ 0 :=
          ih (fun x hx => hle0 x (List.mem_cons_of_mem _ hx))
        linarith
    have hbound_r : (totalLoss final : ℝ) ≤ (lossBound : ℝ) := by exact_mod_cast hle
    simp only [List.map_cons, List.sum_cons] at hm_eval
    linarith

end Soundness

end ErdosNesetril

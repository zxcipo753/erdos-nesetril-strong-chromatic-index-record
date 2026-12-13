module

public import ErdosNesetril.InducedC5Engine
import Mathlib.Tactic

@[expose] public section

/-!
# Fuel-Driven Structural Combiner for Induced-`C₅` Shards

Uses pure structural recursion on `fuel : ℕ` (`Nat.rec`, zero `WellFounded.fix`)
so `decide +kernel` reduces `checkCombineStruct` directly in the Lean 4 kernel
(and `nanoda_bin` / `leanchecker-paranoid`) in milliseconds.
-/

namespace ErdosNesetril

/-- Purely structural (`Nat.rec`) merge of two key-sorted `List KeyTerm`s. -/
def mergeSortedFuel : ℕ → List KeyTerm → List KeyTerm → Option (List KeyTerm)
  | 0, _, _ => none
  | _ + 1, [], ys => some ys
  | _ + 1, xs, [] => some xs
  | fuel + 1, (k1, p1, c1) :: xs, (k2, p2, c2) :: ys =>
    if k1 < k2 then
      match mergeSortedFuel fuel xs ((k2, p2, c2) :: ys) with
      | none => none
      | some rest => some ((k1, p1, c1) :: rest)
    else if k2 < k1 then
      match mergeSortedFuel fuel ((k1, p1, c1) :: xs) ys with
      | none => none
      | some rest => some ((k2, p2, c2) :: rest)
    else if p1 == p2 then
      match mergeSortedFuel fuel xs ys with
      | none => none
      | some rest =>
        let c := c1 + c2
        if c == 0 then some rest else some ((k1, p1, c) :: rest)
    else none

def mergeSortedStruct (xs ys : List KeyTerm) : Option (List KeyTerm) :=
  mergeSortedFuel (xs.length + ys.length + 1) xs ys

def mergeAllStruct : List (List KeyTerm) → Option (List KeyTerm)
  | [] => some []
  | L :: Ls =>
    match mergeAllStruct Ls with
    | none => none
    | some acc => mergeSortedStruct L acc

def checkCombineStruct (outs : List (List KeyTerm)) (lossBound : ℤ) : Bool :=
  match mergeAllStruct outs with
  | none => false
  | some final => allValidKeyList final && decide (totalLoss final ≤ lossBound)

lemma evalKeyList_mergeSortedFuel (Xval : ℕ → ℕ → ℕ → ℕ → ℝ) (fuel : ℕ) :
    ∀ (xs ys res : List KeyTerm),
      mergeSortedFuel fuel xs ys = some res →
      evalKeyList Xval xs + evalKeyList Xval ys = evalKeyList Xval res := by
  induction fuel with
  | zero => intro xs ys res h; simp [mergeSortedFuel] at h
  | succ fuel ih =>
    intro xs ys res h
    cases xs with
    | nil =>
      simp only [mergeSortedFuel, Option.some.injEq] at h
      subst h; simp [evalKeyList_nil]
    | cons x xs =>
      cases ys with
      | nil =>
        simp only [mergeSortedFuel, Option.some.injEq] at h
        subst h; simp [evalKeyList_nil]
      | cons y ys =>
        rcases x with ⟨k1, p1, c1⟩
        rcases y with ⟨k2, p2, c2⟩
        unfold mergeSortedFuel at h
        split_ifs at h with h1 h2 h3
        · cases hm : mergeSortedFuel fuel xs ((k2, p2, c2) :: ys) with
          | none => simp [hm] at h
          | some rest =>
            simp only [hm, Option.some.injEq] at h; subst h
            have := ih xs ((k2, p2, c2) :: ys) rest hm
            rw [evalKeyList_cons (x := (k1, p1, c1)), evalKeyList_cons (x := (k1, p1, c1))]
            linarith
        · cases hm : mergeSortedFuel fuel ((k1, p1, c1) :: xs) ys with
          | none => simp [hm] at h
          | some rest =>
            simp only [hm, Option.some.injEq] at h; subst h
            have := ih ((k1, p1, c1) :: xs) ys rest hm
            rw [evalKeyList_cons (x := (k2, p2, c2)), evalKeyList_cons (x := (k2, p2, c2))]
            linarith
        · simp only [beq_iff_eq] at h3; subst h3
          cases hm : mergeSortedFuel fuel xs ys with
          | none => simp [hm] at h
          | some rest =>
            simp only [hm] at h
            have := ih xs ys rest hm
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

lemma evalKeyList_mergeSortedStruct (Xval : ℕ → ℕ → ℕ → ℕ → ℝ) (xs ys res : List KeyTerm)
    (h : mergeSortedStruct xs ys = some res) :
    evalKeyList Xval xs + evalKeyList Xval ys = evalKeyList Xval res :=
  evalKeyList_mergeSortedFuel Xval (xs.length + ys.length + 1) xs ys res h

lemma evalKeyList_mergeAllStruct (Xval : ℕ → ℕ → ℕ → ℕ → ℝ) (Ls : List (List KeyTerm)) (res : List KeyTerm)
    (h : mergeAllStruct Ls = some res) :
    (Ls.map (evalKeyList Xval)).sum = evalKeyList Xval res := by
  induction Ls generalizing res with
  | nil => simp [mergeAllStruct] at h; subst h; rfl
  | cons L Ls ih =>
    unfold mergeAllStruct at h
    cases hm : mergeAllStruct Ls with
    | none => simp [hm] at h
    | some acc =>
      simp only [hm] at h
      rw [List.map_cons, List.sum_cons, ih acc hm]
      exact evalKeyList_mergeSortedStruct Xval L acc res h

theorem sound_checkCombineStruct {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hreg : ∀ v : V, G.degree v = Δ) {Q : Finset (Sym2 V)} (hQ : IsStrongClique G Q)
    {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) (hsupp : ∀ e, e ∉ Q → w e = 0)
    (hZ : 0 < ∑ e ∈ Q, (w e) ^ 2)
    {lamScaled lossBound : ℤ} {objOut : List KeyTerm} {shardOuts : List (List KeyTerm)}
    (hObj : evalKeyList (X G Δ w (∑ e ∈ Q, (w e) ^ 2)) objOut =
      (scaleBig : ℝ) * (2 * ((∑ e ∈ Q, gamma G Δ e * (w e) ^ 2 - (∑ e ∈ Q, w e) ^ 2) /
        ((Δ : ℝ) ^ 2 * (∑ e ∈ Q, (w e) ^ 2)))) +
      (lamScaled : ℝ) * ((∑ e ∈ Q, ∑ f ∈ Q, (C_ef G e f : ℝ) * w e * w f) /
        (2 * (Δ : ℝ) ^ 3 * (∑ e ∈ Q, (w e) ^ 2))))
    (hShards : ∀ out ∈ shardOuts, evalKeyList (X G Δ w (∑ e ∈ Q, (w e) ^ 2)) out ≤ 0)
    (hComb : checkCombineStruct (objOut :: shardOuts) lossBound = true) :
    let Z : ℝ := ∑ e ∈ Q, (w e) ^ 2
    let W : ℝ := ∑ e ∈ Q, w e
    let η : ℝ := (∑ e ∈ Q, ∑ f ∈ Q, (C_ef G e f : ℝ) * w e * w f) / (2 * (Δ : ℝ) ^ 3 * Z)
    (-(lossBound : ℝ)) ≤
      (scaleBig : ℝ) * (2 * ((∑ e ∈ Q, gamma G Δ e * (w e) ^ 2 - W ^ 2) / ((Δ : ℝ) ^ 2 * Z))) +
      (lamScaled : ℝ) * η := by
  intro Z W η
  unfold checkCombineStruct at hComb
  cases hm : mergeAllStruct (objOut :: shardOuts) with
  | none => simp [hm] at hComb
  | some final =>
    simp only [hm, Bool.and_eq_true, decide_eq_true_eq] at hComb
    have hsum := evalKeyList_mergeAllStruct (X G Δ w Z) (objOut :: shardOuts) final hm
    rw [List.map_cons, List.sum_cons] at hsum
    have hsh_le : (shardOuts.map (evalKeyList (X G Δ w Z))).sum ≤ 0 := by
      clear hsum hComb hm hObj
      induction shardOuts with
      | nil => simp
      | cons s ss ih =>
        rw [List.map_cons, List.sum_cons]
        have h1 : evalKeyList (X G Δ w Z) s ≤ 0 := hShards s List.mem_cons_self
        have h2 : (ss.map (evalKeyList (X G Δ w Z))).sum ≤ 0 :=
          ih (fun out hout => hShards out (List.mem_cons_of_mem s hout))
        linarith
    have hlow := evalKeyList_ge_neg_totalLoss hΔ (fun v => (hreg v).le) hQ.1 hw hsupp hZ final hComb.1
    have hbd : (totalLoss final : ℝ) ≤ (lossBound : ℝ) := by exact_mod_cast hComb.2
    linarith

end ErdosNesetril

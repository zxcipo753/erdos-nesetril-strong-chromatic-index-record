module

public import ErdosNesetril.InducedC5Combine
public import ErdosNesetril.InducedC5CertB_0
public import ErdosNesetril.InducedC5CertB_1
public import ErdosNesetril.InducedC5CertB_2
public import ErdosNesetril.InducedC5CertB_3
public import ErdosNesetril.InducedC5CertB_4
public import ErdosNesetril.InducedC5CertB_5
public import ErdosNesetril.InducedC5CertB_6
public import ErdosNesetril.InducedC5CertB_7

@[expose] public section

namespace ErdosNesetril

def objB_wits : List (ℕ × ℕ) := [
  (10, 12992580946131498574601620238983373846280949207463859546328581441555977289445516444729344), (10, 9511312599799568156044147090575496699478858860552856323302744319881057016683419140653063),
  (6, 9774537232049251625636895614059712057702704785162247)
]

def objB_out : List KeyTerm := [
  (0, 59, Int.ofNat 20000000000000000000000), (1, 20974477, Int.ofNat 56000000000000000000000), (2, 20971804, Int.negSucc 39999999999999999999999),
  (3, 20971836, Int.negSucc 39999999999999999999999), (4, 348, Int.ofNat 20000000000000000000000), (5, 364, Int.ofNat 20000000000000000000000),
  (6, 20971884, Int.negSucc 19999999999999999999999), (7, 380, Int.ofNat 40000000000000000000000), (8, 20971900, Int.negSucc 39999999999999999999999),
  (9, 508, Int.ofNat 10000000000000000000000), (10, 20972028, Int.negSucc 9999999999999999999999)
]

set_option maxRecDepth 100000 in
theorem objB_ok : checkObjShard 56000000000000000000000 objB_wits objB_out = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem combineB_ok : checkCombineStruct (objB_out :: [shardB_0_out, shardB_1_out, shardB_2_out, shardB_3_out, shardB_4_out, shardB_5_out, shardB_6_out, shardB_7_out]) 8968936360000000000000 = true := by
  decide +kernel

theorem induced_c5_bound_B {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hreg : ∀ v : V, G.degree v = Δ) {Q : Finset (Sym2 V)} (hQ : IsStrongClique G Q)
    {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) (hsupp : ∀ e, e ∉ Q → w e = 0)
    (hZ : 0 < ∑ e ∈ Q, (w e) ^ 2) :
    let Z : ℝ := ∑ e ∈ Q, (w e) ^ 2
    let W : ℝ := ∑ e ∈ Q, w e
    let η : ℝ := (∑ e ∈ Q, ∑ f ∈ Q, (C_ef G e f : ℝ) * w e * w f) / (2 * (Δ : ℝ) ^ 3 * Z)
    (-(8968936360000000000000 : ℝ)) ≤
      (scaleBig : ℝ) * (2 * ((∑ e ∈ Q, gamma G Δ e * (w e) ^ 2 - W ^ 2) / ((Δ : ℝ) ^ 2 * Z))) +
      (56000000000000000000000 : ℝ) * η := by
  refine sound_checkCombineStruct hΔ hreg hQ hw hsupp hZ
    (sound_checkObjShard hΔ hreg hQ hsupp hZ objB_ok)
    (fun out hout => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hout
      rcases hout with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact sound_checkShard hΔ hreg hQ hsupp hZ shardB_0_ok
      · exact sound_checkShard hΔ hreg hQ hsupp hZ shardB_1_ok
      · exact sound_checkShard hΔ hreg hQ hsupp hZ shardB_2_ok
      · exact sound_checkShard hΔ hreg hQ hsupp hZ shardB_3_ok
      · exact sound_checkShard hΔ hreg hQ hsupp hZ shardB_4_ok
      · exact sound_checkShard hΔ hreg hQ hsupp hZ shardB_5_ok
      · exact sound_checkShard hΔ hreg hQ hsupp hZ shardB_6_ok
      · exact sound_checkShard hΔ hreg hQ hsupp hZ shardB_7_ok
    ) combineB_ok

end ErdosNesetril

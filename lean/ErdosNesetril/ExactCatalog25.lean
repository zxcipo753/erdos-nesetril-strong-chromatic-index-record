module

public import ErdosNesetril.ExactCatalogEngine

@[expose] public section

namespace ErdosNesetril

/-! ### Order 2 (1 graph reps, 1 keys) -/
def perms2 : List ℕ := [1, 8]
lemma perms2_eq : perms2 = genPerms 2 := by decide +kernel
def cat2_r0_auts : List ℕ := [1, 8]
def cat2_r0_rks : List (ℕ × ℕ) := [(1, 2)]
def cat2_r0 : GraphRep := GraphRep.mk 2 1 (JoinMasks.mk 3295 2197 1099 2197 1099 0 2197 1099 0 0 2197 1099 0 0 0) cat2_r0_auts cat2_r0_rks
def reps2 : List GraphRep := [cat2_r0]
def repGTree2 : Tree16 ℕ :=
  .node
    (.node (.leaf 1) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
def graphMap2_s0_0 : Tree16 ℕ :=
  .node
    (.node (.leaf 0) (.leaf 262145) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
def graphMap2_s0 : Tree16 ℕ := .node graphMap2_s0_0 (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)
def graphMap2 : Tree16 ℕ := .node graphMap2_s0 (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)
set_option maxRecDepth 200000 in
lemma graphMap2_ok : checkGraphMapRange 2 repGTree2 1 graphMap2 2 0 = true := by decide +kernel
set_option maxRecDepth 200000 in
lemma reps2_r0_ok : checkGraphRep 2 perms2 graphMap2 0 cat2_r0 = true := by decide +kernel
lemma reps2_ok : checkGraphRepSlice 2 perms2 graphMap2 0 reps2 = true := by
  simp only [reps2, checkGraphRepSlice, reps2_r0_ok, Bool.and_true]
lemma repGTree2_ok : ∀ (i : ℕ) (hi : i < reps2.length), repGTree2.get2 0 i = (reps2.get ⟨i, hi⟩).gRep := by
  have h : (List.finRange reps2.length).all (fun i => repGTree2.get2 0 i.1 == (reps2.get i).gRep) = true := by decide +kernel
  intro i hi; exact beq_iff_eq.mp (List.all_eq_true.mp h ⟨i, hi⟩ (List.mem_finRange _))

/-! ### Order 3 (2 graph reps, 5 keys) -/
def perms3 : List ℕ := [10, 17, 66, 80, 129, 136]
lemma perms3_eq : perms3 = genPerms 3 := by decide +kernel
def cat3_r0_auts : List ℕ := [80, 136]
def cat3_r0_rks : List (ℕ × ℕ) := [(2, 1), (3, 2)]
def cat3_r0 : GraphRep := GraphRep.mk 3 3 (JoinMasks.mk 7679 7679 1099 6583 1099 1099 6583 1099 1099 0 6583 1099 1099 0 0) cat3_r0_auts cat3_r0_rks
def cat3_r1_auts : List ℕ := [10, 17, 66, 80, 129, 136]
def cat3_r1_rks : List (ℕ × ℕ) := [(4, 2), (6, 2), (7, 6)]
def cat3_r1 : GraphRep := GraphRep.mk 3 7 (JoinMasks.mk 7679 7679 7679 6583 5487 3295 6583 5487 3295 0 6583 5487 3295 0 0) cat3_r1_auts cat3_r1_rks
def reps3 : List GraphRep := [cat3_r0, cat3_r1]
def repGTree3 : Tree16 ℕ :=
  .node
    (.node (.leaf 3) (.leaf 7) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
def graphMap3_s0_0 : Tree16 ℕ :=
  .node
    (.node (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 262224) (.leaf 0) (.leaf 262210) (.leaf 262154) (.leaf 524298) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
def graphMap3_s0 : Tree16 ℕ := .node graphMap3_s0_0 (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)
def graphMap3 : Tree16 ℕ := .node graphMap3_s0 (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)
set_option maxRecDepth 200000 in
lemma graphMap3_ok : checkGraphMapRange 3 repGTree3 2 graphMap3 8 0 = true := by decide +kernel
set_option maxRecDepth 200000 in
lemma reps3_r0_ok : checkGraphRep 3 perms3 graphMap3 0 cat3_r0 = true := by decide +kernel
set_option maxRecDepth 200000 in
lemma reps3_r1_ok : checkGraphRep 3 perms3 graphMap3 1 cat3_r1 = true := by decide +kernel
lemma reps3_ok : checkGraphRepSlice 3 perms3 graphMap3 0 reps3 = true := by
  simp only [reps3, checkGraphRepSlice, Nat.reduceAdd, reps3_r0_ok, reps3_r1_ok, Bool.and_true]
lemma repGTree3_ok : ∀ (i : ℕ) (hi : i < reps3.length), repGTree3.get2 0 i = (reps3.get ⟨i, hi⟩).gRep := by
  have h : (List.finRange reps3.length).all (fun i => repGTree3.get2 0 i.1 == (reps3.get i).gRep) = true := by decide +kernel
  intro i hi; exact beq_iff_eq.mp (List.all_eq_true.mp h ⟨i, hi⟩ (List.mem_finRange _))

/-! ### Order 4 (6 graph reps, 47 keys) -/
def perms4 : List ℕ := [83, 90, 139, 153, 202, 209, 531, 538, 643, 664, 706, 720, 1035, 1049, 1091, 1112, 1217, 1224, 1546, 1553, 1602, 1616, 1665, 1672]
lemma perms4_eq : perms4 = genPerms 4 := by decide +kernel
def cat4_r0_auts : List ℕ := [664, 720, 1112, 1224, 1616, 1672]
def cat4_r0_rks : List (ℕ × ℕ) := [(8, 2), (10, 2), (11, 6)]
def cat4_r0 : GraphRep := GraphRep.mk 4 11 (JoinMasks.mk 16383 16383 1099 16383 1099 1099 15295 1099 1099 1099 15295 1099 1099 1099 0) cat4_r0_auts cat4_r0_rks
def cat4_r1_auts : List ℕ := [1217, 1672]
def cat4_r1_rks : List (ℕ × ℕ) := [(1, 2), (8, 1), (9, 1), (12, 2), (13, 2)]
def cat4_r1 : GraphRep := GraphRep.mk 4 13 (JoinMasks.mk 16383 10941 7679 12031 5487 3295 10941 5487 2197 1099 10941 5487 2197 1099 0) cat4_r1_auts cat4_r1_rks
def cat4_r2_auts : List ℕ := [1616, 1672]
def cat4_r2_rks : List (ℕ × ℕ) := [(2, 1), (3, 2), (4, 2), (6, 1), (7, 2), (8, 2), (10, 1), (11, 2), (12, 2), (14, 1), (15, 2)]
def cat4_r2 : GraphRep := GraphRep.mk 4 15 (JoinMasks.mk 16383 16383 7679 16383 5487 3295 15295 5487 3295 1099 15295 5487 3295 1099 0) cat4_r2_auts cat4_r2_rks
def cat4_r3_auts : List ℕ := [83, 90, 531, 538, 1217, 1224, 1665, 1672]
def cat4_r3_rks : List (ℕ × ℕ) := [(16, 2), (18, 4), (24, 2), (28, 2), (30, 8)]
def cat4_r3 : GraphRep := GraphRep.mk 4 30 (JoinMasks.mk 13118 16383 16383 16383 16383 3295 13118 13118 3295 3295 13118 13118 3295 3295 0) cat4_r3_auts cat4_r3_rks
def cat4_r4_auts : List ℕ := [1217, 1224, 1665, 1672]
def cat4_r4_rks : List (ℕ × ℕ) := [(1, 4), (16, 1), (17, 1), (18, 2), (19, 2), (20, 2), (21, 2), (24, 2), (25, 2), (28, 1), (29, 1), (30, 4), (31, 4)]
def cat4_r4 : GraphRep := GraphRep.mk 4 31 (JoinMasks.mk 16383 16383 16383 16383 16383 3295 15295 14207 3295 3295 15295 14207 3295 3295 0) cat4_r4_auts cat4_r4_rks
def cat4_r5_auts : List ℕ := [83, 90, 139, 153, 202, 209, 531, 538, 643, 664, 706, 720, 1035, 1049, 1091, 1112, 1217, 1224, 1546, 1553, 1602, 1616, 1665, 1672]
def cat4_r5_rks : List (ℕ × ℕ) := [(32, 4), (33, 8), (48, 2), (50, 2), (51, 8), (52, 6), (56, 6), (60, 2), (62, 4), (63, 24)]
def cat4_r5 : GraphRep := GraphRep.mk 4 63 (JoinMasks.mk 16383 16383 16383 16383 16383 16383 15295 14207 12031 7679 15295 14207 12031 7679 0) cat4_r5_auts cat4_r5_rks
def reps4 : List GraphRep := [cat4_r0, cat4_r1, cat4_r2, cat4_r3, cat4_r4, cat4_r5]
def repGTree4 : Tree16 ℕ :=
  .node
    (.node (.leaf 11) (.leaf 13) (.leaf 15) (.leaf 30) (.leaf 31) (.leaf 63) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
def graphMap4_s0_0 : Tree16 ℕ :=
  .node
    (.node (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 262808) (.leaf 0) (.leaf 525505) (.leaf 525337) (.leaf 788048))
    (.node (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 525512) (.leaf 0) (.leaf 262787) (.leaf 525323) (.leaf 788034) (.leaf 0) (.leaf 0) (.leaf 524441) (.leaf 787152) (.leaf 524427) (.leaf 787138) (.leaf 1048659) (.leaf 1311937))
    (.node (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 525400) (.leaf 0) (.leaf 525379) (.leaf 262675) (.leaf 787978) (.leaf 0) (.leaf 524952) (.leaf 0) (.leaf 787096) (.leaf 524371) (.leaf 1048715) (.leaf 786970) (.leaf 1311769))
    (.node (.leaf 0) (.leaf 524931) (.leaf 524819) (.leaf 1049611) (.leaf 0) (.leaf 787075) (.leaf 786963) (.leaf 1311755) (.leaf 262227) (.leaf 786634) (.leaf 786522) (.leaf 1310873) (.leaf 786515) (.leaf 1310859) (.leaf 1310803) (.leaf 1572947))
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
def graphMap4_s0 : Tree16 ℕ := .node graphMap4_s0_0 (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)
def graphMap4 : Tree16 ℕ := .node graphMap4_s0 (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)
set_option maxRecDepth 200000 in
lemma graphMap4_ok : checkGraphMapRange 4 repGTree4 6 graphMap4 64 0 = true := by decide +kernel
set_option maxRecDepth 200000 in
lemma reps4_r0_ok : checkGraphRep 4 perms4 graphMap4 0 cat4_r0 = true := by decide +kernel
set_option maxRecDepth 200000 in
lemma reps4_r1_ok : checkGraphRep 4 perms4 graphMap4 1 cat4_r1 = true := by decide +kernel
set_option maxRecDepth 200000 in
lemma reps4_r2_ok : checkGraphRep 4 perms4 graphMap4 2 cat4_r2 = true := by decide +kernel
set_option maxRecDepth 200000 in
lemma reps4_r3_ok : checkGraphRep 4 perms4 graphMap4 3 cat4_r3 = true := by decide +kernel
set_option maxRecDepth 200000 in
lemma reps4_r4_ok : checkGraphRep 4 perms4 graphMap4 4 cat4_r4 = true := by decide +kernel
set_option maxRecDepth 200000 in
lemma reps4_r5_ok : checkGraphRep 4 perms4 graphMap4 5 cat4_r5 = true := by decide +kernel
lemma reps4_ok : checkGraphRepSlice 4 perms4 graphMap4 0 reps4 = true := by
  simp only [reps4, checkGraphRepSlice, Nat.reduceAdd, reps4_r0_ok, reps4_r1_ok, reps4_r2_ok, reps4_r3_ok, reps4_r4_ok, reps4_r5_ok, Bool.and_true]
lemma repGTree4_ok : ∀ (i : ℕ) (hi : i < reps4.length), repGTree4.get2 0 i = (reps4.get ⟨i, hi⟩).gRep := by
  have h : (List.finRange reps4.length).all (fun i => repGTree4.get2 0 i.1 == (reps4.get i).gRep) = true := by decide +kernel
  intro i hi; exact beq_iff_eq.mp (List.all_eq_true.mp h ⟨i, hi⟩ (List.mem_finRange _))

/-! ### Order 5 (21 graph reps, 676 keys) -/
def perms5_c0 : List ℕ := [668, 675, 724, 738, 787, 794, 1116, 1123, 1228, 1249, 1291, 1305, 1620, 1634, 1676, 1697, 1802, 1809, 2131, 2138, 2187, 2201, 2250, 2257, 4252, 4259, 4308, 4322, 4371, 4378, 5148, 5155, 5316, 5344, 5379, 5400, 5652, 5666, 5764, 5792, 5890, 5904, 6163, 6170, 6275, 6296, 6338, 6352, 8284, 8291, 8396, 8417, 8459, 8473, 8732, 8739, 8900, 8928, 8963, 8984]
def perms5_c1 : List ℕ := [9740, 9761, 9796, 9824, 9985, 9992, 10251, 10265, 10307, 10328, 10433, 10440, 12372, 12386, 12428, 12449, 12554, 12561, 12820, 12834, 12932, 12960, 13058, 13072, 13324, 13345, 13380, 13408, 13569, 13576, 14346, 14353, 14402, 14416, 14465, 14472, 16467, 16474, 16523, 16537, 16586, 16593, 16915, 16922, 17027, 17048, 17090, 17104, 17419, 17433, 17475, 17496, 17601, 17608, 17930, 17937, 17986, 18000, 18049, 18056]
def perms5 : List ℕ := perms5_c0 ++ perms5_c1
lemma perms5_eq : perms5 = genPerms 5 := by decide +kernel
def cat5_r0_auts : List ℕ := [5344, 5400, 5792, 5904, 6296, 6352, 8928, 8984, 9824, 9992, 10328, 10440, 12960, 13072, 13408, 13576, 14416, 14472, 17048, 17104, 17496, 17608, 18000, 18056]
def cat5_r0_rks : List (ℕ × ℕ) := [(64, 6), (72, 4), (74, 6), (75, 24)]
def cat5_r0 : GraphRep := GraphRep.mk 5 75 (JoinMasks.mk 32767 32767 1099 32767 1099 1099 32767 1099 1099 1099 31743 1099 1099 1099 1099) cat5_r0_auts cat5_r0_rks
def cat5_r1_auts : List ℕ := [14472, 18056]
def cat5_r1_rks : List (ℕ × ℕ) := [(1, 2), (4, 2), (5, 2), (64, 1), (65, 1), (68, 1), (69, 1), (72, 2), (73, 2), (76, 2), (77, 2)]
def cat5_r1 : GraphRep := GraphRep.mk 5 77 (JoinMasks.mk 32767 27645 7679 28671 5487 3295 28671 5487 3295 1099 27645 5487 2197 1099 1099) cat5_r1_auts cat5_r1_rks
def cat5_r2_auts : List ℕ := [14416, 14472, 18000, 18056]
def cat5_r2_rks : List (ℕ × ℕ) := [(2, 2), (3, 4), (4, 4), (6, 2), (7, 4), (64, 2), (66, 1), (67, 2), (68, 2), (70, 1), (71, 2), (72, 4), (74, 2), (75, 4), (76, 4), (78, 2), (79, 4)]
def cat5_r2 : GraphRep := GraphRep.mk 5 79 (JoinMasks.mk 32767 32767 7679 32767 5487 3295 32767 5487 3295 1099 31743 5487 3295 1099 1099) cat5_r2_auts cat5_r2_rks
def cat5_r3_auts : List ℕ := [14465, 18056]
def cat5_r3_rks : List (ℕ × ℕ) := [(4, 1), (6, 2), (64, 1), (66, 1), (68, 1), (70, 1)]
def cat5_r3 : GraphRep := GraphRep.mk 5 86 (JoinMasks.mk 29694 24575 16383 23543 15295 3295 22511 14207 3295 3295 21478 13118 3295 2197 1099) cat5_r3_auts cat5_r3_rks
def cat5_r4_auts : List ℕ := [14465, 18056]
def cat5_r4_rks : List (ℕ × ℕ) := [(1, 2), (4, 1), (5, 1), (6, 2), (7, 2), (64, 1), (65, 1), (66, 1), (67, 1), (68, 1), (69, 1), (70, 1), (71, 1), (80, 2), (81, 2), (84, 1), (85, 1), (86, 2), (87, 2)]
def cat5_r4 : GraphRep := GraphRep.mk 5 87 (JoinMasks.mk 32767 24575 16383 23543 16383 3295 24575 14207 3295 3295 23543 14207 3295 2197 1099) cat5_r4_auts cat5_r4_rks
def cat5_r5_auts : List ℕ := [17608, 18056]
def cat5_r5_rks : List (ℕ × ℕ) := [(8, 1), (10, 2), (16, 1), (18, 1), (20, 2), (24, 1), (26, 1), (28, 1), (30, 2), (64, 2), (72, 1), (74, 2), (80, 1), (82, 1), (84, 2), (88, 1), (90, 1), (92, 1), (94, 2)]
def cat5_r5 : GraphRep := GraphRep.mk 5 94 (JoinMasks.mk 29694 32767 16383 32767 16383 3295 30719 14207 3295 3295 29694 13118 3295 3295 1099) cat5_r5_auts cat5_r5_rks
def cat5_r6_auts : List ℕ := [17608, 18056]
def cat5_r6_rks : List (ℕ × ℕ) := [(1, 2), (8, 1), (9, 1), (10, 2), (11, 2), (16, 1), (17, 1), (18, 1), (19, 1), (20, 2), (21, 2), (24, 1), (25, 1), (26, 1), (27, 1), (28, 1), (29, 1), (30, 2), (31, 2), (64, 2), (65, 2), (72, 1), (73, 1), (74, 2), (75, 2), (80, 1), (81, 1), (82, 1), (83, 1), (84, 2), (85, 2), (88, 1), (89, 1), (90, 1), (91, 1), (92, 1), (93, 1), (94, 2), (95, 2)]
def cat5_r6 : GraphRep := GraphRep.mk 5 95 (JoinMasks.mk 32767 32767 16383 32767 16383 3295 32767 14207 3295 3295 31743 14207 3295 3295 1099) cat5_r6_auts cat5_r6_rks
def cat5_r7_auts : List ℕ := [17608, 18056]
def cat5_r7_rks : List (ℕ × ℕ) := [(1, 2), (16, 1), (17, 1), (20, 2), (21, 2), (32, 2), (33, 2), (48, 1), (49, 1), (52, 2), (53, 2), (64, 2), (65, 2), (80, 1), (81, 1), (84, 2), (85, 2)]
def cat5_r7 : GraphRep := GraphRep.mk 5 117 (JoinMasks.mk 32767 27645 16383 23543 16383 15295 20447 14207 12031 7679 19413 14207 10941 6583 1099) cat5_r7_auts cat5_r7_rks
def cat5_r8_auts : List ℕ := [18000, 18056]
def cat5_r8_rks : List (ℕ × ℕ) := [(2, 1), (3, 2), (4, 2), (6, 1), (7, 2), (32, 1), (33, 1), (34, 1), (35, 1), (36, 1), (37, 1), (38, 1), (39, 1), (48, 2), (50, 1), (51, 2), (52, 2), (54, 1), (55, 2), (64, 2), (66, 1), (67, 2), (68, 2), (70, 1), (71, 2), (96, 1), (97, 1), (98, 1), (99, 1), (100, 1), (101, 1), (102, 1), (103, 1), (112, 2), (114, 1), (115, 2), (116, 2), (118, 1), (119, 2)]
def cat5_r8 : GraphRep := GraphRep.mk 5 119 (JoinMasks.mk 32767 32767 16383 23543 16383 16383 24575 14207 12031 7679 23543 14207 12031 6583 1099) cat5_r8_auts cat5_r8_rks
def cat5_r9_auts : List ℕ := [17048, 17104, 17496, 17608, 18000, 18056]
def cat5_r9_rks : List (ℕ × ℕ) := [(8, 2), (10, 2), (11, 6), (32, 2), (33, 2), (40, 1), (41, 1), (42, 2), (43, 2), (48, 2), (50, 1), (51, 2), (52, 6), (56, 2), (58, 1), (59, 2), (60, 2), (62, 2), (63, 6), (64, 6), (72, 2), (74, 2), (75, 6), (96, 2), (97, 2), (104, 1), (105, 1), (106, 2), (107, 2), (112, 2), (114, 1), (115, 2), (116, 6), (120, 2), (122, 1), (123, 2), (124, 2), (126, 2), (127, 6)]
def cat5_r9 : GraphRep := GraphRep.mk 5 127 (JoinMasks.mk 32767 32767 16383 32767 16383 16383 32767 14207 12031 7679 31743 14207 12031 7679 1099) cat5_r9_auts cat5_r9_rks
def cat5_r10_auts : List ℕ := [9985, 9992, 10433, 10440, 13569, 13576, 14465, 14472, 17601, 17608, 18049, 18056]
def cat5_r10_rks : List (ℕ × ℕ) := [(128, 2), (136, 2), (144, 2), (146, 2), (148, 6), (192, 4), (208, 1), (210, 2), (212, 2), (216, 4), (220, 2), (222, 12)]
def cat5_r10 : GraphRep := GraphRep.mk 5 222 (JoinMasks.mk 29694 32767 32767 32767 32767 3295 32767 32767 3295 3295 29694 29694 3295 3295 3295) cat5_r10_auts cat5_r10_rks
def cat5_r11_auts : List ℕ := [9985, 9992, 10433, 10440, 13569, 13576, 14465, 14472, 17601, 17608, 18049, 18056]
def cat5_r11_rks : List (ℕ × ℕ) := [(1, 12), (128, 2), (129, 2), (136, 2), (137, 2), (144, 2), (145, 2), (146, 2), (147, 2), (148, 6), (149, 6), (192, 4), (193, 4), (208, 1), (209, 1), (210, 2), (211, 2), (212, 2), (213, 2), (216, 4), (217, 4), (220, 2), (221, 2), (222, 12), (223, 12)]
def cat5_r11 : GraphRep := GraphRep.mk 5 223 (JoinMasks.mk 32767 32767 32767 32767 32767 3295 32767 32767 3295 3295 31743 30719 3295 3295 3295) cat5_r11_auts cat5_r11_rks
def cat5_r12_auts : List ℕ := [5344, 5792, 8984, 10328, 13072, 14416, 17608, 18056]
def cat5_r12_rks : List (ℕ × ℕ) := [(64, 2), (65, 4), (72, 2), (74, 2), (75, 8), (128, 4), (136, 2), (138, 4), (192, 2), (193, 4), (200, 1), (201, 2), (202, 2), (203, 4)]
def cat5_r12 : GraphRep := GraphRep.mk 5 235 (JoinMasks.mk 32767 32767 26619 32767 22511 14207 32767 20447 12031 7679 31743 18379 9851 5487 3295) cat5_r12_auts cat5_r12_rks
def cat5_r13_auts : List ℕ := [668, 1123, 4308, 5666, 8459, 10265, 13058, 14416, 17601, 18056]
def cat5_r13_rks : List (ℕ × ℕ) := [(128, 2), (160, 2), (192, 2), (200, 2), (224, 2), (232, 2), (236, 10)]
def cat5_r13 : GraphRep := GraphRep.mk 5 236 (JoinMasks.mk 29694 27645 31743 30719 22511 16383 28671 24575 12031 7679 25592 21478 10941 5487 3295) cat5_r13_auts cat5_r13_rks
def cat5_r14_auts : List ℕ := [17601, 18056]
def cat5_r14_rks : List (ℕ × ℕ) := [(1, 2), (8, 1), (9, 1), (12, 2), (13, 2), (32, 2), (33, 2), (40, 1), (41, 1), (44, 2), (45, 2), (128, 1), (129, 1), (132, 1), (133, 1), (136, 1), (137, 1), (140, 1), (141, 1), (160, 1), (161, 1), (164, 1), (165, 1), (168, 1), (169, 1), (172, 1), (173, 1), (192, 2), (193, 2), (200, 1), (201, 1), (204, 2), (205, 2), (224, 2), (225, 2), (232, 1), (233, 1), (236, 2), (237, 2)]
def cat5_r14 : GraphRep := GraphRep.mk 5 237 (JoinMasks.mk 32767 27645 32767 32767 22511 16383 28671 24575 12031 7679 27645 22511 10941 5487 3295) cat5_r14_auts cat5_r14_rks
def cat5_r15_auts : List ℕ := [14416, 18056]
def cat5_r15_rks_c0 : List (ℕ × ℕ) := [(2, 1), (3, 2), (4, 2), (6, 1), (7, 2), (64, 1), (65, 1), (66, 1), (67, 1), (68, 1), (69, 1), (70, 1), (71, 1), (72, 2), (74, 1), (75, 2), (76, 2), (78, 1), (79, 2), (128, 1), (129, 1), (130, 1), (131, 1), (132, 1), (133, 1), (134, 1), (135, 1), (136, 1), (137, 1), (138, 1), (139, 1), (140, 1), (141, 1), (142, 1), (143, 1), (160, 2), (162, 1), (163, 2), (164, 2), (166, 1), (167, 2), (192, 1), (193, 1), (194, 1), (195, 1), (196, 1), (197, 1), (198, 1), (199, 1), (200, 1), (201, 1), (202, 1), (203, 1), (204, 1), (205, 1), (206, 1), (207, 1), (224, 1), (225, 1), (226, 1)]
def cat5_r15_rks_c1 : List (ℕ × ℕ) := [(227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 2), (234, 1), (235, 2), (236, 2), (238, 1), (239, 2)]
def cat5_r15_rks : List (ℕ × ℕ) := cat5_r15_rks_c0 ++ cat5_r15_rks_c1
def cat5_r15 : GraphRep := GraphRep.mk 5 239 (JoinMasks.mk 32767 32767 32767 32767 22511 16383 32767 24575 12031 7679 31743 22511 12031 5487 3295) cat5_r15_auts cat5_r15_rks
def cat5_r16_auts : List ℕ := [17601, 17608, 18049, 18056]
def cat5_r16_rks : List (ℕ × ℕ) := [(16, 1), (18, 2), (20, 2), (24, 2), (28, 1), (30, 4), (32, 4), (48, 1), (50, 2), (52, 2), (56, 2), (60, 1), (62, 4), (128, 2), (136, 1), (138, 2), (144, 1), (146, 1), (148, 2), (152, 1), (154, 1), (156, 1), (158, 2), (160, 2), (168, 1), (170, 2), (176, 1), (178, 1), (180, 2), (184, 1), (186, 1), (188, 1), (190, 2), (192, 4), (208, 1), (210, 2), (212, 2), (216, 2), (220, 1), (222, 4), (224, 4), (240, 1), (242, 2), (244, 2), (248, 2), (252, 1), (254, 4)]
def cat5_r16 : GraphRep := GraphRep.mk 5 254 (JoinMasks.mk 29694 32767 32767 32767 32767 16383 32767 32767 12031 7679 29694 29694 12031 7679 3295) cat5_r16_auts cat5_r16_rks
def cat5_r17_auts : List ℕ := [17601, 17608, 18049, 18056]
def cat5_r17_rks_c0 : List (ℕ × ℕ) := [(1, 4), (16, 1), (17, 1), (18, 2), (19, 2), (20, 2), (21, 2), (24, 2), (25, 2), (28, 1), (29, 1), (30, 4), (31, 4), (32, 4), (33, 4), (48, 1), (49, 1), (50, 2), (51, 2), (52, 2), (53, 2), (56, 2), (57, 2), (60, 1), (61, 1), (62, 4), (63, 4), (128, 2), (129, 2), (136, 1), (137, 1), (138, 2), (139, 2), (144, 1), (145, 1), (146, 1), (147, 1), (148, 2), (149, 2), (152, 1), (153, 1), (154, 1), (155, 1), (156, 1), (157, 1), (158, 2), (159, 2), (160, 2), (161, 2), (168, 1), (169, 1), (170, 2), (171, 2), (176, 1), (177, 1), (178, 1), (179, 1), (180, 2), (181, 2), (184, 1)]
def cat5_r17_rks_c1 : List (ℕ × ℕ) := [(185, 1), (186, 1), (187, 1), (188, 1), (189, 1), (190, 2), (191, 2), (192, 4), (193, 4), (208, 1), (209, 1), (210, 2), (211, 2), (212, 2), (213, 2), (216, 2), (217, 2), (220, 1), (221, 1), (222, 4), (223, 4), (224, 4), (225, 4), (240, 1), (241, 1), (242, 2), (243, 2), (244, 2), (245, 2), (248, 2), (249, 2), (252, 1), (253, 1), (254, 4), (255, 4)]
def cat5_r17_rks : List (ℕ × ℕ) := cat5_r17_rks_c0 ++ cat5_r17_rks_c1
def cat5_r17 : GraphRep := GraphRep.mk 5 255 (JoinMasks.mk 32767 32767 32767 32767 32767 16383 32767 32767 12031 7679 31743 30719 12031 7679 3295) cat5_r17_auts cat5_r17_rks
def cat5_r18_auts : List ℕ := [5344, 5400, 8928, 8984, 14416, 14472, 18000, 18056]
def cat5_r18_rks : List (ℕ × ℕ) := [(64, 2), (66, 2), (72, 4), (74, 2), (75, 8), (256, 2), (264, 1), (265, 2), (272, 4), (320, 1), (321, 1), (322, 2), (328, 1), (329, 1), (330, 1), (331, 2), (336, 1), (337, 2), (338, 2), (344, 2), (346, 1), (347, 4), (384, 2), (386, 1), (387, 2), (392, 2), (394, 1), (395, 2), (416, 2), (424, 1), (425, 2), (432, 8), (448, 2), (450, 1), (451, 2), (456, 2), (458, 1), (459, 2), (480, 1), (481, 1), (482, 2), (488, 1), (489, 1), (490, 1), (491, 2), (496, 2), (498, 2), (504, 4), (506, 2), (507, 8)]
def cat5_r18 : GraphRep := GraphRep.mk 5 507 (JoinMasks.mk 32767 32767 26619 32767 32767 32767 32767 32767 32767 7679 31743 26619 26619 7679 7679) cat5_r18_auts cat5_r18_rks
def cat5_r19_auts : List ℕ := [14346, 14353, 14402, 14416, 14465, 14472, 17930, 17937, 17986, 18000, 18049, 18056]
def cat5_r19_rks_c0 : List (ℕ × ℕ) := [(4, 4), (6, 4), (7, 12), (256, 2), (257, 2), (260, 1), (261, 1), (262, 2), (263, 2), (272, 2), (274, 1), (275, 2), (276, 2), (278, 1), (279, 2), (288, 4), (289, 4), (292, 2), (293, 2), (294, 4), (295, 4), (384, 2), (386, 1), (387, 2), (388, 2), (390, 1), (391, 2), (392, 2), (394, 1), (395, 2), (396, 2), (398, 1), (399, 2), (416, 1), (417, 1), (418, 1), (419, 1), (420, 1), (421, 1), (422, 1), (423, 1), (424, 2), (425, 2), (428, 1), (429, 1), (430, 2), (431, 2), (432, 4), (434, 2), (435, 4), (436, 4), (438, 2), (439, 4), (448, 6), (452, 2), (454, 2), (455, 6), (480, 2), (481, 2), (484, 1)]
def cat5_r19_rks_c1 : List (ℕ × ℕ) := [(485, 1), (486, 2), (487, 2), (496, 2), (498, 1), (499, 2), (500, 2), (502, 1), (503, 2), (504, 12), (508, 4), (510, 4), (511, 12)]
def cat5_r19_rks : List (ℕ × ℕ) := cat5_r19_rks_c0 ++ cat5_r19_rks_c1
def cat5_r19 : GraphRep := GraphRep.mk 5 511 (JoinMasks.mk 32767 32767 32767 32767 32767 32767 32767 32767 32767 7679 31743 30719 28671 7679 7679) cat5_r19_auts cat5_r19_rks
def cat5_r20_auts_c0 : List ℕ := [668, 675, 724, 738, 787, 794, 1116, 1123, 1228, 1249, 1291, 1305, 1620, 1634, 1676, 1697, 1802, 1809, 2131, 2138, 2187, 2201, 2250, 2257, 4252, 4259, 4308, 4322, 4371, 4378, 5148, 5155, 5316, 5344, 5379, 5400, 5652, 5666, 5764, 5792, 5890, 5904, 6163, 6170, 6275, 6296, 6338, 6352, 8284, 8291, 8396, 8417, 8459, 8473, 8732, 8739, 8900, 8928, 8963, 8984, 9740, 9761, 9796, 9824, 9985, 9992, 10251, 10265, 10307, 10328, 10433, 10440, 12372, 12386, 12428, 12449, 12554, 12561, 12820, 12834]
def cat5_r20_auts_c1 : List ℕ := [12932, 12960, 13058, 13072, 13324, 13345, 13380, 13408, 13569, 13576, 14346, 14353, 14402, 14416, 14465, 14472, 16467, 16474, 16523, 16537, 16586, 16593, 16915, 16922, 17027, 17048, 17090, 17104, 17419, 17433, 17475, 17496, 17601, 17608, 17930, 17937, 17986, 18000, 18049, 18056]
def cat5_r20_auts : List ℕ := cat5_r20_auts_c0 ++ cat5_r20_auts_c1
def cat5_r20_rks : List (ℕ × ℕ) := [(512, 12), (516, 8), (768, 4), (769, 4), (784, 2), (786, 2), (787, 10), (788, 8), (800, 12), (801, 12), (896, 6), (904, 2), (906, 2), (907, 12), (928, 2), (929, 2), (936, 2), (937, 2), (944, 4), (946, 2), (947, 4), (948, 24), (960, 24), (992, 4), (993, 8), (1008, 2), (1010, 2), (1011, 8), (1012, 6), (1016, 12), (1020, 4), (1022, 12), (1023, 120)]
def cat5_r20 : GraphRep := GraphRep.mk 5 1023 (JoinMasks.mk 32767 32767 32767 32767 32767 32767 32767 32767 32767 32767 31743 30719 28671 24575 16383) cat5_r20_auts cat5_r20_rks
def reps5 : List GraphRep := [cat5_r0, cat5_r1, cat5_r2, cat5_r3, cat5_r4, cat5_r5, cat5_r6, cat5_r7, cat5_r8, cat5_r9, cat5_r10, cat5_r11, cat5_r12, cat5_r13, cat5_r14, cat5_r15, cat5_r16, cat5_r17, cat5_r18, cat5_r19, cat5_r20]
def repGTree5 : Tree16 ℕ :=
  .node
    (.node (.leaf 75) (.leaf 77) (.leaf 79) (.leaf 86) (.leaf 87) (.leaf 94) (.leaf 95) (.leaf 117) (.leaf 119) (.leaf 127) (.leaf 222) (.leaf 223) (.leaf 235) (.leaf 236) (.leaf 237) (.leaf 239))
    (.node (.leaf 254) (.leaf 255) (.leaf 507) (.leaf 511) (.leaf 1023) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0))
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
def graphMap5_s0_0 : Tree16 ℕ :=
  .node
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.leaf 0)
    (.node (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 267488) (.leaf 0) (.leaf 538760) (.leaf 538704) (.leaf 800848))
    (.node (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 537864) (.leaf 0) (.leaf 534273) (.leaf 1063041) (.leaf 1325185) (.leaf 0) (.leaf 0) (.leaf 537360) (.leaf 799504) (.leaf 1062145) (.leaf 1324289) (.leaf 1590472) (.leaf 1852616))
    (.node (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 537696) (.leaf 0) (.leaf 1062929) (.leaf 534049) (.leaf 1325073) (.leaf 0) (.leaf 537248) (.leaf 0) (.leaf 799392) (.leaf 1061921) (.leaf 1590360) (.leaf 1324065) (.leaf 1852504))
    (.node (.leaf 0) (.leaf 1061137) (.leaf 1061025) (.leaf 1589912) (.leaf 0) (.leaf 2114760) (.leaf 2114648) (.leaf 2377296) (.leaf 532705) (.leaf 1323281) (.leaf 1323169) (.leaf 1852056) (.leaf 2114200) (.leaf 2376400) (.leaf 2376344) (.leaf 2638488))
    (.node (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 534280) (.leaf 0) (.leaf 537857) (.leaf 1063048) (.leaf 1325192))
    (.node (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 538753) (.leaf 0) (.leaf 267460) (.leaf 538690) (.leaf 800834) (.leaf 0) (.leaf 0) (.leaf 1062152) (.leaf 1324296) (.leaf 537346) (.leaf 799490) (.leaf 1590465) (.leaf 1852609))
    (.node (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 1062922) (.leaf 0) (.leaf 537668) (.leaf 534028) (.leaf 1325066) (.leaf 0) (.leaf 1061130) (.leaf 0) (.leaf 2114753) (.leaf 1061004) (.leaf 1589891) (.leaf 2114627) (.leaf 2377282))
    (.node (.leaf 0) (.leaf 537220) (.leaf 1061900) (.leaf 1590339) (.leaf 0) (.leaf 799364) (.leaf 1324044) (.leaf 1852483) (.leaf 532684) (.leaf 1323274) (.leaf 2114179) (.leaf 2376386) (.leaf 1323148) (.leaf 1852035) (.leaf 2376323) (.leaf 2638467))
    (.node (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 530192) (.leaf 792336) (.leaf 1058561) (.leaf 1320705) (.leaf 1583304) (.leaf 1845448))
    (.node (.leaf 0) (.leaf 0) (.leaf 1058568) (.leaf 1320712) (.leaf 530178) (.leaf 792322) (.leaf 1583297) (.leaf 1845441) (.leaf 0) (.leaf 0) (.leaf 1582856) (.leaf 1845000) (.leaf 1582849) (.leaf 1844993) (.leaf 2893569) (.leaf 3155713))
    (.node (.leaf 0) (.leaf 0) (.leaf 1050210) (.leaf 2107417) (.leaf 1050196) (.leaf 2107403) (.leaf 1579027) (.leaf 2373642) (.leaf 1049314) (.leaf 2105625) (.leaf 2098401) (.leaf 3413216) (.leaf 3670684) (.leaf 3949761) (.leaf 3942425) (.leaf 4208720))
    (.node (.leaf 1049300) (.leaf 2105611) (.leaf 3671132) (.leaf 3949768) (.leaf 2098380) (.leaf 3413188) (.leaf 3942411) (.leaf 4208706) (.leaf 1577235) (.leaf 2371850) (.leaf 3940633) (.leaf 4207376) (.leaf 3940619) (.leaf 4207362) (.leaf 4474049) (.leaf 4736193))
def graphMap5_s0_1 : Tree16 ℕ :=
  .node
    (.node (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 534112) (.leaf 0) (.leaf 1062992) (.leaf 537633) (.leaf 1325136))
    (.node (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 1062978) (.leaf 0) (.leaf 534084) (.leaf 537612) (.leaf 1325122) (.leaf 0) (.leaf 0) (.leaf 1060962) (.leaf 2114585) (.leaf 1060948) (.leaf 2114571) (.leaf 1589779) (.leaf 2377226))
    (.node (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 538641) (.leaf 0) (.leaf 538634) (.leaf 267292) (.leaf 800778) (.leaf 0) (.leaf 1061984) (.leaf 0) (.leaf 1324128) (.leaf 537122) (.leaf 1590297) (.leaf 799266) (.leaf 1852441))
    (.node (.leaf 0) (.leaf 1061956) (.leaf 537108) (.leaf 1590283) (.leaf 0) (.leaf 1324100) (.leaf 799252) (.leaf 1852427) (.leaf 532572) (.leaf 2114067) (.leaf 1323106) (.leaf 2376218) (.leaf 1323092) (.leaf 2376211) (.leaf 1851923) (.leaf 2638355))
    (.node (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 530080) (.leaf 0) (.leaf 792224) (.leaf 1058337) (.leaf 1583192) (.leaf 1320481) (.leaf 1845336))
    (.node (.leaf 0) (.leaf 1050378) (.leaf 0) (.leaf 2107585) (.leaf 1050252) (.leaf 1579139) (.leaf 2107459) (.leaf 2373698) (.leaf 1052898) (.leaf 2098457) (.leaf 2105569) (.leaf 3416800) (.leaf 3674268) (.leaf 3942593) (.leaf 3949593) (.leaf 4208776))
    (.node (.leaf 0) (.leaf 1058400) (.leaf 0) (.leaf 1320544) (.leaf 529954) (.leaf 1583129) (.leaf 792098) (.leaf 1845273) (.leaf 0) (.leaf 1582688) (.leaf 0) (.leaf 1844832) (.leaf 1582625) (.leaf 2893345) (.leaf 1844769) (.leaf 3155489))
    (.node (.leaf 1049244) (.leaf 3671244) (.leaf 2105443) (.leaf 3949656) (.leaf 2098268) (.leaf 3942467) (.leaf 3413020) (.leaf 4208650) (.leaf 1577123) (.leaf 3940577) (.leaf 2371682) (.leaf 4207264) (.leaf 3940451) (.leaf 4473881) (.leaf 4207138) (.leaf 4736025))
    (.node (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 1050385) (.leaf 1050273) (.leaf 1579160) (.leaf 0) (.leaf 2107592) (.leaf 2107480) (.leaf 2373712))
    (.node (.leaf 0) (.leaf 530052) (.leaf 1058316) (.leaf 1583171) (.leaf 0) (.leaf 792196) (.leaf 1320460) (.leaf 1845315) (.leaf 1052884) (.leaf 2098443) (.leaf 3678300) (.leaf 3942600) (.leaf 2105548) (.leaf 3416772) (.leaf 3949579) (.leaf 4208769))
    (.node (.leaf 0) (.leaf 1058372) (.leaf 529940) (.leaf 1583115) (.leaf 0) (.leaf 1320516) (.leaf 792084) (.leaf 1845259) (.leaf 1052828) (.leaf 3678412) (.leaf 2098275) (.leaf 3942488) (.leaf 2105436) (.leaf 3949635) (.leaf 3416604) (.leaf 4208657))
    (.node (.leaf 0) (.leaf 1582660) (.leaf 1582604) (.leaf 2893324) (.leaf 0) (.leaf 1844804) (.leaf 1844748) (.leaf 3155468) (.leaf 1577116) (.leaf 3940556) (.leaf 3940444) (.leaf 4473867) (.leaf 2371668) (.leaf 4207236) (.leaf 4207124) (.leaf 4736011))
    (.node (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 525537) (.leaf 1312529) (.leaf 1312417) (.leaf 1841304) (.leaf 2103448) (.leaf 2365648) (.leaf 2365592) (.leaf 2627736))
    (.node (.leaf 525516) (.leaf 1312522) (.leaf 2103427) (.leaf 2365634) (.leaf 1312396) (.leaf 1841283) (.leaf 2365571) (.leaf 2627715) (.leaf 1573651) (.leaf 2361098) (.leaf 3933465) (.leaf 4200208) (.leaf 3933451) (.leaf 4200194) (.leaf 4466881) (.leaf 4729025))
    (.node (.leaf 525404) (.leaf 2103315) (.leaf 1312354) (.leaf 2365466) (.leaf 1312340) (.leaf 2365459) (.leaf 1841171) (.leaf 2627603) (.leaf 1573539) (.leaf 3933409) (.leaf 2360930) (.leaf 4200096) (.leaf 3933283) (.leaf 4466713) (.leaf 4199970) (.leaf 4728857))
    (.node (.leaf 1573532) (.leaf 3933388) (.leaf 3933276) (.leaf 4466699) (.leaf 2360916) (.leaf 4200068) (.leaf 4199956) (.leaf 4728843) (.leaf 2884252) (.leaf 4457235) (.leaf 4457123) (.leaf 4986080) (.leaf 4457116) (.leaf 4986052) (.leaf 4985884) (.leaf 5257226))
def graphMap5_s0_2 : Tree16 ℕ :=
  .node
    (.node (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 533216) (.leaf 0) (.leaf 1061634) (.leaf 1061410) (.leaf 2113689))
    (.node (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 1061648) (.leaf 0) (.leaf 533188) (.leaf 1061396) (.leaf 2113675) (.leaf 0) (.leaf 0) (.leaf 536737) (.leaf 1323792) (.leaf 536716) (.leaf 1323778) (.leaf 1589331) (.leaf 2375882))
    (.node (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 1061536) (.leaf 0) (.leaf 1061508) (.leaf 533020) (.leaf 2113619) (.leaf 0) (.leaf 536849) (.leaf 0) (.leaf 1323680) (.leaf 536660) (.leaf 1589387) (.leaf 1323554) (.leaf 2375770))
    (.node (.leaf 0) (.leaf 536842) (.leaf 536674) (.leaf 1589401) (.leaf 0) (.leaf 1323652) (.leaf 1323540) (.leaf 2375763) (.leaf 266396) (.leaf 798986) (.leaf 798818) (.leaf 1851545) (.leaf 798804) (.leaf 1851531) (.leaf 1851475) (.leaf 2637907))
    (.node (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 529632) (.leaf 0) (.leaf 1054466) (.leaf 1054242) (.leaf 2099353) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 791776) (.leaf 0) (.leaf 2107137) (.leaf 2106913) (.leaf 3417696))
    (.node (.leaf 0) (.leaf 0) (.leaf 1056993) (.leaf 1581848) (.leaf 1049804) (.leaf 1578243) (.leaf 3675164) (.leaf 3942145) (.leaf 0) (.leaf 0) (.leaf 1319137) (.leaf 1843992) (.leaf 2106115) (.leaf 2372354) (.leaf 3948697) (.leaf 4207880))
    (.node (.leaf 0) (.leaf 1057504) (.leaf 0) (.leaf 1581792) (.leaf 1049692) (.leaf 3675332) (.leaf 1578019) (.leaf 3941921) (.leaf 0) (.leaf 1319648) (.leaf 0) (.leaf 1843936) (.leaf 2105891) (.leaf 3949208) (.leaf 2372130) (.leaf 4207712))
    (.node (.leaf 528610) (.leaf 1581337) (.leaf 1581281) (.leaf 2892001) (.leaf 2097820) (.leaf 3941123) (.leaf 3940899) (.leaf 4472985) (.leaf 790754) (.leaf 1843481) (.leaf 1843425) (.leaf 3154145) (.leaf 3412124) (.leaf 4206858) (.leaf 4206690) (.leaf 4735129))
    (.node (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 1054480) (.leaf 0) (.leaf 529604) (.leaf 1054228) (.leaf 2099339) (.leaf 0) (.leaf 0) (.leaf 1049825) (.leaf 1578264) (.leaf 1056972) (.leaf 1581827) (.leaf 3678748) (.leaf 3942152))
    (.node (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 2107144) (.leaf 0) (.leaf 791748) (.leaf 2106892) (.leaf 3417668) (.leaf 0) (.leaf 0) (.leaf 2106136) (.leaf 2372368) (.leaf 1319116) (.leaf 1843971) (.leaf 3948683) (.leaf 4207873))
    (.node (.leaf 0) (.leaf 1057476) (.leaf 1053724) (.leaf 3679756) (.leaf 0) (.leaf 1581764) (.leaf 1578012) (.leaf 3941900) (.leaf 528596) (.leaf 1581323) (.leaf 2097827) (.leaf 3941144) (.leaf 1581260) (.leaf 2891980) (.leaf 3940892) (.leaf 4472971))
    (.node (.leaf 0) (.leaf 1319620) (.leaf 2105884) (.leaf 3949187) (.leaf 0) (.leaf 1843908) (.leaf 2372116) (.leaf 4207684) (.leaf 790740) (.leaf 1843467) (.leaf 3416156) (.leaf 4206865) (.leaf 1843404) (.leaf 3154124) (.leaf 4206676) (.leaf 4735115))
    (.node (.leaf 0) (.leaf 0) (.leaf 525985) (.leaf 1316624) (.leaf 525964) (.leaf 1316610) (.leaf 1574995) (.leaf 2361546) (.leaf 0) (.leaf 0) (.leaf 1311969) (.leaf 1840408) (.leaf 2102531) (.leaf 2365186) (.leaf 3934361) (.leaf 4204296))
    (.node (.leaf 0) (.leaf 0) (.leaf 2102552) (.leaf 2365200) (.leaf 1311948) (.leaf 1840387) (.leaf 3934347) (.leaf 4204289) (.leaf 0) (.leaf 0) (.leaf 2364696) (.leaf 2626840) (.leaf 2364675) (.leaf 2626819) (.leaf 4466433) (.leaf 4728577))
    (.node (.leaf 524956) (.leaf 2101523) (.leaf 1573987) (.leaf 3937504) (.leaf 1573980) (.leaf 3937476) (.leaf 2884700) (.leaf 4458579) (.leaf 1311458) (.leaf 2363674) (.leaf 2360034) (.leaf 4199648) (.leaf 3932828) (.leaf 4464907) (.leaf 4457571) (.leaf 4986528))
    (.node (.leaf 1311444) (.leaf 2363667) (.leaf 3932835) (.leaf 4464921) (.leaf 2360020) (.leaf 4199620) (.leaf 4457564) (.leaf 4986500) (.leaf 1839379) (.leaf 2625811) (.leaf 4198626) (.leaf 4727065) (.leaf 4198612) (.leaf 4727051) (.leaf 4984988) (.leaf 5255434))
def graphMap5_s0_3 : Tree16 ℕ :=
  .node
    (.node (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 1054368) (.leaf 0) (.leaf 1054340) (.leaf 529436) (.leaf 2099283) (.leaf 0) (.leaf 1053920) (.leaf 0) (.leaf 1578208) (.leaf 1056860) (.leaf 3678916) (.leaf 1581603) (.leaf 3941984))
    (.node (.leaf 0) (.leaf 1053892) (.leaf 1057308) (.leaf 3679812) (.leaf 0) (.leaf 1578180) (.leaf 1581596) (.leaf 3941956) (.leaf 528540) (.leaf 2097939) (.leaf 1581155) (.leaf 3941088) (.leaf 1581148) (.leaf 3941060) (.leaf 2891868) (.leaf 4472915))
    (.node (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 2106976) (.leaf 0) (.leaf 2106948) (.leaf 791580) (.leaf 3417612) (.leaf 0) (.leaf 2106080) (.leaf 0) (.leaf 2372256) (.leaf 1319004) (.leaf 3948627) (.leaf 1843747) (.leaf 4207649))
    (.node (.leaf 0) (.leaf 2106052) (.leaf 1319452) (.leaf 3949075) (.leaf 0) (.leaf 2372228) (.leaf 1843740) (.leaf 4207628) (.leaf 790684) (.leaf 3416268) (.leaf 1843299) (.leaf 4206753) (.leaf 1843292) (.leaf 4206732) (.leaf 3154012) (.leaf 4735059))
    (.node (.leaf 0) (.leaf 526097) (.leaf 0) (.leaf 1316512) (.leaf 525908) (.leaf 1575051) (.leaf 1316386) (.leaf 2361434) (.leaf 0) (.leaf 1316064) (.leaf 0) (.leaf 1840352) (.leaf 2102307) (.leaf 3938456) (.leaf 2364962) (.leaf 4204128))
    (.node (.leaf 525012) (.leaf 1574155) (.leaf 2101411) (.leaf 3937560) (.leaf 1574092) (.leaf 2884812) (.leaf 3937308) (.leaf 4458635) (.leaf 1315042) (.leaf 2360090) (.leaf 2363618) (.leaf 4203232) (.leaf 3936412) (.leaf 4457739) (.leaf 4464739) (.leaf 4993696))
    (.node (.leaf 0) (.leaf 2102496) (.leaf 0) (.leaf 2365088) (.leaf 1311836) (.leaf 3934291) (.leaf 1840163) (.leaf 4204065) (.leaf 0) (.leaf 2364640) (.leaf 0) (.leaf 2626784) (.leaf 2364451) (.leaf 4466209) (.leaf 2626595) (.leaf 4728353))
    (.node (.leaf 1311388) (.leaf 3932947) (.leaf 2363555) (.leaf 4464865) (.leaf 2359964) (.leaf 4457676) (.leaf 4199452) (.leaf 4986388) (.leaf 1839267) (.leaf 4202721) (.leaf 2625699) (.leaf 4727009) (.leaf 4198556) (.leaf 4985044) (.leaf 4726883) (.leaf 5255266))
    (.node (.leaf 0) (.leaf 526090) (.leaf 525922) (.leaf 1575065) (.leaf 0) (.leaf 1316484) (.leaf 1316372) (.leaf 2361427) (.leaf 525026) (.leaf 1574169) (.leaf 1574113) (.leaf 2884833) (.leaf 2101404) (.leaf 3937539) (.leaf 3937315) (.leaf 4458649))
    (.node (.leaf 0) (.leaf 1316036) (.leaf 2102300) (.leaf 3938435) (.leaf 0) (.leaf 1840324) (.leaf 2364948) (.leaf 4204100) (.leaf 1315028) (.leaf 2360083) (.leaf 3936419) (.leaf 4457753) (.leaf 2363604) (.leaf 4203204) (.leaf 4464732) (.leaf 4993668))
    (.node (.leaf 0) (.leaf 2102468) (.leaf 1315868) (.leaf 3938323) (.leaf 0) (.leaf 2365060) (.leaf 1840156) (.leaf 4204044) (.leaf 1314972) (.leaf 3936531) (.leaf 2359971) (.leaf 4457697) (.leaf 2363548) (.leaf 4464844) (.leaf 4203036) (.leaf 4993556))
    (.node (.leaf 0) (.leaf 2364612) (.leaf 2364444) (.leaf 4466188) (.leaf 0) (.leaf 2626756) (.leaf 2626588) (.leaf 4728332) (.leaf 1839260) (.leaf 4202700) (.leaf 4202588) (.leaf 4993108) (.leaf 2625692) (.leaf 4726988) (.leaf 4726876) (.leaf 5255252))
    (.node (.leaf 262812) (.leaf 788234) (.leaf 788066) (.leaf 1837209) (.leaf 788052) (.leaf 1837195) (.leaf 1837139) (.leaf 2623571) (.leaf 787170) (.leaf 1836313) (.leaf 1836257) (.leaf 3146977) (.leaf 3408540) (.leaf 4196106) (.leaf 4195938) (.leaf 4720793))
    (.node (.leaf 787156) (.leaf 1836299) (.leaf 3408988) (.leaf 4196113) (.leaf 1836236) (.leaf 3146956) (.leaf 4195924) (.leaf 4720779) (.leaf 1835795) (.leaf 2622227) (.leaf 4195042) (.leaf 4719897) (.leaf 4195028) (.leaf 4719883) (.leaf 4981404) (.leaf 5244682))
    (.node (.leaf 787100) (.leaf 3409100) (.leaf 1836131) (.leaf 4196001) (.leaf 1836124) (.leaf 4195980) (.leaf 3146844) (.leaf 4720723) (.leaf 1835683) (.leaf 4195553) (.leaf 2622115) (.leaf 4719841) (.leaf 4194972) (.leaf 4981460) (.leaf 4719715) (.leaf 5244514))
    (.node (.leaf 1835676) (.leaf 4195532) (.leaf 4195420) (.leaf 4982356) (.leaf 2622108) (.leaf 4719820) (.leaf 4719708) (.leaf 5244500) (.leaf 3146396) (.leaf 4719379) (.leaf 4719267) (.leaf 5243618) (.leaf 4719260) (.leaf 5243604) (.leaf 5243548) (.leaf 5505692))
def graphMap5_s0 : Tree16 ℕ := .node graphMap5_s0_0 graphMap5_s0_1 graphMap5_s0_2 graphMap5_s0_3 (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)
def graphMap5 : Tree16 ℕ := .node graphMap5_s0 (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0) (.leaf 0)
set_option maxRecDepth 200000 in
lemma graphMap5_ok : checkGraphMapRange 5 repGTree5 21 graphMap5 1024 0 = true := by decide +kernel
set_option maxRecDepth 200000 in
lemma reps5_r0_ok : checkGraphRep 5 perms5 graphMap5 0 cat5_r0 = true := by decide +kernel
set_option maxRecDepth 200000 in
lemma reps5_r1_ok : checkGraphRep 5 perms5 graphMap5 1 cat5_r1 = true := by decide +kernel
set_option maxRecDepth 200000 in
lemma reps5_r2_ok : checkGraphRep 5 perms5 graphMap5 2 cat5_r2 = true := by decide +kernel
set_option maxRecDepth 200000 in
lemma reps5_r3_ok : checkGraphRep 5 perms5 graphMap5 3 cat5_r3 = true := by decide +kernel
set_option maxRecDepth 200000 in
lemma reps5_r4_ok : checkGraphRep 5 perms5 graphMap5 4 cat5_r4 = true := by decide +kernel
set_option maxRecDepth 200000 in
lemma reps5_r5_ok : checkGraphRep 5 perms5 graphMap5 5 cat5_r5 = true := by decide +kernel
set_option maxRecDepth 200000 in
lemma reps5_r6_ok : checkGraphRep 5 perms5 graphMap5 6 cat5_r6 = true := by decide +kernel
set_option maxRecDepth 200000 in
lemma reps5_r7_ok : checkGraphRep 5 perms5 graphMap5 7 cat5_r7 = true := by decide +kernel
set_option maxRecDepth 200000 in
lemma reps5_r8_ok : checkGraphRep 5 perms5 graphMap5 8 cat5_r8 = true := by decide +kernel
set_option maxRecDepth 200000 in
lemma reps5_r9_ok : checkGraphRep 5 perms5 graphMap5 9 cat5_r9 = true := by decide +kernel
set_option maxRecDepth 200000 in
lemma reps5_r10_ok : checkGraphRep 5 perms5 graphMap5 10 cat5_r10 = true := by decide +kernel
set_option maxRecDepth 200000 in
lemma reps5_r11_ok : checkGraphRep 5 perms5 graphMap5 11 cat5_r11 = true := by decide +kernel
set_option maxRecDepth 200000 in
lemma reps5_r12_ok : checkGraphRep 5 perms5 graphMap5 12 cat5_r12 = true := by decide +kernel
set_option maxRecDepth 200000 in
lemma reps5_r13_ok : checkGraphRep 5 perms5 graphMap5 13 cat5_r13 = true := by decide +kernel
set_option maxRecDepth 200000 in
lemma reps5_r14_ok : checkGraphRep 5 perms5 graphMap5 14 cat5_r14 = true := by decide +kernel
set_option maxRecDepth 200000 in
lemma reps5_r15_ok : checkGraphRep 5 perms5 graphMap5 15 cat5_r15 = true := by decide +kernel
set_option maxRecDepth 200000 in
lemma reps5_r16_ok : checkGraphRep 5 perms5 graphMap5 16 cat5_r16 = true := by decide +kernel
set_option maxRecDepth 200000 in
lemma reps5_r17_ok : checkGraphRep 5 perms5 graphMap5 17 cat5_r17 = true := by decide +kernel
set_option maxRecDepth 200000 in
lemma reps5_r18_ok : checkGraphRep 5 perms5 graphMap5 18 cat5_r18 = true := by decide +kernel
set_option maxRecDepth 200000 in
lemma reps5_r19_ok : checkGraphRep 5 perms5 graphMap5 19 cat5_r19 = true := by decide +kernel
set_option maxRecDepth 200000 in
lemma reps5_r20_ok : checkGraphRep 5 perms5 graphMap5 20 cat5_r20 = true := by decide +kernel
lemma reps5_ok : checkGraphRepSlice 5 perms5 graphMap5 0 reps5 = true := by
  simp only [reps5, checkGraphRepSlice, Nat.reduceAdd, reps5_r0_ok, reps5_r1_ok, reps5_r2_ok, reps5_r3_ok, reps5_r4_ok, reps5_r5_ok, reps5_r6_ok, reps5_r7_ok, reps5_r8_ok, reps5_r9_ok, reps5_r10_ok, reps5_r11_ok, reps5_r12_ok, reps5_r13_ok, reps5_r14_ok, reps5_r15_ok, reps5_r16_ok, reps5_r17_ok, reps5_r18_ok, reps5_r19_ok, reps5_r20_ok, Bool.and_true]
lemma repGTree5_ok : ∀ (i : ℕ) (hi : i < reps5.length), repGTree5.get2 0 i = (reps5.get ⟨i, hi⟩).gRep := by
  have h : (List.finRange reps5.length).all (fun i => repGTree5.get2 0 i.1 == (reps5.get i).gRep) = true := by decide +kernel
  intro i hi; exact beq_iff_eq.mp (List.all_eq_true.mp h ⟨i, hi⟩ (List.mem_finRange _))

end ErdosNesetril

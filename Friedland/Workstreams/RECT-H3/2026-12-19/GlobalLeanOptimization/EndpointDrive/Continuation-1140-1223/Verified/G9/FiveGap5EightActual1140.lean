import FiveGap5Candidate1059
import FiveGap5ScopeGrouped1059
import FiveGap5PencilProbe1140
import FiveGap5NoHitBatch0001140
import FiveGap5NoHitBatch0001140
import FiveGap5NoHitBatch0051140
import FiveGap5NoHitBatch0051140
import FiveGap5NoHitBatch0101140
import FiveGap5NoHitBatch0101140
import FiveGap5NoHitBatch0151140
import FiveGap5NoHitBatch0151140
import FiveGap5NoHitBatch0211140
import FiveGap5NoHitBatch0211140
import FiveGap5NoHitBatch0261140
import FiveGap5NoHitBatch0311140
import FiveGap5NoHitBatch0361140
import FiveGap5NoHitBatch0411140
import FiveGap5NoHitBatch0461140
import FiveGap5NoHitBatch0511140
import FiveGap5NoHitBatch0561140
import FiveGap5NoHitBatch0611140
import FiveGap5NoHitBatch0661140
import FiveGap5NoHitBatch0711140
import FiveGap5NoHitBatch0761140
import FiveGap5NoHitBatch0811140
import FiveGap5NoHitBatch0861140
import FiveGap5NoHitBatch0941140
import FiveGap5NoHitBatch0991140
import FiveGap5NoHitBatch1041140
namespace RectangularH3.Backwards107
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
theorem five_gap5_eight_p47_actual1140 {m : Nat}
    (hm : m=10∨m=11∨m=12∨m=13∨m=15∨m=16∨m=18∨m=21) :
    Strict 5 (2*m) (2*m+5) ∧ (2*m+5)=smallRankHigh0225 5 (2*m) (expected 5 (2*m) (2*m+5)) ∧
    scopeAfterFive5101059 5 (2*m) (2*m+5) ∧ Cap scopeAfterFive5101059 5 (2*m) (2*m+5) := by
  obtain ⟨hs,ht⟩:=five_gap5_candidate_rank1059 (b:=2*m) (c:=2*m+5) (.inr ⟨m,hm,rfl,rfl⟩)
  have hnG : ¬activeGroupedHit0411 5 (2*m) (2*m+5) := five_gap5_eight_no_grouped1059 hm
  have hnA : ¬activePermutationHit0338 5 (2*m) (2*m+5) := fun h=>hnG (active_hit_implies_grouped_0534 h)
  have hnC : ¬cyclicShiftNativeHit0338 5 (2*m) (2*m+5) := fun h=>hnA (cyclic_hit_implies_active_hit0338 hs h)
  have hnP : ¬allPencilSpareHit0243 5 (2*m) (2*m+5) := by
    rcases hm with h|h|h|h|h|h|h|h
    · subst m; exact five_gap5_pencil_probe_10_1140
    · subst m; exact five_gap5_pencil_probe_11_1140
    · subst m; exact five_gap5_pencil_probe_12_1140
    · subst m; exact five_gap5_pencil_probe_13_1140
    · subst m; exact five_gap5_pencil_probe_15_1140
    · subst m; exact five_gap5_pencil_probe_16_1140
    · subst m; exact five_gap5_pencil_probe_18_1140
    · subst m; exact five_gap5_pencil_probe_21_1140
  have hn40 : ∀ H∈p40ActualCutList1015, ¬H 5 (2*m) (2*m+5) := by
    unfold p40ActualCutList1015
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_0_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_1_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_2_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_3_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_4_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_5_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_6_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_7_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_8_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_9_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_10_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_11_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_12_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_13_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_14_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_15_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_16_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_17_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_18_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_19_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨hnP,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_21_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_22_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_23_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_24_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_25_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_26_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_27_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_28_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_29_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_30_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_31_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_32_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_33_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_34_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_35_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_36_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_37_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_38_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_39_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_40_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_41_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_42_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_43_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_44_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_45_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_46_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_47_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_48_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_49_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_50_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_51_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_52_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_53_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_54_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_55_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_56_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_57_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_58_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_59_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_60_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_61_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_62_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_63_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_64_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_65_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_66_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_67_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_68_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_69_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_70_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_71_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_72_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_73_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_74_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_75_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_76_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_77_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_78_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_79_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_80_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_81_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_82_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_83_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_84_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_85_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_86_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_87_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_88_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_89_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨hnC,?_⟩
    refine List.forall_mem_cons.mpr ⟨hnA,?_⟩
    refine List.forall_mem_cons.mpr ⟨hnG,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_93_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_94_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_95_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_96_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_97_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_98_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_99_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_100_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_101_1140 hm,?_⟩
    refine List.forall_mem_cons.mpr ⟨five_gap5_nohit_102_1140 hm,?_⟩
    exact List.forall_mem_nil _
  have hn42 : ∀ H∈p42ActualCutList1015, ¬H 5 (2*m) (2*m+5) := by
    rw [p42ActualCutList1015,List.forall_mem_append]
    exact ⟨hn40,List.forall_mem_cons.mpr ⟨five_gap5_nohit_103_1140 hm,List.forall_mem_cons.mpr ⟨five_gap5_nohit_104_1140 hm,List.forall_mem_nil _⟩⟩⟩
  have hn43 : ∀ H∈p43ActualCutList1015, ¬H 5 (2*m) (2*m+5) := by
    rw [p43ActualCutList1015,List.forall_mem_append]
    exact ⟨hn42,List.forall_mem_cons.mpr ⟨five_gap5_nohit_105_1140 hm,List.forall_mem_nil _⟩⟩
  have hn44 : ∀ H∈p44ActualCutList1015, ¬H 5 (2*m) (2*m+5) := by
    rw [p44ActualCutList1015,List.forall_mem_append]
    exact ⟨hn43,List.forall_mem_cons.mpr ⟨five_gap5_nohit_106_1140 hm,List.forall_mem_nil _⟩⟩
  have hn45 : ∀ H∈p45ActualCutList1059, ¬H 5 (2*m) (2*m+5) := by
    rw [p45ActualCutList1059,List.forall_mem_append]
    exact ⟨hn44,List.forall_mem_cons.mpr ⟨five_gap5_nohit_107_1140 hm,List.forall_mem_nil _⟩⟩
  have hn46 : ∀ H∈p46ActualCutList1059, ¬H 5 (2*m) (2*m+5) := by
    rw [p46ActualCutList1059,List.forall_mem_append]
    refine ⟨hn45,List.forall_mem_cons.mpr ⟨?_,List.forall_mem_nil _⟩⟩
    rintro ⟨n,p,t,ha,_⟩
    omega
  have hn47 : ∀ H∈p47ActualCutList1059, ¬H 5 (2*m) (2*m+5) := by
    rw [p47ActualCutList1059,List.forall_mem_append]
    refine ⟨hn46,List.forall_mem_cons.mpr ⟨?_,List.forall_mem_nil _⟩⟩
    unfold five510Hit1059
    omega
  have hp := (p47_true_rank_top_scope_iff_no_hit1059 hs ht).mpr hn47
  obtain ⟨hr,hE⟩ := strict_rank_range0143 hs
  exact ⟨hs,ht,hp,rank_top_cap_any0225 hs hr hE rfl ht _⟩
#print axioms five_gap5_eight_p47_actual1140
end RectangularH3.Backwards107

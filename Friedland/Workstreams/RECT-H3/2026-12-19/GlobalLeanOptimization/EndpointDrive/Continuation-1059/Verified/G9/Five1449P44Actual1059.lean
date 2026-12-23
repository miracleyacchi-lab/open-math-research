import FiveS1NoGroupedScope1059
import Five1449ScopeBatch01059
import Five1449ScopeBatch11059
import Five1449ScopeBatch21059
import Five1449ScopeBatch31059
import Five1449ScopeBatch41059
namespace RectangularH3.Backwards107
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
theorem five_14_49_p44_actual1059 :
    Strict 5 14 49 ∧ expected 5 14 49=52 ∧
    49=smallRankHigh0225 5 14 52 ∧ scopeAfterGeneralFirstExcessShort1015 5 14 49 ∧
    Cap scopeAfterGeneralFirstExcessShort1015 5 14 49 := by
  have hs : Strict 5 14 49 := ⟨by decide,by decide,by decide,by decide⟩
  have hr : expected 5 14 49=52 := by decide +kernel
  have ht : 49=smallRankHigh0225 5 14 52 := by decide +kernel
  have htop : 49=smallRankHigh0225 5 14 (expected 5 14 49) := by simpa only [hr] using ht
  have hnG : ¬activeGroupedHit0411 5 14 49 := five_first_excess_no_grouped1059 (by decide) hr (by decide)
  have hnA : ¬activePermutationHit0338 5 14 49:=fun h=>hnG (active_hit_implies_grouped_0534 h)
  have hnC : ¬cyclicShiftNativeHit0338 5 14 49:=fun h=>hnA (cyclic_hit_implies_active_hit0338 hs h)
  have hn40 : ∀ H∈p40ActualCutList1015, ¬H 5 14 49 := by
    unfold p40ActualCutList1015
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_0_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_1_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_2_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_3_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_4_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_5_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_6_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_7_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_8_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_9_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_10_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_11_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_12_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_13_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_14_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_15_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_16_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_17_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_18_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_19_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_20_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_21_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_22_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_23_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_24_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_25_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_26_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_27_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_28_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_29_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_30_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_31_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_32_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_33_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_34_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_35_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_36_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_37_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_38_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_39_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_40_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_41_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_42_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_43_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_44_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_45_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_46_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_47_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_48_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_49_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_50_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_51_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_52_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_53_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_54_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_55_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_56_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_57_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_58_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_59_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_60_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_61_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_62_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_63_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_64_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_65_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_66_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_67_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_68_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_69_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_70_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_71_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_72_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_73_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_74_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_75_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_76_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_77_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_78_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_79_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_80_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_81_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_82_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_83_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_84_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_85_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_86_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_87_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_88_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_89_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨hnC,?_⟩
    refine List.forall_mem_cons.mpr ⟨hnA,?_⟩
    refine List.forall_mem_cons.mpr ⟨hnG,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_93_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_94_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_95_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_96_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_97_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_98_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_99_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_100_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_101_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨five1449_nohit_102_1059,?_⟩
    exact List.forall_mem_nil _
  have hn42 : ∀ H∈p42ActualCutList1015, ¬H 5 14 49 := by
    rw [p42ActualCutList1015,List.forall_mem_append]
    refine ⟨hn40,?_⟩
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · unfold fiveFirstExcessHit1015; decide +kernel
    · refine List.forall_mem_cons.mpr ⟨?_,List.forall_mem_nil _⟩
      unfold fourFirstExcessShortHit1015; decide +kernel
  have hn43 : ∀ H∈p43ActualCutList1015, ¬H 5 14 49 := by
    rw [p43ActualCutList1015,List.forall_mem_append]
    refine ⟨hn42,List.forall_mem_cons.mpr ⟨?_,List.forall_mem_nil _⟩⟩
    unfold generalFirstExcessHit1015; decide +kernel
  have hnAll : ∀ H∈p44ActualCutList1015, ¬H 5 14 49 := by
    rw [p44ActualCutList1015,List.forall_mem_append]
    refine ⟨hn43,List.forall_mem_cons.mpr ⟨?_,List.forall_mem_nil _⟩⟩
    unfold generalFirstExcessShortHit1015; decide +kernel
  have hp:scopeAfterGeneralFirstExcessShort1015 5 14 49 :=
    (p44_true_rank_top_scope_iff_no_hit1015 hs htop).mpr hnAll
  obtain ⟨hrp,hRp⟩:=strict_rank_range0143 hs
  exact ⟨hs,hr,ht,hp,rank_top_cap_any0225 hs hrp hRp rfl htop _⟩

theorem five_14_49_p44_cut_by_all1059 : generalFirstExcessAllHit1059 5 14 49 := by
  unfold generalFirstExcessAllHit1059
  decide +kernel
#print axioms five_14_49_p44_actual1059
#print axioms five_14_49_p44_cut_by_all1059
end RectangularH3.Backwards107

import P48RankTopScope1140
import FourB9TrueTop1059
import FiveGap5ScopeGrouped1059
import B9NoGrouped151059
import FourB9C15NoHits0To121059
import FourB9C15NoHits12To221059
import FourB9C15NoHits22To381059
import FourB9C15NoHits38To501059
import FourB9C15NoHits50To661059
import FourB9C15NoHits66To791059
import FourB9C15NoHits79To901059
import FourB9C15NoHits93To1071059
namespace RectangularH3.Backwards107
theorem four_9_15_p47_actual1140 : Strict 4 9 15 ∧ expected 4 9 15=21 ∧ deficit 4 9 15=L 4 9+4 ∧ scopeAfterFive5101059 4 9 15 ∧ Cap scopeAfterFive5101059 4 9 15 := by
  obtain ⟨hs,hr,he,ht,hcap⟩ := four_9_15_true_top1059
  have hG := four_9_15_no_grouped1059
  have hA : ¬activePermutationHit0338 4 9 15 := fun h=>hG (active_hit_implies_grouped_0534 h)
  have hCy : ¬cyclicShiftNativeHit0338 4 9 15 := fun h=>hA (cyclic_hit_implies_active_hit0338 hs h)
  have h45 : ¬generalFirstExcessAllHit1059 4 9 15 := by unfold generalFirstExcessAllHit1059; decide +kernel
  have h46 : ¬balancedVariableHit1059 4 9 15 := by rintro ⟨m,p,t,ha,_,_⟩; omega
  have h47 : ¬five510Hit1059 4 9 15 := by unfold five510Hit1059; decide +kernel
  have hn40 : ∀ H ∈ p40ActualCutList1015, ¬H 4 9 15 := by
    unfold p40ActualCutList1015
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit0_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit1_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit2_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit3_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit4_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit5_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit6_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit7_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit8_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit9_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit10_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit11_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit12_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit13_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit14_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit15_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit16_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit17_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit18_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit19_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit20_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit21_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit22_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit23_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit24_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit25_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit26_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit27_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit28_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit29_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit30_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit31_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit32_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit33_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit34_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit35_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit36_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit37_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit38_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit39_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit40_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit41_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit42_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit43_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit44_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit45_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit46_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit47_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit48_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit49_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit50_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit51_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit52_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit53_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit54_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit55_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit56_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit57_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit58_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit59_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit60_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit61_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit62_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit63_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit64_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit65_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit66_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit67_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit68_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit69_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit70_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit71_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit72_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit73_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit74_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit75_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit76_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit77_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit78_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit79_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit80_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit81_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit82_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit83_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit84_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit85_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit86_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit87_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit88_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit89_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨hCy,?_⟩
    refine List.forall_mem_cons.mpr ⟨hA,?_⟩
    refine List.forall_mem_cons.mpr ⟨hG,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit93_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit94_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit95_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit96_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit97_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit98_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit99_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit100_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit101_1059,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit102_1059,?_⟩
    exact List.forall_mem_nil _
  have hn42 : ∀ H ∈ p42ActualCutList1015, ¬H 4 9 15 := by
    rw [p42ActualCutList1015,List.forall_mem_append]
    refine ⟨hn40,?_⟩
    refine List.forall_mem_cons.mpr ⟨four_b9_c15_nohit103_1059,?_⟩
    exact List.forall_mem_cons.mpr ⟨four_b9_c15_nohit104_1059,List.forall_mem_nil _⟩
  have hn43 : ∀ H ∈ p43ActualCutList1015, ¬H 4 9 15 := by
    rw [p43ActualCutList1015,List.forall_mem_append]
    exact ⟨hn42,List.forall_mem_cons.mpr ⟨four_b9_c15_nohit105_1059,List.forall_mem_nil _⟩⟩
  have hn44 : ∀ H ∈ p44ActualCutList1015, ¬H 4 9 15 := by
    rw [p44ActualCutList1015,List.forall_mem_append]
    exact ⟨hn43,List.forall_mem_cons.mpr ⟨four_b9_c15_nohit106_1059,List.forall_mem_nil _⟩⟩
  have hn45 : ∀ H ∈ p45ActualCutList1059, ¬H 4 9 15 := by
    rw [p45ActualCutList1059,List.forall_mem_append]
    exact ⟨hn44,List.forall_mem_cons.mpr ⟨h45,List.forall_mem_nil _⟩⟩
  have hn46 : ∀ H ∈ p46ActualCutList1059, ¬H 4 9 15 := by
    rw [p46ActualCutList1059,List.forall_mem_append]
    exact ⟨hn45,List.forall_mem_cons.mpr ⟨h46,List.forall_mem_nil _⟩⟩
  have hnof : ∀ H ∈ p47ActualCutList1059, ¬H 4 9 15 := by
    rw [p47ActualCutList1059,List.forall_mem_append]
    exact ⟨hn46,List.forall_mem_cons.mpr ⟨h47,List.forall_mem_nil _⟩⟩
  exact ⟨hs,hr,he,(p47_true_rank_top_scope_iff_no_hit1059 hs ht).mpr hnof,hcap _⟩
theorem four_9_15_p48_actual1140 : Strict 4 9 15 ∧ expected 4 9 15=21 ∧ deficit 4 9 15=L 4 9+4 ∧ scopeAfterBalancedExact1140 4 9 15 ∧ Cap scopeAfterBalancedExact1140 4 9 15 := by
  obtain ⟨hs,hr,he,hp,hcap⟩ := four_9_15_p47_actual1140
  obtain ⟨_,_,_,_,hc⟩ := four_9_15_true_top1059
  have hn : ¬balancedExactHit1140 4 9 15 := by rintro ⟨m,p,t,ha,_⟩; omega
  exact ⟨hs,hr,he,⟨hp,hcap,hn⟩,hc _⟩
#print axioms four_9_15_p47_actual1140
#print axioms four_9_15_p48_actual1140
end RectangularH3.Backwards107

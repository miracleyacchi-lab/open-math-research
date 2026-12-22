import Seven7717P27Live0534
import M3NoGrouped0615
import ActiveCyclicInclusion0338
import G9FullCutP330615

namespace RectangularH3.Backwards107

theorem seven_7_17_p32_live0615 :
    Strict 7 7 17 ∧ expected 7 7 17=29 ∧ 17=smallRankHigh0225 7 7 29 ∧
      scopeAfterEvenFiveBottom0450 7 7 17 ∧ Cap scopeAfterEvenFiveBottom0450 7 7 17 := by
  obtain ⟨hs,hr,ht,hp,hcap⟩ := seven_7_17_p27_rank_top0534
  have hG := no_grouped_7717_0615
  have hA : ¬activePermutationHit0338 7 7 17 := fun h=>hG (active_hit_implies_grouped_0534 h)
  have hC : ¬cyclicShiftNativeHit0338 7 7 17 := fun h=>hA (cyclic_hit_implies_active_hit0338 hs h)
  have h28 : scopeAfterCyclicShift0338 7 7 17 := ⟨hp,hcap,hC⟩
  have hc28 : Cap scopeAfterCyclicShift0338 7 7 17 := fun hu hn=>hcap hu hn.1
  have h29 : scopeAfterActiveShift0338 7 7 17 := ⟨h28,hc28,hA⟩
  have hc29 : Cap scopeAfterActiveShift0338 7 7 17 := fun hu hn=>hc28 hu hn.1
  have h30 : scopeAfterGroupedShift0411 7 7 17 := ⟨h29,hc29,hG⟩
  have hc30 : Cap scopeAfterGroupedShift0411 7 7 17 := fun hu hn=>hc29 hu hn.1
  have hO : ¬fiveBottomOddHit0411 7 7 17 := by rintro ⟨m,_,ha,_,_⟩;omega
  have h31 : scopeAfterOddFiveBottom0411 7 7 17 := ⟨h30,hc30,hO⟩
  have hc31 : Cap scopeAfterOddFiveBottom0411 7 7 17 := fun hu hn=>hc30 hu hn.1
  have hE : ¬fiveBottomEvenHit0411 7 7 17 := by rintro ⟨m,_,ha,_,_⟩;omega
  exact ⟨hs,hr,ht,⟨h31,hc31,hE⟩,fun hu hn=>hc31 hu hn.1⟩

theorem seven_7_17_p33_live0615 :
    Strict 7 7 17 ∧ expected 7 7 17=29 ∧ 17=smallRankHigh0225 7 7 29 ∧
      scopeAfterGapTwoOdd0534 7 7 17 ∧ Cap scopeAfterGapTwoOdd0534 7 7 17 := by
  obtain ⟨hs,hr,ht,hp,hc⟩ := seven_7_17_p32_live0615
  have hn : ¬fiveGapTwoOddHit0534 7 7 17 := by rintro ⟨m,_,ha,_,_⟩;omega
  exact ⟨hs,hr,ht,⟨hp,hc,hn⟩,fun hu hnext=>hc hu hnext.1⟩


theorem seven_7_17_p34_live0615 :
    Strict 7 7 17 ∧ expected 7 7 17=29 ∧ 17=smallRankHigh0225 7 7 29 ∧
      scopeAfterG9FullRankTop0615 7 7 17 ∧ Cap scopeAfterG9FullRankTop0615 7 7 17 := by
  obtain ⟨hs,hr,ht,hp,hc⟩ := seven_7_17_p33_live0615
  have hn : ¬thirdG9FullRankTopHit0615 7 7 17 := by
    rintro ⟨_,_,t,ht,ha,_,_⟩
    omega
  exact ⟨hs,hr,ht,⟨hp,hc,hn⟩,fun hu hn=>hc hu hn.1⟩



#print axioms seven_7_17_p34_live0615
#print axioms seven_7_17_p32_live0615
#print axioms seven_7_17_p33_live0615
end RectangularH3.Backwards107

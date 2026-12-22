import FirstAxis72736P27Live0338
import OddT4NotCyclic0338
import OddT4A7L10Window0338
import ActiveShiftCutP280338
import SmallDeficitCanonical0225

namespace RectangularH3.Backwards107

theorem p29_active_new_rank_top_example0338 :
    Strict 7 27 36 ∧ expected 7 27 36=101 ∧
    36=smallRankHigh0225 7 27 101 ∧
    scopeAfterCyclicShift0338 7 27 36 ∧ Cap scopeAfterCyclicShift0338 7 27 36 ∧
    activePermutationHit0338 7 27 36 ∧ ¬scopeAfterActiveShift0338 7 27 36 := by
  obtain ⟨hs,hp,hcap⟩ := seven_27_36_p27_live0338
  have hn : ¬cyclicShiftNativeHit0338 7 27 36 :=
    odd_t4_a7_no_cyclic0338 (m:=13) (by decide) (by decide)
  have hp28 : scopeAfterCyclicShift0338 7 27 36 := ⟨hp,hcap,hn⟩
  have ha : activePermutationHit0338 7 27 36 :=
    EarlyTransport46.active_hit_odd_t4_a7l10_window0338 (m:=13) (by decide) (by decide)
  exact ⟨hs,by decide +kernel,by decide +kernel,hp28,fun hu hnext => hcap hu hnext.1,
    ha,fun hc=>hc.2.2 ha⟩

#print axioms p29_active_new_rank_top_example0338
end RectangularH3.Backwards107

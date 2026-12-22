import FirstAxis75564P27Live0411
import OddT4NotCyclic0338
import ActiveShiftCutP280338
import SmallDeficitCanonical0225
namespace RectangularH3.Backwards107
theorem grouped_75564_p28_live0411 :
    Strict 7 55 64 ∧ expected 7 55 64=199 ∧
    64=smallRankHigh0225 7 55 199 ∧
    scopeAfterCyclicShift0338 7 55 64 ∧ Cap scopeAfterCyclicShift0338 7 55 64 := by
  obtain ⟨hs,hp,hcap⟩ := seven_55_64_p27_live0411
  have hn : ¬cyclicShiftNativeHit0338 7 55 64 :=
    odd_t4_a7_no_cyclic0338 (m:=27) (by decide) (by decide)
  have hp28 : scopeAfterCyclicShift0338 7 55 64 := ⟨hp,hcap,hn⟩
  exact ⟨hs,by decide +kernel,by decide +kernel,hp28,fun hu hnext => hcap hu hnext.1⟩
#print axioms grouped_75564_p28_live0411
end RectangularH3.Backwards107

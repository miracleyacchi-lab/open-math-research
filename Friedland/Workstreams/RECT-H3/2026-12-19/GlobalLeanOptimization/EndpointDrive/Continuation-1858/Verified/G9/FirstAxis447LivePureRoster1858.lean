import FirstAxis447NativeLive1858
import OfficialPureNumericRoster1858
namespace RectangularH3.Backwards107
theorem first_axis_447_live_after_pure_roster1858 :
    Strict 4 4 7 ∧ scopeAfterPureNumericRoster1858 4 4 7 ∧
      Cap scopeAfterPureNumericRoster1858 4 4 7 := by
  obtain ⟨hs,hp,hc⟩ := first_axis_447_live1858
  have hn : ¬centeredPureQuotaPairHit1858 4 4 7 := by unfold centeredPureQuotaPairHit1858; decide +kernel
  have hP : scopeAfterCenteredPureQuotaPair1858 4 4 7 := ⟨hp,hc,hn⟩
  have hC : Cap scopeAfterCenteredPureQuotaPair1858 4 4 7 := fun hu hnext => hc hu hnext.1
  have hq : ¬evenPureQuotaHit1858 4 4 7 := by
    rintro ⟨n,m0,m1,q0,q1,hA,hN⟩
    have hn' := hN.minPairs
    omega
  have hQ : scopeAfterEvenPureQuota1858 4 4 7 := ⟨hP,hC,hq⟩
  have hCQ : Cap scopeAfterEvenPureQuota1858 4 4 7 := fun hu hnext => hC hu hnext.1
  have hnR : ¬ pureNumericRosterHit1858 4 4 7 := by
    rintro ⟨w⟩
    exact (by decide : ¬ 8≤4) w.ha
  exact ⟨hs,⟨hQ,hCQ,hnR⟩,fun hu hnext => hCQ hu hnext.1⟩

#print axioms first_axis_447_live_after_pure_roster1858
end RectangularH3.Backwards107

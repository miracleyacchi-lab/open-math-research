import FirstAxis447NativeLive1858
import FirstAxis447Grid1858
import OfficialPureNumericRoster1858

namespace RectangularH3.Backwards107

def firstAxis447Hit1858 : Scope := fun a b c => (a,b,c) = (4,4,7)

theorem valid_first_axis_447_1858 : Valid firstAxis447Hit1858 := by
  intro a b c _ h
  obtain ⟨ha,hbc⟩ := Prod.mk.inj h
  obtain ⟨hb,hc⟩ := Prod.mk.inj hbc
  subst a; subst b; subst c
  have hr : expected 4 4 7 = 9 := by decide +kernel
  change GridSpan 4 4 7 (expected 4 4 7)
  rw [hr]
  exact FirstAxis4Local1858.grid_4_4_7_1858

abbrev scopeAfterFirstAxis4471858 :=
  afterHit scopeAfterPureNumericRoster1858 firstAxis447Hit1858

theorem official_after_first_axis_447_1858 : H3Exact ↔ Ends scopeAfterFirstAxis4471858 :=
  official_after_pure_numeric_roster_1858.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_first_axis_447_1858)).trans all_iff_ends)

theorem first_axis_447_nonempty_cut1858 :
    Strict 4 4 7 ∧ scopeAfterPureNumericRoster1858 4 4 7 ∧
      Cap scopeAfterPureNumericRoster1858 4 4 7 ∧ ¬scopeAfterFirstAxis4471858 4 4 7 := by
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
  exact ⟨hs,⟨hQ,hCQ,hnR⟩,fun hu hnext => hCQ hu hnext.1,fun h => h.2.2 rfl⟩

#print axioms official_after_first_axis_447_1858
#print axioms first_axis_447_nonempty_cut1858
end RectangularH3.Backwards107

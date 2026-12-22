import FirstAxis101019P4Live2113
import GeneralEvenT2Cut2113
namespace RectangularH3.Backwards107
theorem first_axis_101019_p8_live2113 : Strict 10 10 19 ∧
    scopeAfterEvenT2Shift2113 10 10 19 ∧ Cap scopeAfterEvenT2Shift2113 10 10 19 := by
  obtain ⟨hs,hp,hc⟩ := first_axis_101019_p4_live1949
  have hcap (P : Scope) : Cap P 10 10 19 := fun _ _ => by decide +kernel
  have hn : ¬firstAxis469Hit2033 10 10 19 := by unfold firstAxis469Hit2033; decide +kernel
  have hp5 : scopeAfterFirstAxis4692033 10 10 19 := ⟨hp,hc,hn⟩
  have hn7 : ¬firstAxis7ShortShiftHit2033 10 10 19 := by
    rintro ⟨m,_,hh,_,_⟩
    omega
  have hp6 : scopeAfterFirstAxis7ShortShift2033 10 10 19 := ⟨hp5,hcap _,hn7⟩
  have hr : expected 10 10 19=52 := by decide +kernel
  have hnEven : ¬evenShortShiftHit2033 10 10 19 := by
    rintro ⟨m,_,_,hb,_,hR⟩
    have hm : m=5 := by omega
    subst m
    norm_num [hr] at hR
  have hp7 : scopeAfterEvenShortShift2033 10 10 19 := ⟨hp6,hcap _,hnEven⟩
  have hnT2 : ¬evenT2ShiftHit2113 10 10 19 := by
    rintro ⟨m,_,_,hb,hc,_⟩
    omega
  exact ⟨hs,⟨hp7,hcap _,hnT2⟩,hcap _⟩
#print axioms first_axis_101019_p8_live2113
end RectangularH3.Backwards107

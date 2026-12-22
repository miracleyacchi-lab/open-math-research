import FirstAxis41013P4Live2253
import FirstAxis10BelowSplitCut2113
namespace RectangularH3.Backwards107

theorem first_axis_41013_p12_live2253 :
    Strict 4 10 13 ∧ scopeAfterFirstAxis10BelowSplit2113 4 10 13 ∧
      Cap scopeAfterFirstAxis10BelowSplit2113 4 10 13 := by
  obtain ⟨hs,h4,hc4⟩ := first_axis_41013_p4_live2253
  have hcap (P : Scope) : Cap P 4 10 13 := fun _ _ => by decide +kernel
  have h5 : scopeAfterFirstAxis4692033 4 10 13 := ⟨h4,hc4,by unfold firstAxis469Hit2033; decide⟩
  have n6 : ¬firstAxis7ShortShiftHit2033 4 10 13 := by rintro ⟨m,_,ha,_,_⟩; omega
  have h6 : scopeAfterFirstAxis7ShortShift2033 4 10 13 := ⟨h5,hcap _,n6⟩
  have n7 : ¬evenShortShiftHit2033 4 10 13 := by rintro ⟨m,ha,_,_,_,_⟩; omega
  have h7 : scopeAfterEvenShortShift2033 4 10 13 := ⟨h6,hcap _,n7⟩
  have n8 : ¬evenT2ShiftHit2113 4 10 13 := by rintro ⟨m,ha,_,_,_,_⟩; omega
  have h8 : scopeAfterEvenT2Shift2113 4 10 13 := ⟨h7,hcap _,n8⟩
  have h9 : scopeAfterFirstAxis5562113 4 10 13 := ⟨h8,hcap _,by unfold firstAxis556Hit2113; decide⟩
  have n10 : ¬odd7ShortShiftHit2113 4 10 13 := by rintro ⟨m,_,ha,_,_⟩; omega
  have h10 : scopeAfterOdd7ShortShift2113 4 10 13 := ⟨h9,hcap _,n10⟩
  have n11 : ¬firstAxis9BelowSplitHit2113 4 10 13 := by rintro ⟨m,_,_,ha,_,_⟩; omega
  have h11 : scopeAfterFirstAxis9BelowSplit2113 4 10 13 := ⟨h10,hcap _,n11⟩
  have n12 : ¬firstAxis10BelowSplitHit2113 4 10 13 := by rintro ⟨m,_,_,ha,_,_⟩; omega
  exact ⟨hs,⟨h11,hcap _,n12⟩,hcap _⟩

#print axioms first_axis_41013_p12_live2253
end RectangularH3.Backwards107

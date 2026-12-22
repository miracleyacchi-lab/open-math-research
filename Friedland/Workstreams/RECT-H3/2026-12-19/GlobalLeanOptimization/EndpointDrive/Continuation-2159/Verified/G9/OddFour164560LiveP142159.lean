import OddFour164560LiveP22159
import OddFour164560NoRoster2159
import Odd6ShortShiftCut2159

namespace RectangularH3.Backwards107

theorem odd_four_164560_live_p14_2159 :
    Strict 16 45 60 ∧ scopeAfterOdd6ShortShift2159 16 45 60 ∧
      Cap scopeAfterOdd6ShortShift2159 16 45 60 := by
  obtain ⟨hs,h2,hc2⟩ := first_axis_164560_p2_live2159
  have hr : expected 16 45 60=364 := by decide +kernel
  have hcap (P : Scope) : Cap P 16 45 60 := fun _ _ => by decide +kernel
  have n3 : ¬pureNumericRosterHit1858 16 45 60 := by
    unfold pureNumericRosterHit1858
    rw [hr]
    exact EarlyTransport46.odd_four_164560_no_roster_2159
  have h3 : scopeAfterPureNumericRoster1858 16 45 60 := ⟨h2,hc2,n3⟩
  have h4 : scopeAfterFirstAxis4471858 16 45 60 := ⟨h3,hcap _,by unfold firstAxis447Hit1858; decide⟩
  have h5 : scopeAfterFirstAxis4692033 16 45 60 := ⟨h4,hcap _,by unfold firstAxis469Hit2033; decide⟩
  have n6 : ¬firstAxis7ShortShiftHit2033 16 45 60 := by rintro ⟨m,_,ha,_,_⟩; omega
  have h6 : scopeAfterFirstAxis7ShortShift2033 16 45 60 := ⟨h5,hcap _,n6⟩
  have n7 : ¬evenShortShiftHit2033 16 45 60 := by rintro ⟨m,_,_,hb,_,_⟩; omega
  have h7 : scopeAfterEvenShortShift2033 16 45 60 := ⟨h6,hcap _,n7⟩
  have n8 : ¬evenT2ShiftHit2113 16 45 60 := by rintro ⟨m,_,_,hb,_,_⟩; omega
  have h8 : scopeAfterEvenT2Shift2113 16 45 60 := ⟨h7,hcap _,n8⟩
  have h9 : scopeAfterFirstAxis5562113 16 45 60 := ⟨h8,hcap _,by unfold firstAxis556Hit2113; decide⟩
  have n10 : ¬odd7ShortShiftHit2113 16 45 60 := by rintro ⟨m,_,ha,_,_⟩; omega
  have h10 : scopeAfterOdd7ShortShift2113 16 45 60 := ⟨h9,hcap _,n10⟩
  have n11 : ¬firstAxis9BelowSplitHit2113 16 45 60 := by rintro ⟨m,_,_,ha,_,_⟩; omega
  have h11 : scopeAfterFirstAxis9BelowSplit2113 16 45 60 := ⟨h10,hcap _,n11⟩
  have n12 : ¬firstAxis10BelowSplitHit2113 16 45 60 := by rintro ⟨m,_,_,ha,_,_⟩; omega
  have h12 : scopeAfterFirstAxis10BelowSplit2113 16 45 60 := ⟨h11,hcap _,n12⟩
  have n13 : ¬belowQSymbolicHit2159 16 45 60 := by rintro ⟨h,m,_,_,_,_,_,hb,_⟩; omega
  have h13 : scopeAfterBelowQSymbolic2159 16 45 60 := ⟨h12,hcap _,n13⟩
  have n14 : ¬odd6ShortShiftHit2159 16 45 60 := by rintro ⟨m,_,ha,_,_⟩; omega
  exact ⟨hs,⟨h13,hcap _,n14⟩,hcap _⟩

#print axioms odd_four_164560_live_p14_2159
end RectangularH3.Backwards107

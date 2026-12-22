import Odd5AfterBelowTwoCut2253
import BelowTwoCut2253
import FirstAxis10BelowSplitCut2113
import OddFourShortShiftCut2159
import OfficialAfterBelowQSymbolic2159
import FirstAxis793102P40013
namespace RectangularH3.Backwards107
theorem first_axis_793102_p12_live2253 :
    Strict 7 93 102 ∧ scopeAfterFirstAxis10BelowSplit2113 7 93 102 ∧
      Cap scopeAfterFirstAxis10BelowSplit2113 7 93 102 := by
  obtain ⟨hs,h4,hc4⟩ := first_axis_793102_p4_live2253
  have hcap (P : Scope) : Cap P 7 93 102 := fun _ _ => by decide +kernel
  have h5 : scopeAfterFirstAxis4692033 7 93 102 := ⟨h4,hc4,by unfold firstAxis469Hit2033; decide⟩
  have n6 : ¬firstAxis7ShortShiftHit2033 7 93 102 := by rintro ⟨m,_,ha,hb,hc⟩; omega
  have h6 : scopeAfterFirstAxis7ShortShift2033 7 93 102 := ⟨h5,hcap _,n6⟩
  have n7 : ¬evenShortShiftHit2033 7 93 102 := by rintro ⟨m,ha,_,hb,hc,_⟩; omega
  have h7 : scopeAfterEvenShortShift2033 7 93 102 := ⟨h6,hcap _,n7⟩
  have n8 : ¬evenT2ShiftHit2113 7 93 102 := by rintro ⟨m,ha,_,hb,hc,_⟩; omega
  have h8 : scopeAfterEvenT2Shift2113 7 93 102 := ⟨h7,hcap _,n8⟩
  have h9 : scopeAfterFirstAxis5562113 7 93 102 := ⟨h8,hcap _,by unfold firstAxis556Hit2113; decide⟩
  have n10 : ¬odd7ShortShiftHit2113 7 93 102 := by rintro ⟨m,_,ha,hb,hc⟩; omega
  have h10 : scopeAfterOdd7ShortShift2113 7 93 102 := ⟨h9,hcap _,n10⟩
  have n11 : ¬firstAxis9BelowSplitHit2113 7 93 102 := by rintro ⟨m,_,_,ha,_,_⟩; omega
  have h11 : scopeAfterFirstAxis9BelowSplit2113 7 93 102 := ⟨h10,hcap _,n11⟩
  have n12 : ¬firstAxis10BelowSplitHit2113 7 93 102 := by rintro ⟨m,_,_,ha,_,_⟩; omega
  exact ⟨hs,⟨h11,hcap _,n12⟩,hcap _⟩

#print axioms first_axis_793102_p12_live2253


theorem first_axis_793102_p13_live2253 :
    Strict 7 93 102 ∧ scopeAfterBelowQSymbolic2159 7 93 102 ∧
      Cap scopeAfterBelowQSymbolic2159 7 93 102 := by
  obtain ⟨hs,h12,hc12⟩ := first_axis_793102_p12_live2253
  have hno : ¬belowQSymbolicHit2159 7 93 102 := by
    rintro ⟨h,m,hh,_,_,_,ha,_,_⟩
    omega
  exact ⟨hs,⟨h12,hc12,hno⟩,fun hu hn => hc12 hu hn.1⟩
#print axioms first_axis_793102_p13_live2253

theorem first_axis_793102_p16_live2253 : Strict 7 93 102 ∧ scopeAfterOddFourShortShift2159 7 93 102 ∧
    Cap scopeAfterOddFourShortShift2159 7 93 102 := by
  obtain ⟨hs,h13,hc13⟩ := first_axis_793102_p13_live2253
  have hcap (P : Scope) : Cap P 7 93 102 := fun _ _ => by decide +kernel
  have n14 : ¬odd6ShortShiftHit2159 7 93 102 := by rintro ⟨m,_,_,_,_⟩; omega
  have h14 : scopeAfterOdd6ShortShift2159 7 93 102 := ⟨h13,hc13,n14⟩
  have n15 : ¬oddShortTailHit2159 7 93 102 := by rintro ⟨h,e,m,_,_,_,_,_,_,_,_⟩; omega
  have h15 : scopeAfterOddShortTail2159 7 93 102 := ⟨h14,hcap _,n15⟩
  have n16 : ¬oddFourShortShiftHit2159 7 93 102 := by rintro ⟨h,m,_,_,_,_,_,_⟩; omega
  exact ⟨hs,⟨h15,hcap _,n16⟩,hcap _⟩
#print axioms first_axis_793102_p16_live2253

theorem first_axis_793102_p18_live2253 : Strict 7 93 102 ∧
    scopeAfterBelowTwoSymbolic2253 7 93 102 ∧ Cap scopeAfterBelowTwoSymbolic2253 7 93 102 := by
  obtain ⟨hs,h16,hc16⟩ := first_axis_793102_p16_live2253
  have n17 : ¬fourShortShiftHit2253 7 93 102 := by unfold fourShortShiftHit2253; decide
  have h17 : scopeAfterFourShortShift2253 7 93 102 := ⟨h16,hc16,n17⟩
  have hc17 : Cap scopeAfterFourShortShift2253 7 93 102 := fun hu hi => hc16 hu hi.1
  have n18 : ¬belowTwoSymbolicHit2253 7 93 102 := by rintro ⟨h,m,hh,_,_,_,ha,_,_⟩; omega
  exact ⟨hs,⟨h17,hc17,n18⟩,fun hu hi => hc17 hu hi.1⟩
#print axioms first_axis_793102_p18_live2253

theorem first_axis_793102_p19_live2333 : Strict 7 93 102 ∧ scopeAfterOdd5ShortShift2253 7 93 102 ∧
    Cap scopeAfterOdd5ShortShift2253 7 93 102 := by
  obtain ⟨hs,hp,hc⟩ := first_axis_793102_p18_live2253
  have h18 := hp
  have hc18 := hc
  have n19 : ¬odd5ShortShiftHit2253 7 93 102 := by rintro ⟨m,hm,ha,hb,hc⟩; omega
  exact ⟨hs,⟨h18,hc18,n19⟩,fun hu hi => hc18 hu hi.1⟩

#print axioms first_axis_793102_p19_live2333
end RectangularH3.Backwards107

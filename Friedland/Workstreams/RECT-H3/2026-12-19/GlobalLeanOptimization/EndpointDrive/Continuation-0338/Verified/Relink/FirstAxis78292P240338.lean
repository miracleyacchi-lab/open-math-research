import FirstAxis10BelowSplitCut2113
import FirstAxis78292P40338
import OddFourShortShiftCut2159
import OfficialAfterBelowQSymbolic2159
import Odd5AfterBelowTwoCut2253
import EvenSmallShortCut0058
namespace RectangularH3.Backwards107
theorem first_axis_seven_82_92_p12_live0338 :
    Strict 7 82 92 ∧ scopeAfterFirstAxis10BelowSplit2113 7 82 92 ∧
      Cap scopeAfterFirstAxis10BelowSplit2113 7 82 92 := by
  obtain ⟨hs,h4,hc4⟩ := first_axis_seven_82_92_p4_live0338
  have hcap (P : Scope) : Cap P 7 82 92 := fun _ _ => by decide +kernel
  have h5 : scopeAfterFirstAxis4692033 7 82 92 := ⟨h4,hc4,by unfold firstAxis469Hit2033; decide⟩
  have n6 : ¬firstAxis7ShortShiftHit2033 7 82 92 := by rintro ⟨m,_,ha,_,_⟩; omega
  have h6 : scopeAfterFirstAxis7ShortShift2033 7 82 92 := ⟨h5,hcap _,n6⟩
  have n7 : ¬evenShortShiftHit2033 7 82 92 := by rintro ⟨m,ha,_,_,_,_⟩; omega
  have h7 : scopeAfterEvenShortShift2033 7 82 92 := ⟨h6,hcap _,n7⟩
  have n8 : ¬evenT2ShiftHit2113 7 82 92 := by rintro ⟨m,ha,_,_,_,_⟩; omega
  have h8 : scopeAfterEvenT2Shift2113 7 82 92 := ⟨h7,hcap _,n8⟩
  have h9 : scopeAfterFirstAxis5562113 7 82 92 := ⟨h8,hcap _,by unfold firstAxis556Hit2113; decide⟩
  have n10 : ¬odd7ShortShiftHit2113 7 82 92 := by rintro ⟨m,_,ha,_,_⟩; omega
  have h10 : scopeAfterOdd7ShortShift2113 7 82 92 := ⟨h9,hcap _,n10⟩
  have n11 : ¬firstAxis9BelowSplitHit2113 7 82 92 := by rintro ⟨m,_,_,ha,_,_⟩; omega
  have h11 : scopeAfterFirstAxis9BelowSplit2113 7 82 92 := ⟨h10,hcap _,n11⟩
  have n12 : ¬firstAxis10BelowSplitHit2113 7 82 92 := by rintro ⟨m,_,_,ha,_,_⟩; omega
  exact ⟨hs,⟨h11,hcap _,n12⟩,hcap _⟩

#print axioms first_axis_seven_82_92_p12_live0338


theorem first_axis_seven_82_92_p13_live0338 :
    Strict 7 82 92 ∧ scopeAfterBelowQSymbolic2159 7 82 92 ∧
      Cap scopeAfterBelowQSymbolic2159 7 82 92 := by
  obtain ⟨hs,h12,hc12⟩ := first_axis_seven_82_92_p12_live0338
  have hno : ¬belowQSymbolicHit2159 7 82 92 := by
    rintro ⟨h,m,hh,_,_,_,ha,_,_⟩
    omega
  exact ⟨hs,⟨h12,hc12,hno⟩,fun hu hn => hc12 hu hn.1⟩
#print axioms first_axis_seven_82_92_p13_live0338

theorem first_axis_seven_82_92_p16_live0338 : Strict 7 82 92 ∧ scopeAfterOddFourShortShift2159 7 82 92 ∧
    Cap scopeAfterOddFourShortShift2159 7 82 92 := by
  obtain ⟨hs,h13,hc13⟩ := first_axis_seven_82_92_p13_live0338
  have hcap (P : Scope) : Cap P 7 82 92 := fun _ _ => by decide +kernel
  have n14 : ¬odd6ShortShiftHit2159 7 82 92 := by rintro ⟨m,_,_,_,_⟩; omega
  have h14 : scopeAfterOdd6ShortShift2159 7 82 92 := ⟨h13,hc13,n14⟩
  have n15 : ¬oddShortTailHit2159 7 82 92 := by rintro ⟨h,e,m,_,_,_,_,_,_,_,_⟩; omega
  have h15 : scopeAfterOddShortTail2159 7 82 92 := ⟨h14,hcap _,n15⟩
  have n16 : ¬oddFourShortShiftHit2159 7 82 92 := by rintro ⟨h,m,_,_,_,_,_,_⟩; omega
  exact ⟨hs,⟨h15,hcap _,n16⟩,hcap _⟩
#print axioms first_axis_seven_82_92_p16_live0338

theorem first_axis_seven_82_92_p19_live0338 : Strict 7 82 92 ∧ scopeAfterOdd5ShortShift2253 7 82 92 ∧
    Cap scopeAfterOdd5ShortShift2253 7 82 92 := by
  obtain ⟨hs,h16,hc16⟩ := first_axis_seven_82_92_p16_live0338
  have n17 : ¬fourShortShiftHit2253 7 82 92 := by unfold fourShortShiftHit2253; decide
  have h17 : scopeAfterFourShortShift2253 7 82 92 := ⟨h16,hc16,n17⟩
  have hc17 : Cap scopeAfterFourShortShift2253 7 82 92 := fun hu hi => hc16 hu hi.1
  have n18 : ¬belowTwoSymbolicHit2253 7 82 92 := by rintro ⟨h,m,hh,_,_,_,ha,_,_⟩; omega
  have h18 : scopeAfterBelowTwoSymbolic2253 7 82 92 := ⟨h17,hc17,n18⟩
  have hc18 : Cap scopeAfterBelowTwoSymbolic2253 7 82 92 := fun hu hi => hc17 hu hi.1
  have n19 : ¬odd5ShortShiftHit2253 7 82 92 := by rintro ⟨m,hm,_,hb,hc⟩; omega
  exact ⟨hs,⟨h18,hc18,n19⟩,fun hu hi => hc18 hu hi.1⟩
#print axioms first_axis_seven_82_92_p19_live0338

theorem first_axis_seven_82_92_p21_live0338 : Strict 7 82 92 ∧ scopeAfterOddT2Residual67132253 7 82 92 ∧
    Cap scopeAfterOddT2Residual67132253 7 82 92 := by
  obtain ⟨hs,hp,hc⟩ := first_axis_seven_82_92_p19_live0338
  have hn20 : ¬belowThree15Hit2333 7 82 92 := by
    rintro ⟨m,hm,hM,ha,hb,hc⟩
    omega
  have h20 : scopeAfterBelowThree15_2333 7 82 92 := ⟨hp,hc,hn20⟩
  have hc20 : Cap scopeAfterBelowThree15_2333 7 82 92 := fun hu hi => hc hu hi.1
  have hn21 : ¬oddT2Residual6713Hit2253 7 82 92 := by
    unfold oddT2Residual6713Hit2253
    decide
  exact ⟨hs,⟨h20,hc20,hn21⟩,fun hu hi => hc20 hu hi.1⟩
#print axioms first_axis_seven_82_92_p21_live0338

theorem first_axis_seven_82_92_p22_live0338 : Strict 7 82 92 ∧ scopeAfterOddSevenT42333 7 82 92 ∧
    Cap scopeAfterOddSevenT42333 7 82 92 := by
  obtain ⟨hs,hp,hc⟩ := first_axis_seven_82_92_p21_live0338
  have hn : ¬oddSevenT4Hit2333 7 82 92 := by
    rintro ⟨m,hm,ha,hb,hc⟩
    omega
  exact ⟨hs,⟨hp,hc,hn⟩,fun hu hi => hc hu hi.1⟩

#print axioms first_axis_seven_82_92_p22_live0338

theorem first_axis_seven_82_92_p24_live0338 :
    Strict 7 82 92 ∧ scopeAfterEvenSmallShort0058 7 82 92 ∧
      Cap scopeAfterEvenSmallShort0058 7 82 92 := by
  obtain ⟨hs,hp,hc⟩ := first_axis_seven_82_92_p22_live0338
  have hn23 : ¬firstAxis557Hit0058 7 82 92 := by unfold firstAxis557Hit0058; decide
  have h23 : scopeAfterFirstAxis5570058 7 82 92 := ⟨hp,hc,hn23⟩
  have hc23 : Cap scopeAfterFirstAxis5570058 7 82 92 := fun hu hi => hc hu hi.1
  have hn24 : ¬evenSmallShortHit0058 7 82 92 := by
    rintro ⟨m,hb,h|h⟩ <;> have hh := h.1 <;> omega
  exact ⟨hs,⟨h23,hc23,hn24⟩,fun hu hi => hc23 hu hi.1⟩
#print axioms first_axis_seven_82_92_p24_live0338
end RectangularH3.Backwards107

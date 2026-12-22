import FirstAxis10BelowSplitCut2113
import Five1011P40450
import OddFourShortShiftCut2159
import OfficialAfterBelowQSymbolic2159
import Odd5AfterBelowTwoCut2253
import EvenSmallShortCut0058
namespace RectangularH3.Backwards107
theorem five_10_11_p12_live0450 :
    Strict 5 10 11 ∧ scopeAfterFirstAxis10BelowSplit2113 5 10 11 ∧
      Cap scopeAfterFirstAxis10BelowSplit2113 5 10 11 := by
  obtain ⟨hs,h4,hc4⟩ := five_10_11_p4_live0450
  have hcap (P : Scope) : Cap P 5 10 11 := fun _ _ => by decide +kernel
  have h5 : scopeAfterFirstAxis4692033 5 10 11 := ⟨h4,hc4,by unfold firstAxis469Hit2033; decide⟩
  have n6 : ¬firstAxis7ShortShiftHit2033 5 10 11 := by rintro ⟨m,_,ha,_,_⟩; omega
  have h6 : scopeAfterFirstAxis7ShortShift2033 5 10 11 := ⟨h5,hcap _,n6⟩
  have n7 : ¬evenShortShiftHit2033 5 10 11 := by rintro ⟨m,ha,_,_,_,_⟩; omega
  have h7 : scopeAfterEvenShortShift2033 5 10 11 := ⟨h6,hcap _,n7⟩
  have n8 : ¬evenT2ShiftHit2113 5 10 11 := by rintro ⟨m,ha,_,_,_,_⟩; omega
  have h8 : scopeAfterEvenT2Shift2113 5 10 11 := ⟨h7,hcap _,n8⟩
  have h9 : scopeAfterFirstAxis5562113 5 10 11 := ⟨h8,hcap _,by unfold firstAxis556Hit2113; decide⟩
  have n10 : ¬odd7ShortShiftHit2113 5 10 11 := by rintro ⟨m,_,ha,_,_⟩; omega
  have h10 : scopeAfterOdd7ShortShift2113 5 10 11 := ⟨h9,hcap _,n10⟩
  have n11 : ¬firstAxis9BelowSplitHit2113 5 10 11 := by rintro ⟨m,_,_,ha,_,_⟩; omega
  have h11 : scopeAfterFirstAxis9BelowSplit2113 5 10 11 := ⟨h10,hcap _,n11⟩
  have n12 : ¬firstAxis10BelowSplitHit2113 5 10 11 := by rintro ⟨m,_,_,ha,_,_⟩; omega
  exact ⟨hs,⟨h11,hcap _,n12⟩,hcap _⟩

#print axioms five_10_11_p12_live0450


theorem five_10_11_p13_live0450 :
    Strict 5 10 11 ∧ scopeAfterBelowQSymbolic2159 5 10 11 ∧
      Cap scopeAfterBelowQSymbolic2159 5 10 11 := by
  obtain ⟨hs,h12,hc12⟩ := five_10_11_p12_live0450
  have hno : ¬belowQSymbolicHit2159 5 10 11 := by
    rintro ⟨h,m,hh,_,_,_,ha,_,_⟩
    omega
  exact ⟨hs,⟨h12,hc12,hno⟩,fun hu hn => hc12 hu hn.1⟩
#print axioms five_10_11_p13_live0450

theorem five_10_11_p16_live0450 : Strict 5 10 11 ∧ scopeAfterOddFourShortShift2159 5 10 11 ∧
    Cap scopeAfterOddFourShortShift2159 5 10 11 := by
  obtain ⟨hs,h13,hc13⟩ := five_10_11_p13_live0450
  have hcap (P : Scope) : Cap P 5 10 11 := fun _ _ => by decide +kernel
  have n14 : ¬odd6ShortShiftHit2159 5 10 11 := by rintro ⟨m,_,_,_,_⟩; omega
  have h14 : scopeAfterOdd6ShortShift2159 5 10 11 := ⟨h13,hc13,n14⟩
  have n15 : ¬oddShortTailHit2159 5 10 11 := by rintro ⟨h,e,m,_,_,_,_,_,_,_,_⟩; omega
  have h15 : scopeAfterOddShortTail2159 5 10 11 := ⟨h14,hcap _,n15⟩
  have n16 : ¬oddFourShortShiftHit2159 5 10 11 := by rintro ⟨h,m,_,_,_,_,_,_⟩; omega
  exact ⟨hs,⟨h15,hcap _,n16⟩,hcap _⟩
#print axioms five_10_11_p16_live0450

theorem five_10_11_p19_live0450 : Strict 5 10 11 ∧ scopeAfterOdd5ShortShift2253 5 10 11 ∧
    Cap scopeAfterOdd5ShortShift2253 5 10 11 := by
  obtain ⟨hs,h16,hc16⟩ := five_10_11_p16_live0450
  have n17 : ¬fourShortShiftHit2253 5 10 11 := by unfold fourShortShiftHit2253; decide
  have h17 : scopeAfterFourShortShift2253 5 10 11 := ⟨h16,hc16,n17⟩
  have hc17 : Cap scopeAfterFourShortShift2253 5 10 11 := fun hu hi => hc16 hu hi.1
  have n18 : ¬belowTwoSymbolicHit2253 5 10 11 := by rintro ⟨h,m,hh,_,_,_,ha,_,_⟩; omega
  have h18 : scopeAfterBelowTwoSymbolic2253 5 10 11 := ⟨h17,hc17,n18⟩
  have hc18 : Cap scopeAfterBelowTwoSymbolic2253 5 10 11 := fun hu hi => hc17 hu hi.1
  have n19 : ¬odd5ShortShiftHit2253 5 10 11 := by rintro ⟨m,hm,_,hb,hc⟩; omega
  exact ⟨hs,⟨h18,hc18,n19⟩,fun hu hi => hc18 hu hi.1⟩
#print axioms five_10_11_p19_live0450

theorem five_10_11_p21_live0450 : Strict 5 10 11 ∧ scopeAfterOddT2Residual67132253 5 10 11 ∧
    Cap scopeAfterOddT2Residual67132253 5 10 11 := by
  obtain ⟨hs,hp,hc⟩ := five_10_11_p19_live0450
  have hn20 : ¬belowThree15Hit2333 5 10 11 := by
    rintro ⟨m,hm,hM,ha,hb,hc⟩
    omega
  have h20 : scopeAfterBelowThree15_2333 5 10 11 := ⟨hp,hc,hn20⟩
  have hc20 : Cap scopeAfterBelowThree15_2333 5 10 11 := fun hu hi => hc hu hi.1
  have hn21 : ¬oddT2Residual6713Hit2253 5 10 11 := by
    unfold oddT2Residual6713Hit2253
    decide
  exact ⟨hs,⟨h20,hc20,hn21⟩,fun hu hi => hc20 hu hi.1⟩
#print axioms five_10_11_p21_live0450

theorem five_10_11_p22_live0450 : Strict 5 10 11 ∧ scopeAfterOddSevenT42333 5 10 11 ∧
    Cap scopeAfterOddSevenT42333 5 10 11 := by
  obtain ⟨hs,hp,hc⟩ := five_10_11_p21_live0450
  have hn : ¬oddSevenT4Hit2333 5 10 11 := by
    rintro ⟨m,hm,ha,hb,hc⟩
    omega
  exact ⟨hs,⟨hp,hc,hn⟩,fun hu hi => hc hu hi.1⟩

#print axioms five_10_11_p22_live0450

theorem five_10_11_p24_live0450 :
    Strict 5 10 11 ∧ scopeAfterEvenSmallShort0058 5 10 11 ∧
      Cap scopeAfterEvenSmallShort0058 5 10 11 := by
  obtain ⟨hs,hp,hc⟩ := five_10_11_p22_live0450
  have hn23 : ¬firstAxis557Hit0058 5 10 11 := by unfold firstAxis557Hit0058; decide
  have h23 : scopeAfterFirstAxis5570058 5 10 11 := ⟨hp,hc,hn23⟩
  have hc23 : Cap scopeAfterFirstAxis5570058 5 10 11 := fun hu hi => hc hu hi.1
  have hn24 : ¬evenSmallShortHit0058 5 10 11 := by
    rintro ⟨m,hb,h|h⟩ <;> have hh := h.1 <;> omega
  exact ⟨hs,⟨h23,hc23,hn24⟩,fun hu hi => hc23 hu hi.1⟩
#print axioms five_10_11_p24_live0450
end RectangularH3.Backwards107

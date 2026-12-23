import Noncyclic7914CutP260258
namespace RectangularH3.Backwards107
open ShortPencil.Wide
set_option maxRecDepth 4000

theorem x2_132053_p27_from_p4_0853
    (x2_132053_p4_live0853 : Strict 13 20 53 ∧ scopeAfterFirstAxis4471858 13 20 53 ∧
      Cap scopeAfterFirstAxis4471858 13 20 53) :
    Strict 13 20 53 ∧ scopeAfterNoncyclic79140258 13 20 53 ∧
      Cap scopeAfterNoncyclic79140258 13 20 53 := by
  have x2_132053_p12_live0853 :
      Strict 13 20 53 ∧ scopeAfterFirstAxis10BelowSplit2113 13 20 53 ∧
        Cap scopeAfterFirstAxis10BelowSplit2113 13 20 53 := by
    obtain ⟨hs,h4,hc4⟩ := x2_132053_p4_live0853
    have hcap (P : Scope) : Cap P 13 20 53 := fun _ _ => by decide +kernel
    have h5 : scopeAfterFirstAxis4692033 13 20 53 := ⟨h4,hc4,by unfold firstAxis469Hit2033; decide⟩
    have n6 : ¬firstAxis7ShortShiftHit2033 13 20 53 := by rintro ⟨m,_,ha,_,_⟩; omega
    have h6 : scopeAfterFirstAxis7ShortShift2033 13 20 53 := ⟨h5,hcap _,n6⟩
    have n7 : ¬evenShortShiftHit2033 13 20 53 := by rintro ⟨m,ha,_,_,_,_⟩; omega
    have h7 : scopeAfterEvenShortShift2033 13 20 53 := ⟨h6,hcap _,n7⟩
    have n8 : ¬evenT2ShiftHit2113 13 20 53 := by rintro ⟨m,ha,_,_,_,_⟩; omega
    have h8 : scopeAfterEvenT2Shift2113 13 20 53 := ⟨h7,hcap _,n8⟩
    have h9 : scopeAfterFirstAxis5562113 13 20 53 := ⟨h8,hcap _,by unfold firstAxis556Hit2113; decide⟩
    have n10 : ¬odd7ShortShiftHit2113 13 20 53 := by rintro ⟨m,_,ha,_,_⟩; omega
    have h10 : scopeAfterOdd7ShortShift2113 13 20 53 := ⟨h9,hcap _,n10⟩
    have n11 : ¬firstAxis9BelowSplitHit2113 13 20 53 := by rintro ⟨m,_,_,ha,_,_⟩; omega
    have h11 : scopeAfterFirstAxis9BelowSplit2113 13 20 53 := ⟨h10,hcap _,n11⟩
    have n12 : ¬firstAxis10BelowSplitHit2113 13 20 53 := by rintro ⟨m,_,_,ha,_,_⟩; omega
    exact ⟨hs,⟨h11,hcap _,n12⟩,hcap _⟩
  have x2_132053_p13_live0853 :
      Strict 13 20 53 ∧ scopeAfterBelowQSymbolic2159 13 20 53 ∧
        Cap scopeAfterBelowQSymbolic2159 13 20 53 := by
    obtain ⟨hs,h12,hc12⟩ := x2_132053_p12_live0853
    have hno : ¬belowQSymbolicHit2159 13 20 53 := by
      rintro ⟨h,m,hh,_,_,_,ha,_,_⟩
      omega
    exact ⟨hs,⟨h12,hc12,hno⟩,fun hu hn => hc12 hu hn.1⟩
  have x2_132053_p16_live0853 : Strict 13 20 53 ∧ scopeAfterOddFourShortShift2159 13 20 53 ∧
      Cap scopeAfterOddFourShortShift2159 13 20 53 := by
    obtain ⟨hs,h13,hc13⟩ := x2_132053_p13_live0853
    have hcap (P : Scope) : Cap P 13 20 53 := fun _ _ => by decide +kernel
    have n14 : ¬odd6ShortShiftHit2159 13 20 53 := by rintro ⟨m,_,_,_,_⟩; omega
    have h14 : scopeAfterOdd6ShortShift2159 13 20 53 := ⟨h13,hc13,n14⟩
    have n15 : ¬oddShortTailHit2159 13 20 53 := by rintro ⟨h,e,m,_,_,_,_,_,_,_,_⟩; omega
    have h15 : scopeAfterOddShortTail2159 13 20 53 := ⟨h14,hcap _,n15⟩
    have n16 : ¬oddFourShortShiftHit2159 13 20 53 := by rintro ⟨h,m,_,_,_,_,_,_⟩; omega
    exact ⟨hs,⟨h15,hcap _,n16⟩,hcap _⟩
  have x2_132053_p19_live0853 : Strict 13 20 53 ∧ scopeAfterOdd5ShortShift2253 13 20 53 ∧
      Cap scopeAfterOdd5ShortShift2253 13 20 53 := by
    obtain ⟨hs,h16,hc16⟩ := x2_132053_p16_live0853
    have n17 : ¬fourShortShiftHit2253 13 20 53 := by unfold fourShortShiftHit2253; decide
    have h17 : scopeAfterFourShortShift2253 13 20 53 := ⟨h16,hc16,n17⟩
    have hc17 : Cap scopeAfterFourShortShift2253 13 20 53 := fun hu hi => hc16 hu hi.1
    have n18 : ¬belowTwoSymbolicHit2253 13 20 53 := by rintro ⟨h,m,hh,_,_,_,ha,_,_⟩; omega
    have h18 : scopeAfterBelowTwoSymbolic2253 13 20 53 := ⟨h17,hc17,n18⟩
    have hc18 : Cap scopeAfterBelowTwoSymbolic2253 13 20 53 := fun hu hi => hc17 hu hi.1
    have n19 : ¬odd5ShortShiftHit2253 13 20 53 := by rintro ⟨m,hm,_,hb,hc⟩; omega
    exact ⟨hs,⟨h18,hc18,n19⟩,fun hu hi => hc18 hu hi.1⟩
  have x2_132053_p21_live0853 : Strict 13 20 53 ∧ scopeAfterOddT2Residual67132253 13 20 53 ∧
      Cap scopeAfterOddT2Residual67132253 13 20 53 := by
    obtain ⟨hs,hp,hc⟩ := x2_132053_p19_live0853
    have hn20 : ¬belowThree15Hit2333 13 20 53 := by
      rintro ⟨m,hm,hM,ha,hb,hc⟩
      omega
    have h20 : scopeAfterBelowThree15_2333 13 20 53 := ⟨hp,hc,hn20⟩
    have hc20 : Cap scopeAfterBelowThree15_2333 13 20 53 := fun hu hi => hc hu hi.1
    have hn21 : ¬oddT2Residual6713Hit2253 13 20 53 := by
      unfold oddT2Residual6713Hit2253
      decide
    exact ⟨hs,⟨h20,hc20,hn21⟩,fun hu hi => hc20 hu hi.1⟩
  have x2_132053_p22_live0853 : Strict 13 20 53 ∧ scopeAfterOddSevenT42333 13 20 53 ∧
      Cap scopeAfterOddSevenT42333 13 20 53 := by
    obtain ⟨hs,hp,hc⟩ := x2_132053_p21_live0853
    have hn : ¬oddSevenT4Hit2333 13 20 53 := by
      rintro ⟨m,hm,ha,hb,hc⟩
      omega
    exact ⟨hs,⟨hp,hc,hn⟩,fun hu hi => hc hu hi.1⟩
  have x2_132053_p24_live0853 :
      Strict 13 20 53 ∧ scopeAfterEvenSmallShort0058 13 20 53 ∧
        Cap scopeAfterEvenSmallShort0058 13 20 53 := by
    obtain ⟨hs,hp,hc⟩ := x2_132053_p22_live0853
    have hn23 : ¬firstAxis557Hit0058 13 20 53 := by unfold firstAxis557Hit0058; decide
    have h23 : scopeAfterFirstAxis5570058 13 20 53 := ⟨hp,hc,hn23⟩
    have hc23 : Cap scopeAfterFirstAxis5570058 13 20 53 := fun hu hi => hc hu hi.1
    have hn24 : ¬evenSmallShortHit0058 13 20 53 := by
      rintro ⟨m,hb,h|h⟩ <;> have hh := h.1 <;> omega
    exact ⟨hs,⟨h23,hc23,hn24⟩,fun hu hi => hc23 hu hi.1⟩
  have x2_132053_p26_live0853 :
      Strict 13 20 53 ∧ scopeAfterLowerOddBoundary0225 13 20 53 ∧
        Cap scopeAfterLowerOddBoundary0225 13 20 53 := by
    obtain ⟨hs,hp,hc⟩ := x2_132053_p24_live0853
    have hn : ¬evenOwnerTwoAltHit0143 13 20 53 := by
      rintro ⟨h,m,_,_,ha,_,_,_⟩
      omega
    have hp25 : scopeAfterEvenOwnerTwoAlt0143 13 20 53 := ⟨hp,hc,hn⟩
    have hc25 : Cap scopeAfterEvenOwnerTwoAlt0143 13 20 53 := fun hu hnext=>hc hu hnext.1
    have hn26 : ¬lowerOddBoundaryHit0225 13 20 53 := by
      rintro ⟨h,m,_,he,ha,hb,_⟩
      omega
    exact ⟨hs,⟨hp25,hc25,hn26⟩,fun hu hnext=>hc25 hu hnext.1⟩
  have x2_132053_p27_live0853 :
      Strict 13 20 53 ∧ scopeAfterNoncyclic79140258 13 20 53 ∧ Cap scopeAfterNoncyclic79140258 13 20 53 := by
    obtain ⟨hs,hp,hc⟩ := x2_132053_p26_live0853
    have hn : ¬noncyclic7914Hit0258 13 20 53 := by unfold noncyclic7914Hit0258; decide
    exact ⟨hs,⟨hp,hc,hn⟩,fun hu hi => hc hu hi.1⟩
  exact x2_132053_p27_live0853

#print axioms x2_132053_p27_from_p4_0853
end RectangularH3.Backwards107

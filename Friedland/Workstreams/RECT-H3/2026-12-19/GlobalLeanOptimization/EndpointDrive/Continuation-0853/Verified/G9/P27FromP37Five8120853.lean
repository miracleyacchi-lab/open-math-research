import Noncyclic7914CutP260258
namespace RectangularH3.Backwards107
open ShortPencil.Wide
set_option maxRecDepth 4000

/-- Actual ancestor increment, isolated from the old P37 live point
certificate and the grouped obstruction. These remain explicit. -/
theorem five_8_12_p27_from_p37_0853
    (h37 : Strict 5 8 12 ∧ scopeAfterG29D2425660203 5 8 12 ∧
      Cap scopeAfterG29D2425660203 5 8 12) :
    Strict 5 8 12 ∧ scopeAfterNoncyclic79140258 5 8 12 ∧
      Cap scopeAfterNoncyclic79140258 5 8 12 := by
  have five_8_12_p4_live0853 : Strict 5 8 12 ∧
      scopeAfterFirstAxis4471858 5 8 12 ∧ Cap scopeAfterFirstAxis4471858 5 8 12 := by
    obtain ⟨hs,hp,hc⟩ := h37
    have hD : ¬fixedD242772Hit0203 5 8 12 := by unfold fixedD242772Hit0203; decide +kernel
    have hE : ¬thirdG9EvenWideHitP371300 5 8 12 := by
      rintro ⟨u,q,v,t,_,_,ht,_,_,_,ha,_,_,_,_,_,_,_⟩
      omega
    have hO : ¬thirdG9OddWideHit1444 5 8 12 := by
      rintro ⟨u,q,v,t,_,_,ht,_,_,_,ha,_,_,_,_,_,_,_,_,_⟩
      omega
    have hM : ¬thirdG9MixedHit1702 5 8 12 := by
      rintro ⟨u,q,v,t,_,_,ht,_,_,_,ha,_,_,_,_,_,_,_,_,_⟩
      omega
    have hCent : ¬centered157Hit1818 5 8 12 := by unfold centered157Hit1818; decide +kernel
    have hC (P : Scope) : Cap P 5 8 12 := fun _ _ => by decide +kernel
    have h0 : scopeAfterP38WideG9Centered1571818 5 8 12 :=
      ⟨⟨⟨⟨⟨hp,hc,hD⟩,hC _,hE⟩,hC _,hO⟩,hC _,hM⟩,hC _,hCent⟩
    have h1n : ¬centeredPureQuotaPairHit1858 5 8 12 := by
      unfold centeredPureQuotaPairHit1858; decide +kernel
    have h1 : scopeAfterCenteredPureQuotaPair1858 5 8 12 := ⟨h0,hC _,h1n⟩
    have h2n : ¬evenPureQuotaHit1858 5 8 12 := by
      rintro ⟨n,m0,m1,q0,q1,hA,hN⟩
      have hmin := hN.minPairs
      omega
    have h2 : scopeAfterEvenPureQuota1858 5 8 12 := ⟨h1,hC _,h2n⟩
    have h3n : ¬pureNumericRosterHit1858 5 8 12 := by
      rintro ⟨w⟩
      exact (by decide : ¬8≤5) w.ha
    have h3 : scopeAfterPureNumericRoster1858 5 8 12 := ⟨h2,hC _,h3n⟩
    have h4n : ¬firstAxis447Hit1858 5 8 12 := by unfold firstAxis447Hit1858; decide +kernel
    exact ⟨hs,⟨h3,hC _,h4n⟩,hC _⟩
  have five_8_12_p12_live0853 :
      Strict 5 8 12 ∧ scopeAfterFirstAxis10BelowSplit2113 5 8 12 ∧
        Cap scopeAfterFirstAxis10BelowSplit2113 5 8 12 := by
    obtain ⟨hs,h4,hc4⟩ := five_8_12_p4_live0853
    have hcap (P : Scope) : Cap P 5 8 12 := fun _ _ => by decide +kernel
    have h5 : scopeAfterFirstAxis4692033 5 8 12 := ⟨h4,hc4,by unfold firstAxis469Hit2033; decide⟩
    have n6 : ¬firstAxis7ShortShiftHit2033 5 8 12 := by rintro ⟨m,_,ha,_,_⟩; omega
    have h6 : scopeAfterFirstAxis7ShortShift2033 5 8 12 := ⟨h5,hcap _,n6⟩
    have n7 : ¬evenShortShiftHit2033 5 8 12 := by rintro ⟨m,ha,_,_,_,_⟩; omega
    have h7 : scopeAfterEvenShortShift2033 5 8 12 := ⟨h6,hcap _,n7⟩
    have n8 : ¬evenT2ShiftHit2113 5 8 12 := by rintro ⟨m,ha,_,_,_,_⟩; omega
    have h8 : scopeAfterEvenT2Shift2113 5 8 12 := ⟨h7,hcap _,n8⟩
    have h9 : scopeAfterFirstAxis5562113 5 8 12 := ⟨h8,hcap _,by unfold firstAxis556Hit2113; decide⟩
    have n10 : ¬odd7ShortShiftHit2113 5 8 12 := by rintro ⟨m,_,ha,_,_⟩; omega
    have h10 : scopeAfterOdd7ShortShift2113 5 8 12 := ⟨h9,hcap _,n10⟩
    have n11 : ¬firstAxis9BelowSplitHit2113 5 8 12 := by rintro ⟨m,_,_,ha,_,_⟩; omega
    have h11 : scopeAfterFirstAxis9BelowSplit2113 5 8 12 := ⟨h10,hcap _,n11⟩
    have n12 : ¬firstAxis10BelowSplitHit2113 5 8 12 := by rintro ⟨m,_,_,ha,_,_⟩; omega
    exact ⟨hs,⟨h11,hcap _,n12⟩,hcap _⟩
  have five_8_12_p13_live0853 :
      Strict 5 8 12 ∧ scopeAfterBelowQSymbolic2159 5 8 12 ∧
        Cap scopeAfterBelowQSymbolic2159 5 8 12 := by
    obtain ⟨hs,h12,hc12⟩ := five_8_12_p12_live0853
    have hno : ¬belowQSymbolicHit2159 5 8 12 := by
      rintro ⟨h,m,hh,_,_,_,ha,_,_⟩
      omega
    exact ⟨hs,⟨h12,hc12,hno⟩,fun hu hn => hc12 hu hn.1⟩
  have five_8_12_p16_live0853 : Strict 5 8 12 ∧ scopeAfterOddFourShortShift2159 5 8 12 ∧
      Cap scopeAfterOddFourShortShift2159 5 8 12 := by
    obtain ⟨hs,h13,hc13⟩ := five_8_12_p13_live0853
    have hcap (P : Scope) : Cap P 5 8 12 := fun _ _ => by decide +kernel
    have n14 : ¬odd6ShortShiftHit2159 5 8 12 := by rintro ⟨m,_,_,_,_⟩; omega
    have h14 : scopeAfterOdd6ShortShift2159 5 8 12 := ⟨h13,hc13,n14⟩
    have n15 : ¬oddShortTailHit2159 5 8 12 := by rintro ⟨h,e,m,_,_,_,_,_,_,_,_⟩; omega
    have h15 : scopeAfterOddShortTail2159 5 8 12 := ⟨h14,hcap _,n15⟩
    have n16 : ¬oddFourShortShiftHit2159 5 8 12 := by rintro ⟨h,m,_,_,_,_,_,_⟩; omega
    exact ⟨hs,⟨h15,hcap _,n16⟩,hcap _⟩
  have five_8_12_p19_live0853 : Strict 5 8 12 ∧ scopeAfterOdd5ShortShift2253 5 8 12 ∧
      Cap scopeAfterOdd5ShortShift2253 5 8 12 := by
    obtain ⟨hs,h16,hc16⟩ := five_8_12_p16_live0853
    have n17 : ¬fourShortShiftHit2253 5 8 12 := by unfold fourShortShiftHit2253; decide
    have h17 : scopeAfterFourShortShift2253 5 8 12 := ⟨h16,hc16,n17⟩
    have hc17 : Cap scopeAfterFourShortShift2253 5 8 12 := fun hu hi => hc16 hu hi.1
    have n18 : ¬belowTwoSymbolicHit2253 5 8 12 := by rintro ⟨h,m,hh,_,_,_,ha,_,_⟩; omega
    have h18 : scopeAfterBelowTwoSymbolic2253 5 8 12 := ⟨h17,hc17,n18⟩
    have hc18 : Cap scopeAfterBelowTwoSymbolic2253 5 8 12 := fun hu hi => hc17 hu hi.1
    have n19 : ¬odd5ShortShiftHit2253 5 8 12 := by rintro ⟨m,hm,_,hb,hc⟩; omega
    exact ⟨hs,⟨h18,hc18,n19⟩,fun hu hi => hc18 hu hi.1⟩
  have five_8_12_p21_live0853 : Strict 5 8 12 ∧ scopeAfterOddT2Residual67132253 5 8 12 ∧
      Cap scopeAfterOddT2Residual67132253 5 8 12 := by
    obtain ⟨hs,hp,hc⟩ := five_8_12_p19_live0853
    have hn20 : ¬belowThree15Hit2333 5 8 12 := by
      rintro ⟨m,hm,hM,ha,hb,hc⟩
      omega
    have h20 : scopeAfterBelowThree15_2333 5 8 12 := ⟨hp,hc,hn20⟩
    have hc20 : Cap scopeAfterBelowThree15_2333 5 8 12 := fun hu hi => hc hu hi.1
    have hn21 : ¬oddT2Residual6713Hit2253 5 8 12 := by
      unfold oddT2Residual6713Hit2253
      decide
    exact ⟨hs,⟨h20,hc20,hn21⟩,fun hu hi => hc20 hu hi.1⟩
  have five_8_12_p22_live0853 : Strict 5 8 12 ∧ scopeAfterOddSevenT42333 5 8 12 ∧
      Cap scopeAfterOddSevenT42333 5 8 12 := by
    obtain ⟨hs,hp,hc⟩ := five_8_12_p21_live0853
    have hn : ¬oddSevenT4Hit2333 5 8 12 := by
      rintro ⟨m,hm,ha,hb,hc⟩
      omega
    exact ⟨hs,⟨hp,hc,hn⟩,fun hu hi => hc hu hi.1⟩
  have five_8_12_p24_live0853 :
      Strict 5 8 12 ∧ scopeAfterEvenSmallShort0058 5 8 12 ∧
        Cap scopeAfterEvenSmallShort0058 5 8 12 := by
    obtain ⟨hs,hp,hc⟩ := five_8_12_p22_live0853
    have hn23 : ¬firstAxis557Hit0058 5 8 12 := by unfold firstAxis557Hit0058; decide
    have h23 : scopeAfterFirstAxis5570058 5 8 12 := ⟨hp,hc,hn23⟩
    have hc23 : Cap scopeAfterFirstAxis5570058 5 8 12 := fun hu hi => hc hu hi.1
    have hn24 : ¬evenSmallShortHit0058 5 8 12 := by
      rintro ⟨m,hb,h|h⟩ <;> have hh := h.1 <;> omega
    exact ⟨hs,⟨h23,hc23,hn24⟩,fun hu hi => hc23 hu hi.1⟩
  have five_8_12_p26_live0853 :
      Strict 5 8 12 ∧ scopeAfterLowerOddBoundary0225 5 8 12 ∧
        Cap scopeAfterLowerOddBoundary0225 5 8 12 := by
    obtain ⟨hs,hp,hc⟩ := five_8_12_p24_live0853
    have hn : ¬evenOwnerTwoAltHit0143 5 8 12 := by
      rintro ⟨h,m,_,_,ha,_,_,_⟩
      omega
    have hp25 : scopeAfterEvenOwnerTwoAlt0143 5 8 12 := ⟨hp,hc,hn⟩
    have hc25 : Cap scopeAfterEvenOwnerTwoAlt0143 5 8 12 := fun hu hnext=>hc hu hnext.1
    have hn26 : ¬lowerOddBoundaryHit0225 5 8 12 := by
      rintro ⟨h,m,_,he,ha,hb,_⟩
      omega
    exact ⟨hs,⟨hp25,hc25,hn26⟩,fun hu hnext=>hc25 hu hnext.1⟩
  have five_8_12_p27_live0853 :
      Strict 5 8 12 ∧ scopeAfterNoncyclic79140258 5 8 12 ∧ Cap scopeAfterNoncyclic79140258 5 8 12 := by
    obtain ⟨hs,hp,hc⟩ := five_8_12_p26_live0853
    have hn : ¬noncyclic7914Hit0258 5 8 12 := by unfold noncyclic7914Hit0258; decide
    exact ⟨hs,⟨hp,hc,hn⟩,fun hu hi => hc hu hi.1⟩
  exact five_8_12_p27_live0853

#print axioms five_8_12_p27_from_p37_0853
end RectangularH3.Backwards107

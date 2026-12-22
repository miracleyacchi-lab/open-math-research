import FirstAxis9BelowSplitCut2113
import Band91LiveAfterEvenShortShift2033
namespace RectangularH3.Backwards107

theorem band91_live_after_below9_2113 :
    Strict 13 13 91 ∧ scopeAfterFirstAxis9BelowSplit2113 13 13 91 ∧
      Cap scopeAfterFirstAxis9BelowSplit2113 13 13 91 := by
  obtain ⟨hs,h7,hc7⟩ := band91_live_after_even_short_shift2033
  have hn8 : ¬evenT2ShiftHit2113 13 13 91 := by
    rintro ⟨m,_,_,hb,_,_⟩
    omega
  have hn9 : ¬firstAxis556Hit2113 13 13 91 := by
    unfold firstAxis556Hit2113
    decide +kernel
  have hn10 : ¬odd7ShortShiftHit2113 13 13 91 := by
    rintro ⟨m,_,ha,_,_⟩
    omega
  have hn11 : ¬firstAxis9BelowSplitHit2113 13 13 91 := by
    rintro ⟨m,_,_,ha,_,_⟩
    omega
  have h8 : scopeAfterEvenT2Shift2113 13 13 91 := ⟨h7,hc7,hn8⟩
  have hc8 : Cap scopeAfterEvenT2Shift2113 13 13 91 := fun hu hnext => hc7 hu hnext.1
  have h9 : scopeAfterFirstAxis5562113 13 13 91 := ⟨h8,hc8,hn9⟩
  have hc9 : Cap scopeAfterFirstAxis5562113 13 13 91 := fun hu hnext => hc8 hu hnext.1
  have h10 : scopeAfterOdd7ShortShift2113 13 13 91 := ⟨h9,hc9,hn10⟩
  have hc10 : Cap scopeAfterOdd7ShortShift2113 13 13 91 := fun hu hnext => hc9 hu hnext.1
  exact ⟨hs,⟨h10,hc10,hn11⟩,fun hu hnext => hc10 hu hnext.1⟩

#print axioms band91_live_after_below9_2113
end RectangularH3.Backwards107

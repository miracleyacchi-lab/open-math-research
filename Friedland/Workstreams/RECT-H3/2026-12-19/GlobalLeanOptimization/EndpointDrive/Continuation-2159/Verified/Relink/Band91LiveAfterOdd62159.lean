import Odd6ShortShiftCut2159
import Band91LiveAfterBelow102113
namespace RectangularH3.Backwards107
theorem band91_live_after_odd6_2159 : Strict 13 13 91 ∧
  scopeAfterOdd6ShortShift2159 13 13 91 ∧ Cap scopeAfterOdd6ShortShift2159 13 13 91 := by
  obtain ⟨hs,hp,hc⟩ := band91_live_after_below10_2113
  have hn : ¬belowQSymbolicHit2159 13 13 91 := by
    rintro ⟨h,m,_,_,_,_,_,hb,_⟩
    omega
  have hcap (P : Scope) : Cap P 13 13 91 := fun _ _ => by decide +kernel
  have hP13 : scopeAfterBelowQSymbolic2159 13 13 91 := ⟨hp,hc,hn⟩
  have hn14 : ¬odd6ShortShiftHit2159 13 13 91 := by
    rintro ⟨m,hm,ha,_,_⟩
    omega
  exact ⟨hs,⟨hP13,hcap _,hn14⟩,hcap _⟩
#print axioms band91_live_after_odd6_2159
end RectangularH3.Backwards107

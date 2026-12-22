import BelowTwoCut2253
import Band91LiveAfterOddFour2159
namespace RectangularH3.Backwards107
theorem band91_live_p18_2253 : Strict 13 13 91 ∧
  scopeAfterBelowTwoSymbolic2253 13 13 91 ∧ Cap scopeAfterBelowTwoSymbolic2253 13 13 91 := by
  obtain ⟨hs,hp,hc⟩ := band91_live_after_odd_four2159
  have hn : ¬fourShortShiftHit2253 13 13 91 := by
    intro h
    exact (by decide : ¬13=4) h.1
  have hcap (P : Scope) : Cap P 13 13 91 := fun _ _ => by decide +kernel
  have h17 : scopeAfterFourShortShift2253 13 13 91 := ⟨hp,hc,hn⟩
  have hn18 : ¬belowTwoSymbolicHit2253 13 13 91 := by
    rintro ⟨h,m,_,_,_,_,ha,hb,_⟩
    omega
  exact ⟨hs,⟨h17,hcap _,hn18⟩,hcap _⟩
#print axioms band91_live_p18_2253
end RectangularH3.Backwards107

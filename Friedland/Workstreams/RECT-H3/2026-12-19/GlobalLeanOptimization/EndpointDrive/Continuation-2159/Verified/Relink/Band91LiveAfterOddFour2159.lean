import OddFourShortShiftCut2159
import Band91LiveAfterOddTail2159
namespace RectangularH3.Backwards107
theorem band91_live_after_odd_four2159 : Strict 13 13 91 ∧
  scopeAfterOddFourShortShift2159 13 13 91 ∧ Cap scopeAfterOddFourShortShift2159 13 13 91 := by
  obtain ⟨hs,hp,hc⟩ := band91_live_after_odd_tail2159
  have hn : ¬oddFourShortShiftHit2159 13 13 91 := by
    rintro ⟨h,m,_,_,_,ha,_,_⟩
    omega
  have hcap (P : Scope) : Cap P 13 13 91 := fun _ _ => by decide +kernel
  exact ⟨hs,⟨hp,hc,hn⟩,hcap _⟩
#print axioms band91_live_after_odd_four2159
end RectangularH3.Backwards107

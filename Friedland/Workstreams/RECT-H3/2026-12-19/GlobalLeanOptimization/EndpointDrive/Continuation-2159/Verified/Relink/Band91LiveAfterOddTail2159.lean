import OfficialAfterOddShortTail2159
import Band91LiveAfterOdd62159
namespace RectangularH3.Backwards107
theorem band91_live_after_odd_tail2159 : Strict 13 13 91 ∧
  scopeAfterOddShortTail2159 13 13 91 ∧ Cap scopeAfterOddShortTail2159 13 13 91 := by
  obtain ⟨hs,hp,hc⟩ := band91_live_after_odd6_2159
  have hn : ¬oddShortTailHit2159 13 13 91 := by
    rintro ⟨h,e,m,_,_,_,_,_,_,hb,hc'⟩
    omega
  have hcap (P : Scope) : Cap P 13 13 91 := fun _ _ => by decide +kernel
  exact ⟨hs,⟨hp,hc,hn⟩,hcap _⟩
#print axioms band91_live_after_odd_tail2159
end RectangularH3.Backwards107

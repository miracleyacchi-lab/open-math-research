import Odd5AfterBelowTwoCut2253
import Band91LiveP182253
namespace RectangularH3.Backwards107
theorem band91_live_p19_2253 : Strict 13 13 91 ∧
  scopeAfterOdd5ShortShift2253 13 13 91 ∧ Cap scopeAfterOdd5ShortShift2253 13 13 91 := by
  obtain ⟨hs,hp,hc⟩ := band91_live_p18_2253
  have hn : ¬odd5ShortShiftHit2253 13 13 91 := by
    rintro ⟨m,_,ha,_,_⟩
    omega
  have hcap (P : Scope) : Cap P 13 13 91 := fun _ _ => by decide +kernel
  exact ⟨hs,⟨hp,hc,hn⟩,hcap _⟩
#print axioms band91_live_p19_2253
end RectangularH3.Backwards107

import OddFour164560LiveP142159
import OfficialAfterOddShortTail2159
namespace RectangularH3.Backwards107

theorem odd_four_164560_live_p15_2159 :
    Strict 16 45 60 ∧ scopeAfterOddShortTail2159 16 45 60 ∧
      Cap scopeAfterOddShortTail2159 16 45 60 := by
  obtain ⟨hs,h14,hc14⟩ := odd_four_164560_live_p14_2159
  have hn : ¬oddShortTailHit2159 16 45 60 := by
    rintro ⟨h,e,m,_,he,he',_,_,ha,_,_⟩
    omega
  exact ⟨hs,⟨h14,hc14,hn⟩,fun hu hp => hc14 hu hp.1⟩

#print axioms odd_four_164560_live_p15_2159
end RectangularH3.Backwards107

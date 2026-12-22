import OddShortTailPhysical2159
import OddShortTailRank2159
import OddTail91725P14Live2159
import Odd6ShortShiftCut2159
namespace RectangularH3.Backwards107

def oddShortTailHit2159 : Scope := fun a b c =>
  ∃ h e m : ℕ, 2≤h ∧ 1≤e ∧ e≤3 ∧ h+1≤m ∧
    (h*4+e)*(2*(h*4+e)-3)<(4-e)*(4*m+2*(h*4+e)-1) ∧
    a=h*4+e ∧ b=2*m+1 ∧ c=2*m+(h*4+e)

theorem valid_odd_short_tail2159 : Valid oddShortTailHit2159 := by
  rintro a b c _ ⟨h,e,m,hh,he₀,he₁,hm,hr,rfl,rfl,rfl⟩
  change GridSpan (h*4+e) (2*m+1) (2*m+(h*4+e)) (expected (h*4+e) (2*m+1) (2*m+(h*4+e)))
  rw [(expected_odd_short_tail_2159 hh he₀ he₁).mpr hr]
  exact EarlyTransport46.OddShortTail2159.grid_odd_short_tail2159 hh he₀ hm

abbrev scopeAfterOddShortTail2159 := afterHit scopeAfterOdd6ShortShift2159 oddShortTailHit2159

theorem official_after_odd_short_tail2159 : H3Exact ↔ Ends scopeAfterOddShortTail2159 :=
  official_after_odd6_short_shift2159.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_odd_short_tail2159)).trans all_iff_ends)

theorem odd_short_tail_nonempty2159 : Strict 9 17 25 ∧
    scopeAfterOdd6ShortShift2159 9 17 25 ∧ Cap scopeAfterOdd6ShortShift2159 9 17 25 ∧
      ¬scopeAfterOddShortTail2159 9 17 25 := by
  obtain ⟨hs,hp,hc⟩ := odd_tail_91725_p14_live2159
  refine ⟨hs,hp,hc,fun hx => hx.2.2 ?_⟩
  exact ⟨2,1,8,by decide,by decide,by decide,by decide,by decide,rfl,rfl,rfl⟩
#print axioms valid_odd_short_tail2159
#print axioms official_after_odd_short_tail2159
#print axioms odd_short_tail_nonempty2159
end RectangularH3.Backwards107

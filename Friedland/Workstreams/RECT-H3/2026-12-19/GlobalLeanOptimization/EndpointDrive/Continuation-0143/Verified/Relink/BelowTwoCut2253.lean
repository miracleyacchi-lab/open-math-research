import FourShortCut2253
import BelowTwoPhysical2253
import BelowTwoRank2253

namespace RectangularH3.Backwards107

def belowTwoSymbolicHit2253 : Scope := fun a b c =>
  ∃ h m : ℕ, 2≤h ∧ 2*h+1≤m ∧ m≤h*h+h ∧ (h-1)*(8*h+1)<6*m ∧
    a=4*h+2 ∧ b=2*m ∧ c=2*m+4*h+1

theorem valid_below_two_symbolic2253 : Valid belowTwoSymbolicHit2253 := by
  rintro a b c _ ⟨h,m,hh,hm,hu,hr,rfl,rfl,rfl⟩
  change GridSpan (4*h+2) (2*m) (2*m+4*h+1) (expected (4*h+2) (2*m) (2*m+4*h+1))
  rw [(expected_below_two_symbolic2253 hh hm hu).mpr hr]
  exact EarlyTransport46.grid_below_two_symbolic2253 hh hm hu

abbrev scopeAfterBelowTwoSymbolic2253 := afterHit scopeAfterFourShortShift2253 belowTwoSymbolicHit2253

theorem official_after_below_two_symbolic2253 :
    H3Exact ↔ Ends scopeAfterBelowTwoSymbolic2253 :=
  official_after_four_short_shift2253.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_below_two_symbolic2253)).trans all_iff_ends)

#print axioms valid_below_two_symbolic2253
#print axioms official_after_below_two_symbolic2253
#check official_after_below_two_symbolic2253
end RectangularH3.Backwards107

import FourShortCut2253
import BelowTwoPhysical2253
import BelowTwoRank2253
import BelowE2LiveP162253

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

theorem below_two_symbolic_nonempty2253 :
    Strict 14 18 31 ∧ scopeAfterFourShortShift2253 14 18 31 ∧
      Cap scopeAfterFourShortShift2253 14 18 31 ∧ ¬scopeAfterBelowTwoSymbolic2253 14 18 31 := by
  obtain ⟨hs,hp,hc⟩ := below_e2_141831_p16_live2253
  have hn : ¬fourShortShiftHit2253 14 18 31 := by
    intro h
    exact (by decide : ¬14=4) h.1
  have h17 : scopeAfterFourShortShift2253 14 18 31 := ⟨hp,hc,hn⟩
  have hcap (P : Scope) : Cap P 14 18 31 := fun _ _ => by decide +kernel
  exact ⟨hs,h17,hcap _,fun h => h.2.2 ⟨3,9,by decide,by decide,by decide,by decide,rfl,rfl,rfl⟩⟩

#print axioms valid_below_two_symbolic2253
#print axioms official_after_below_two_symbolic2253
#print axioms below_two_symbolic_nonempty2253
end RectangularH3.Backwards107

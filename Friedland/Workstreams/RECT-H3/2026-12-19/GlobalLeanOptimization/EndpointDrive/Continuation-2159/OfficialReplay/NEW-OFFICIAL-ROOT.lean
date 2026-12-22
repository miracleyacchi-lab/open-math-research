import BelowQPhysical2159
import BelowQRank2159
import BelowQ132032P12Live2159
import FirstAxis10BelowSplitCut2113
namespace RectangularH3.Backwards107

def belowQSymbolicHit2159 : Scope := fun a b c =>
  ∃ h m : ℕ, 2≤h ∧ 2*h+1≤m ∧ m≤2*h*h+2*h ∧ (h-1)*(8*h-1)<5*m ∧
    a=4*h+1 ∧ b=2*m ∧ c=2*m+4*h

theorem valid_below_q_symbolic2159 : Valid belowQSymbolicHit2159 := by
  rintro a b c _ ⟨h,m,hh,hm,hu,hr,rfl,rfl,rfl⟩
  change GridSpan (4*h+1) (2*m) (2*m+4*h) (expected (4*h+1) (2*m) (2*m+4*h))
  rw [(expected_below_q_symbolic_2159 hh hm hu).mpr hr]
  exact EarlyTransport46.grid_below_q_symbolic_2159 hh hm hu

abbrev scopeAfterBelowQSymbolic2159 :=
  afterHit scopeAfterFirstAxis10BelowSplit2113 belowQSymbolicHit2159

theorem official_after_below_q_symbolic2159 : H3Exact ↔ Ends scopeAfterBelowQSymbolic2159 :=
  official_after_first_axis10_below_split2113.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_below_q_symbolic2159)).trans all_iff_ends)

theorem below_q_symbolic_nonempty2159 : Strict 13 20 32 ∧
    scopeAfterFirstAxis10BelowSplit2113 13 20 32 ∧ Cap scopeAfterFirstAxis10BelowSplit2113 13 20 32 ∧
      ¬scopeAfterBelowQSymbolic2159 13 20 32 := by
  obtain ⟨hs,hp,hc⟩ := below_q_132032_p12_live2159
  refine ⟨hs,hp,hc,fun he => he.2.2 ?_⟩
  exact ⟨3,10,by decide,by decide,by decide,by decide,rfl,rfl,rfl⟩
#print axioms valid_below_q_symbolic2159
#print axioms official_after_below_q_symbolic2159
#print axioms below_q_symbolic_nonempty2159
end RectangularH3.Backwards107

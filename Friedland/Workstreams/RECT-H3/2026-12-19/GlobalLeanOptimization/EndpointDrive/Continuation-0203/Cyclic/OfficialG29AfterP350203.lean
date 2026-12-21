import OfficialBandAfterP340027
import CyclicAllLiteralRoot0134

namespace RectangularH3.Backwards107

def fixedG29Hit0203 (a b c : ℕ) : Prop := a=25 ∧ b=47 ∧ c=75

theorem valid_fixed_g29_0203 : Valid fixedG29Hit0203 := by
  intro a b c _ h
  rcases h with ⟨rfl,rfl,rfl⟩
  have he : expected 25 47 75 = 608 := by decide
  change GridSpan 25 47 75 (expected 25 47 75)
  rw [he]
  exact G29OneTarget.grid_g29_literal0134

abbrev scopeAfterG290203 := afterHit scopeAfterBand0027 fixedG29Hit0203

theorem official_after_fixed_g29_0203 : H3Exact ↔ Ends scopeAfterG290203 :=
  official_after_fixed_band_0027.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_fixed_g29_0203)).trans all_iff_ends)

theorem fixed_g29_excluded_0203 : ¬ scopeAfterG290203 25 47 75 :=
  fun h => h.2.2 ⟨rfl,rfl,rfl⟩

#print axioms valid_fixed_g29_0203
#print axioms official_after_fixed_g29_0203
#print axioms fixed_g29_excluded_0203
end RectangularH3.Backwards107

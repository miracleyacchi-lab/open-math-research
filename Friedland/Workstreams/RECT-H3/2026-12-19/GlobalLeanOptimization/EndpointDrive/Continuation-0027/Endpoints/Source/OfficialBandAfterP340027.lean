import OfficialD2SecondPressure0005
import BandLowerGridComplete0027
import Case3aLowRoute

namespace RectangularH3.Backwards107

def fixedBandHit0027 (a b c : ℕ) : Prop := a=13 ∧ b=13 ∧ 92≤c ∧ c≤95

theorem valid_fixed_band_0027 : Valid fixedBandHit0027 := by
  intro a b c _ h
  rcases h with ⟨rfl,rfl,hl,hu⟩
  have hr : expected 13 13 c = 135 := by
    have hc : c = 92 ∨ c = 93 ∨ c = 94 ∨ c = 95 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;> decide
  exact case3a_from_fixed_rank_endpoint hu hr
    BandCoordinate1522.grid_13_13_95_lower0027

abbrev scopeAfterBand0027 := afterHit scopeAfterD2SixEleven0005 fixedBandHit0027

theorem official_after_fixed_band_0027 : H3Exact ↔ Ends scopeAfterBand0027 :=
  official_after_d2_six_eleven_0005.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_fixed_band_0027)).trans all_iff_ends)

/-- The inherited full Cap rules out interior points of this rank plateau.
Thus the update removes exactly the current right endpoint, not four
separately active endpoints. -/
theorem band_hit_on_p34_is_right_0027 {a b c : ℕ}
    (hs : scopeAfterD2SixEleven0005 a b c) (hg : fixedBandHit0027 a b c) :
    (a,b,c)=(13,13,95) := by
  rcases hg with ⟨rfl,rfl,hl,hu⟩
  have hcap : Cap full 13 13 c := by
    have h := hs
    clear hs
    repeat' first | exact h.2.1 | replace h := h.1
  have hcases : c=92 ∨ c=93 ∨ c=94 ∨ c=95 := by omega
  rcases hcases with rfl|rfl|rfl|rfl
  · exact (hcap (by decide) trivial (by decide)).elim
  · exact (hcap (by decide) trivial (by decide)).elim
  · exact (hcap (by decide) trivial (by decide)).elim
  · rfl

theorem band_95_excluded_0027 : ¬ scopeAfterBand0027 13 13 95 :=
  fun h => h.2.2 ⟨rfl,rfl,by decide,le_rfl⟩

#print axioms valid_fixed_band_0027
#print axioms official_after_fixed_band_0027
#print axioms band_95_excluded_0027
#print axioms band_hit_on_p34_is_right_0027
end RectangularH3.Backwards107

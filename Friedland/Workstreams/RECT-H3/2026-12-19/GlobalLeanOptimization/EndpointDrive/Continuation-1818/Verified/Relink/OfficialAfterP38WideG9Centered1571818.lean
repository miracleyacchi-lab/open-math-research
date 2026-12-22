import OfficialAfterP38AllWideG91818
import CenteredPaired157ActualNative1818

namespace RectangularH3.Backwards107

/-- Exact fixed endpoint; no other centered shape is included. -/
def centered157Hit1818 (a b c : ℕ) : Prop := (a,b,c) = (25,76,157)

theorem valid_centered157_1818 : Valid centered157Hit1818 := by
  intro a b c _ h
  unfold centered157Hit1818 at h
  obtain ⟨ha,hbc⟩ := Prod.mk.inj h
  obtain ⟨hb,hc⟩ := Prod.mk.inj hbc
  subst a
  subst b
  subst c
  exact Centered.FloorRoster.NewBandPilot.exactGrid_25_76_157_band

abbrev scopeAfterP38WideG9Centered1571818 :=
  afterHit scopeAfterP38AllWideG91818 centered157Hit1818

theorem official_after_p38_wide_g9_centered157_1818 :
    H3Exact ↔ Ends scopeAfterP38WideG9Centered1571818 :=
  official_after_p38_all_wide_g9_1818.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_centered157_1818)).trans all_iff_ends)

#print axioms valid_centered157_1818
#print axioms official_after_p38_wide_g9_centered157_1818
end RectangularH3.Backwards107

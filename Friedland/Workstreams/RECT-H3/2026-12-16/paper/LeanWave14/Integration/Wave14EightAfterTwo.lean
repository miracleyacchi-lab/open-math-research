import Wave14AfterFourRows
import Wave14EightAfterOne
import ShortSeed8_16_20FinalCached

namespace RectangularH3.SubmissionWave14

abbrev ShortEightAfterTwo : Prop :=
  ∀ b u, (b,u)∈shortEightOpen → (b,u)≠(13,2) → (b,u)≠(16,4) →
    GridSpan 8 b (b+u) (expected 8 b (b+u))

theorem discharge_8_16_20 (rest : ShortEightAfterTwo) : ShortEightAfterOne := by
  intro b u hm h13
  by_cases h : (b,u)=(16,4)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact QuotientBinary.seed_8_16_20
  · exact rest b u hm h13 h

structure LatestOpen : Prop where
  short39 : ShortSeed39
  short70 : ShortSeed70
  shortEight : ShortEightAfterTwo
  shortAbove : SubmissionWave10.ShortSeedsAbove 8
  near : ∀ a b c, Strict a b c → Residual a b c → L a b<c → c≤L a b+4 →
    ¬ FourFirstGap a b c → GridSpan a b c (expected a b c)
  long : ∀ a b c, Strict a b c → Residual a b c → L a b+5≤c →
    GridSpan a b c (expected a b c)

theorem exact_iff_latest : H3Exact ↔ LatestOpen := by
  constructor
  · intro h
    have H := exact_iff_after_four_rows.mp h
    exact ⟨H.short39,H.short70,fun b u hm _ _ => H.shortEight b u hm,H.shortAbove,H.near,H.long⟩
  · intro h
    exact exact_iff_after_four_rows.mpr ⟨h.short39,h.short70,
      discharge_8_13_15 (discharge_8_16_20 h.shortEight),h.shortAbove,h.near,h.long⟩

#print axioms discharge_8_16_20
#print axioms exact_iff_latest
end RectangularH3.SubmissionWave14

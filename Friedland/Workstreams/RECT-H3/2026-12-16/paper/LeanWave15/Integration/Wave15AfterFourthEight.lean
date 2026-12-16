import Wave15AxisRoutes
import Wave15EightAfterFour

namespace RectangularH3.SubmissionWave15
open SubmissionWave14

structure Checkpoint : Prop where
  short39 : ShortSeed39
  short70 : ShortSeed70
  shortEight : ShortEightAfterFour
  shortAbove : SubmissionWave10.ShortSeedsAbove 8
  near : ∀ a b c, Strict a b c → Residual a b c → L a b<c → c≤L a b+4 →
    ¬ FourFirstGap a b c → ¬ SpareCovered a b c → ¬ AxisCovered a b c →
    GridSpan a b c (expected a b c)
  long : ∀ a b c, Strict a b c → Residual a b c → L a b+5≤c →
    ¬ SpareCovered a b c → ¬ AxisCovered a b c → GridSpan a b c (expected a b c)

theorem exact_iff_checkpoint : H3Exact ↔ Checkpoint := by
  constructor
  · intro h
    have H := exact_iff_after_axis.mp h
    refine ⟨H.short39,H.short70,?_,H.shortAbove,H.near,H.long⟩
    intro b u hb
    exact H.shortEight b u (List.mem_cons_of_mem _ hb)
  · intro h
    exact exact_iff_after_axis.mpr ⟨h.short39,h.short70,
      discharge_8_23_26 h.shortEight,h.shortAbove,h.near,h.long⟩

#print axioms exact_iff_checkpoint
end RectangularH3.SubmissionWave15

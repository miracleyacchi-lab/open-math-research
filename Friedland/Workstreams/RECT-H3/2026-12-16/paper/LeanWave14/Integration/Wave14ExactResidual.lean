import Wave14VerifiedHistory
import ShortSevenWithMatching
import Wave14FamilyRoutes
import Wave14NearCover

namespace RectangularH3.SubmissionWave14
open Boundary.Matching

def ShortSeed39 : Prop := GridSpan 7 39 40 130
def ShortSeed70 : Prop := GridSpan 7 70 72 240

structure Residual (a b c : ℕ) : Prop extends SubmissionWave12.LaterResidual a b c where
  unslicedZero : ¬ SlicedZero a b c
  notFourNearCovered : ¬ FourNearCovered a b c

structure Outstanding : Prop where
  short39 : ShortSeed39
  short70 : ShortSeed70
  shortHigh : ∀ a b c, Strict a b c → Residual a b c → c≤L a b → 8≤a →
    GridSpan a b c (expected a b c)
  near : ∀ a b c, Strict a b c → Residual a b c → L a b<c → c≤L a b+4 →
    GridSpan a b c (expected a b c)
  long : ∀ a b c, Strict a b c → Residual a b c → L a b+5≤c →
    GridSpan a b c (expected a b c)

/-- Every field of the previous reduction is now supplied by named, checked
certificates. Only these five explicit obligations remain in this decomposition. -/
theorem exact_iff_outstanding : H3Exact ↔ Outstanding := by
  constructor
  · intro h
    have H := exact_iff_grid.mp h
    have h39 : Strict 7 39 40 := ⟨by decide,by decide,by decide,by decide⟩
    have h70 : Strict 7 70 72 := ⟨by decide,by decide,by decide,by decide⟩
    exact ⟨H _ _ _ h39,H _ _ _ h70,fun a b c hs _ _ _ => H a b c hs,
      fun a b c hs _ _ _ => H a b c hs,fun a b c hs _ _ => H a b c hs⟩
  · intro h
    apply verified_history.mpr
    intro a b c hs hr
    by_cases hz : SlicedZero a b c
    · exact grid_sliced_zero hz
    by_cases h4 : FourNearCovered a b c
    · exact grid_four_near_covered hs h4
    have hRes : Residual a b c := ⟨hr,hz,h4⟩
    by_cases hc : c≤L a b
    · by_cases ha : a≤7
      · exact G59.short_first_le_seven_after_matching G59.seven_matching_route h.short39 h.short70 hs ha hc
      · exact h.shortHigh a b c hs hRes hc (by omega)
    · by_cases hd : c≤L a b+4
      · exact h.near a b c hs hRes (by omega) hd
      · exact h.long a b c hs hRes (by omega)

#print axioms exact_iff_outstanding
end RectangularH3.SubmissionWave14

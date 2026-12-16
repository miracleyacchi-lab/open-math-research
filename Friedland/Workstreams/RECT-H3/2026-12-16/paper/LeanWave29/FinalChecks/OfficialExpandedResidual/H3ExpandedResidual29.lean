import ShortSmallRoster29
import DirectedResidual28

namespace RectangularH3.SubmissionWave29
open SubmissionWave26 SubmissionWave27

/-- Exact equivalence with the directed-gate system. The eight literal
(b,c-b) witnesses concern only the small short-axis component. All three
other geometric branches remain explicit; H3 is not assumed. -/
theorem official_iff_expanded_residual29 :
    H3Exact ↔
      (ShortTenTwelve27 [(92,5), (133,3), (154,1)]
        [(62,3), (69,1), (89,6), (120,4), (139,2)] ∧
        NarrowMinimal26 DirectedGeneral28 12 ∧
        NearMinimal26 DirectedGeneral28 ∧
        LongMinimal26 DirectedGeneral28) :=
  official_target_iff_directed28.trans (and_congr small_refined_iff_eight29 Iff.rfl)

#print axioms official_iff_expanded_residual29
end RectangularH3.SubmissionWave29

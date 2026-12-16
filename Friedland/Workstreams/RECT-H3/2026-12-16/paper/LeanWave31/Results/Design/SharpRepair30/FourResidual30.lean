import Wave27OptimalClosure
import FourSelector30

namespace RectangularH3.SubmissionWave26
open SubmissionWave21 SubmissionWave22 ShortPencil

abbrev DirectedGeneral30 := ConstructedGate27 Steiner.Directed.Certified30

theorem with_directed_gate30 {S : Prop}
    (h : H3Exact ↔ (S ∧ NarrowSteiner22 12 ∧ NearCombined22 ∧ LongCombined22)) :
    H3Exact ↔ (S ∧ NarrowMinimal26 DirectedGeneral30 12 ∧
      NearMinimal26 DirectedGeneral30 ∧ LongMinimal26 DirectedGeneral30) :=
  with_constructed_gate27 (fun _ _ _ hg => Steiner.Directed.certified_grid30 hg) h

theorem official_target_iff_directed30 :
    H3Exact ↔ (SmallRefined21 ∧ NarrowMinimal26 DirectedGeneral30 12 ∧
      NearMinimal26 DirectedGeneral30 ∧ LongMinimal26 DirectedGeneral30) :=
  with_directed_gate30 official_target_iff_combined22

#print axioms with_directed_gate30
#print axioms official_target_iff_directed30
end RectangularH3.SubmissionWave26

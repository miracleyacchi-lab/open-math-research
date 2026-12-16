import Wave27OptimalClosure
import DirectedGeneral28

namespace RectangularH3.SubmissionWave26
open SubmissionWave21 SubmissionWave22 ShortPencil

abbrev DirectedGeneral28 := ConstructedGate27 Steiner.Directed.Certified28

theorem with_directed_gate28 {S : Prop}
    (h : H3Exact ↔ (S ∧ NarrowSteiner22 12 ∧ NearCombined22 ∧ LongCombined22)) :
    H3Exact ↔ (S ∧ NarrowMinimal26 DirectedGeneral28 12 ∧
      NearMinimal26 DirectedGeneral28 ∧ LongMinimal26 DirectedGeneral28) :=
  with_constructed_gate27 (fun _ _ _ hg => Steiner.Directed.certified_grid28 hg) h

theorem official_target_iff_directed28 :
    H3Exact ↔ (SmallRefined21 ∧ NarrowMinimal26 DirectedGeneral28 12 ∧
      NearMinimal26 DirectedGeneral28 ∧ LongMinimal26 DirectedGeneral28) :=
  with_directed_gate28 official_target_iff_combined22

#print axioms with_directed_gate28
#print axioms official_target_iff_directed28
end RectangularH3.SubmissionWave26

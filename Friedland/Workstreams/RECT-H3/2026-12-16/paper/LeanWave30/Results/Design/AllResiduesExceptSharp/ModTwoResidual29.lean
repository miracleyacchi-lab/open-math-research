import Wave27OptimalClosure
import ModTwoGate29

namespace RectangularH3.SubmissionWave26
open SubmissionWave21 SubmissionWave22 ShortPencil

abbrev DirectedGeneral29 := ConstructedGate27 Steiner.Directed.Certified29

theorem with_directed_gate29 {S : Prop}
    (h : H3Exact ↔ (S ∧ NarrowSteiner22 12 ∧ NearCombined22 ∧ LongCombined22)) :
    H3Exact ↔ (S ∧ NarrowMinimal26 DirectedGeneral29 12 ∧
      NearMinimal26 DirectedGeneral29 ∧ LongMinimal26 DirectedGeneral29) :=
  with_constructed_gate27 (fun _ _ _ hg => Steiner.Directed.certified_grid29 hg) h

theorem official_target_iff_directed29 :
    H3Exact ↔ (SmallRefined21 ∧ NarrowMinimal26 DirectedGeneral29 12 ∧
      NearMinimal26 DirectedGeneral29 ∧ LongMinimal26 DirectedGeneral29) :=
  with_directed_gate29 official_target_iff_combined22

#print axioms with_directed_gate29
#print axioms official_target_iff_directed29
end RectangularH3.SubmissionWave26

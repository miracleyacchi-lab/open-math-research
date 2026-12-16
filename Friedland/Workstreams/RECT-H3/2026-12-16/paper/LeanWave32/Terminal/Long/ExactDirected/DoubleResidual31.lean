import Wave27OptimalClosure
import DoubleSelector31

namespace RectangularH3.SubmissionWave26
open SubmissionWave21 SubmissionWave22 ShortPencil

abbrev DirectedGeneral31 := ConstructedGate27 Steiner.Directed.Certified31

theorem with_directed_gate31 {S : Prop}
    (h : H3Exact ↔ (S ∧ NarrowSteiner22 12 ∧ NearCombined22 ∧ LongCombined22)) :
    H3Exact ↔ (S ∧ NarrowMinimal26 DirectedGeneral31 12 ∧
      NearMinimal26 DirectedGeneral31 ∧ LongMinimal26 DirectedGeneral31) :=
  with_constructed_gate27 (fun _ _ _ hg => Steiner.Directed.certified_grid31 hg) h

theorem official_target_iff_directed31 :
    H3Exact ↔ (SmallRefined21 ∧ NarrowMinimal26 DirectedGeneral31 12 ∧
      NearMinimal26 DirectedGeneral31 ∧ LongMinimal26 DirectedGeneral31) :=
  with_directed_gate31 official_target_iff_combined22

#print axioms with_directed_gate31
#print axioms official_target_iff_directed31
end RectangularH3.SubmissionWave26

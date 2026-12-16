import Wave27OptimalClosure
import DirectedGate27

namespace RectangularH3.SubmissionWave26
open SubmissionWave21 SubmissionWave22 ShortPencil

abbrev DirectedGate27 := ConstructedGate27 Steiner.Directed.Certified

theorem with_directed_gate27 {S : Prop}
    (h : H3Exact ↔ (S ∧ NarrowSteiner22 12 ∧ NearCombined22 ∧ LongCombined22)) :
    H3Exact ↔ (S ∧ NarrowMinimal26 DirectedGate27 12 ∧
      NearMinimal26 DirectedGate27 ∧ LongMinimal26 DirectedGate27) :=
  with_constructed_gate27 (fun _ _ _ hg => Steiner.Directed.certified_grid hg) h

theorem official_target_iff_directed27 :
    H3Exact ↔ (SmallRefined21 ∧ NarrowMinimal26 DirectedGate27 12 ∧
      NearMinimal26 DirectedGate27 ∧ LongMinimal26 DirectedGate27) :=
  with_directed_gate27 official_target_iff_combined22

#print axioms with_directed_gate27
#print axioms official_target_iff_directed27
end RectangularH3.SubmissionWave26

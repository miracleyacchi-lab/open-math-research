import Early32Lift
import ShearSelector32

namespace RectangularH3.SubmissionWave26
open SubmissionWave21 SubmissionWave22 ShortPencil

abbrev DirectedGeneral32 := ConstructedGate27 Steiner.Directed.Certified32

theorem with_directed_gate32 {S : Prop}
    (h : H3Exact ↔ (S ∧ NarrowSteiner22 12 ∧ NearCombined22 ∧ LongCombined22)) :
    H3Exact ↔ (S ∧ NarrowMinimal26 DirectedGeneral32 12 ∧
      NearMinimal26 DirectedGeneral32 ∧ LongMinimal26 DirectedGeneral32) :=
  with_constructed_gate27 (fun _ _ _ hg => Steiner.Directed.certified_grid32 hg) h

theorem official_target_iff_directed32 :
    H3Exact ↔ (SmallRefined21 ∧ NarrowMinimal26 DirectedGeneral32 12 ∧
      NearMinimal26 DirectedGeneral32 ∧ LongMinimal26 DirectedGeneral32) :=
  with_directed_gate32 official_target_iff_combined22

#print axioms with_directed_gate32
#print axioms official_target_iff_directed32
end RectangularH3.SubmissionWave26


namespace RectangularH3.SubmissionWave32
open SubmissionWave21 SubmissionWave22 SubmissionWave26 ShortPencil

/-- This keeps all the Wave32 old gates and also permits the new
sheared chart at any later axis in the same critical plateau. -/
abbrev Sheared32 := Gate32 Steiner.Directed.Certified32

theorem with_plateau_shear32 {S : Prop} (e : SmallRefined21 ↔ S) :
    H3Exact ↔ (S ∧ NarrowMinimal26 Sheared32 12 ∧
      NearMinimal26 Sheared32 ∧ LongMinimal26 Sheared32) :=
  official_with_plateau32 (G:=Steiner.Directed.Certified32)
    (fun _ _ _ hg => Steiner.Directed.certified_grid32 hg) e

theorem official_plateau_shear32 :
    H3Exact ↔ (SmallRefined21 ∧ NarrowMinimal26 Sheared32 12 ∧
      NearMinimal26 Sheared32 ∧ LongMinimal26 Sheared32) :=
  with_plateau_shear32 Iff.rfl

#print axioms with_plateau_shear32
#print axioms official_plateau_shear32
end RectangularH3.SubmissionWave32

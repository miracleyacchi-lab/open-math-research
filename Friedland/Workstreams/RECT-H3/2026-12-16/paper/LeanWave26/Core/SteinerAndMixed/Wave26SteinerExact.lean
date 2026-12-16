import Wave26GateResidual
import AllSteinerGate26

namespace RectangularH3.SubmissionWave26
open SubmissionWave22 SubmissionWave21 ShortPencil

/-- A single exact residual gate in place of every Steiner catalog.
The arbitrary short part S and all other earlier gates are preserved. -/
theorem with_all_steiner26 {S : Prop}
    (h : H3Exact ↔ (S ∧ NarrowSteiner22 12 ∧ NearCombined22 ∧ LongCombined22)) :
    H3Exact ↔ (S ∧ NarrowGate26 Steiner.AllSteinerCertified 12 ∧
      NearGate26 Steiner.AllSteinerCertified ∧ LongGate26 Steiner.AllSteinerCertified) :=
  with_gate26 (fun _ _ _ h => Steiner.all_steiner_certified_grid h) h

theorem official_target_iff_all_steiner26 :
    H3Exact ↔ (SmallRefined21 ∧ NarrowGate26 Steiner.AllSteinerCertified 12 ∧
      NearGate26 Steiner.AllSteinerCertified ∧ LongGate26 Steiner.AllSteinerCertified) :=
  with_all_steiner26 official_target_iff_combined22

#print axioms with_all_steiner26
#print axioms official_target_iff_all_steiner26
end RectangularH3.SubmissionWave26

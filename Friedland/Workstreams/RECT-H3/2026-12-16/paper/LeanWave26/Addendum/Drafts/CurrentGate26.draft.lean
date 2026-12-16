import MidPathResult
import FifthGapFull25
import AllSteinerGate26
import Wave26GateResidual

namespace RectangularH3.SubmissionWave26
open SubmissionWave22 ShortPencil OneSided.Many

/-- Three independent reasons to remove a format from the residual obligations. -/
def CheckedGate26 (a b c : Nat) : Prop :=
  Steiner.AllSteinerCertified a b c ∨
    (a,b,c)∈Packet.SplitClip.prior ∨
    (Strict a b c ∧ Fifth.CoversFifthGap a b c)

theorem checked_gate_grid26 (a b c : Nat) (h : CheckedGate26 a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with h|h|⟨hs,h⟩
  · exact Steiner.all_steiner_certified_grid h
  · exact Packet.Path.prior_covered a b c h
  · exact Fifth.covers_fifth_gap_grid hs h

theorem with_checked_gate26 {S : Prop}
    (h : H3Exact ↔ (S ∧ NarrowSteiner22 12 ∧ NearCombined22 ∧ LongCombined22)) :
    H3Exact ↔ (S ∧ NarrowGate26 CheckedGate26 12 ∧
                     NearGate26 CheckedGate26 ∧ LongGate26 CheckedGate26) :=
  with_gate26 checked_gate_grid26 h

#print axioms checked_gate_grid26
#print axioms with_checked_gate26
end RectangularH3.SubmissionWave26

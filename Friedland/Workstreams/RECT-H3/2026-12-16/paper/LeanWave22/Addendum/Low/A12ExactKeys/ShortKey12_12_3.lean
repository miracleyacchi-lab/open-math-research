import ShortDropKey
import FirstAxis12Filtered
import PencilWideGate
import ShortSeed12_12_15FinalCached

namespace RectangularH3.SubmissionWave22
open SubmissionWave15

/-- Definitionally the prior `ShortPencil.Wide.remaining 12 residual12`;
this form avoids importing the global small-axis integration and its
unrelated binary witnesses. -/
abbrev twelvePencilResidual :=
  residual12.filter (fun j => decide (¬ ShortPencil.Wide.Certified 12 j.1 (j.1+j.2)))

abbrev after_12_12_3 := SubmissionWave21.dropKey twelvePencilResidual 12 3

theorem twelve_third_key :
    (∀ b u, (b,u)∈twelvePencilResidual → GridSpan 12 b (b+u) (expected 12 b (b+u))) ↔
    (∀ b u, (b,u)∈after_12_12_3 → GridSpan 12 b (b+u) (expected 12 b (b+u))) :=
  SubmissionWave21.seed_list_drop_iff QuotientBinary.seed_12_12_15

theorem twelve_third_key_count : after_12_12_3.length=69 := by decide +kernel

#print axioms twelve_third_key
#print axioms twelve_third_key_count
end RectangularH3.SubmissionWave22

import FirstAxis10Filtered
import ShortDropKey
import PencilWideGate

namespace RectangularH3.SubmissionWave23
open SubmissionWave15 SubmissionWave21

/-- Definitionally the frozen Wave21 list after both early a=10 seeds.
Only the list and its proved filters are imported here, not the
unrelated wider integration or numerical GridSpan witnesses. -/
abbrev TenPencilStage :=
  (dropKey (dropKey residual10 10 7) 12 6).filter
    (fun j => decide (¬ ShortPencil.Wide.Certified 10 j.1 (j.1+j.2)))

abbrev TenPrior := dropKey (dropKey TenPencilStage 10 1) 10 3

abbrev after_10_10_1_3_4 := dropKey TenPrior 10 4

abbrev after_10_10_1_3_4_and_11_6 := dropKey after_10_10_1_3_4 11 6

#print axioms TenPrior
end RectangularH3.SubmissionWave23

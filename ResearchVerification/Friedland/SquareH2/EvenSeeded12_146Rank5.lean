import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape5
import ResearchVerification.Friedland.SquareH2.PackedBatchedReplay1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_146
open Matrix EvenLiteralCertificate EvenReducedCertificate PackedBatchedReplay1009

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit5 : IsUnit ((EvenReducedCertificate.minor compactLayout reduced5 5
    (by decide : 0 < 847) (by decide : 0 < 146)).map (Int.castRingHom ℂ)) := by
  unfold reduced5
  rw [ReducedCompactFactors.minor_eq compactLayout shapeData5 5
    (by decide : 0 < 847) (by decide : 0 < 146) Y5 Z5]
  packed_batched_unit1009 (ReducedCompactFactors.fastMinor compactLayout shapeData5 5
    (by decide : 0 < 847) (by decide : 0 < 146) Y5 Z5) dim 1408

#print axioms unit5
end ResearchVerification.Friedland.SquareH2.EvenSeeded12_146

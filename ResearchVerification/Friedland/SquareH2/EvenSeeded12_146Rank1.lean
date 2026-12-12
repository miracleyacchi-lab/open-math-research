import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape1
import ResearchVerification.Friedland.SquareH2.PackedBatchedReplay1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_146
open Matrix EvenLiteralCertificate EvenReducedCertificate PackedBatchedReplay1009

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit1 : IsUnit ((EvenReducedCertificate.minor compactLayout reduced1 1
    (by decide : 0 < 847) (by decide : 0 < 146)).map (Int.castRingHom ℂ)) := by
  unfold reduced1
  rw [ReducedCompactFactors.minor_eq compactLayout shapeData1 1
    (by decide : 0 < 847) (by decide : 0 < 146) Y1 Z1]
  packed_batched_unit1009 (ReducedCompactFactors.fastMinor compactLayout shapeData1 1
    (by decide : 0 < 847) (by decide : 0 < 146) Y1 Z1) dim 1508

#print axioms unit1
end ResearchVerification.Friedland.SquareH2.EvenSeeded12_146

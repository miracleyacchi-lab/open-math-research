import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape2
import ResearchVerification.Friedland.SquareH2.PackedBatchedReplay1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_146
open Matrix EvenLiteralCertificate EvenReducedCertificate PackedBatchedReplay1009

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit2 : IsUnit ((EvenReducedCertificate.minor compactLayout reduced2 2
    (by decide : 0 < 847) (by decide : 0 < 146)).map (Int.castRingHom ℂ)) := by
  unfold reduced2
  rw [ReducedCompactFactors.minor_eq compactLayout shapeData2 2
    (by decide : 0 < 847) (by decide : 0 < 146) Y2 Z2]
  packed_batched_unit1009 (ReducedCompactFactors.fastMinor compactLayout shapeData2 2
    (by decide : 0 < 847) (by decide : 0 < 146) Y2 Z2) dim 1556

#print axioms unit2
end ResearchVerification.Friedland.SquareH2.EvenSeeded12_146

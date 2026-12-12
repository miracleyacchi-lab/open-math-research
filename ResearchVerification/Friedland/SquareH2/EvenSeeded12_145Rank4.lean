import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape4
import ResearchVerification.Friedland.SquareH2.PackedBatchedReplay1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_145
open Matrix EvenLiteralCertificate EvenReducedCertificate PackedBatchedReplay1009

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit4 : IsUnit ((EvenReducedCertificate.minor compactLayout reduced4 4
    (by decide : 0 < 841) (by decide : 0 < 145)).map (Int.castRingHom ℂ)) := by
  unfold reduced4
  rw [ReducedCompactFactors.minor_eq compactLayout shapeData4 4
    (by decide : 0 < 841) (by decide : 0 < 145) Y4 Z4]
  packed_batched_unit1009 (ReducedCompactFactors.fastMinor compactLayout shapeData4 4
    (by decide : 0 < 841) (by decide : 0 < 145) Y4 Z4) dim 1642

#print axioms unit4
end ResearchVerification.Friedland.SquareH2.EvenSeeded12_145

import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape3
import ResearchVerification.Friedland.SquareH2.PackedBatchedReplay1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_145
open Matrix EvenLiteralCertificate EvenReducedCertificate PackedBatchedReplay1009

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit3 : IsUnit ((EvenReducedCertificate.minor compactLayout reduced3 3
    (by decide : 0 < 841) (by decide : 0 < 145)).map (Int.castRingHom ℂ)) := by
  unfold reduced3
  rw [ReducedCompactFactors.minor_eq compactLayout shapeData3 3
    (by decide : 0 < 841) (by decide : 0 < 145) Y3 Z3]
  packed_batched_unit1009 (ReducedCompactFactors.fastMinor compactLayout shapeData3 3
    (by decide : 0 < 841) (by decide : 0 < 145) Y3 Z3) dim 1594

#print axioms unit3
end ResearchVerification.Friedland.SquareH2.EvenSeeded12_145

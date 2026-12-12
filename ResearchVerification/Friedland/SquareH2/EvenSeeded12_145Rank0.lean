import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape0
import ResearchVerification.Friedland.SquareH2.PackedBatchedReplay1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_145
open Matrix EvenSeededReduced EvenLiteralCertificate EvenReducedCertificate
open PackedBatchedReplay1009

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit0 : IsUnit ((EvenReducedCertificate.minor
    (layout plan) reduced0 0 (by decide : 0 < 841) (by decide : 0 < 145)).map
      (Int.castRingHom ℂ)) := by
  rw [layout_eq]
  unfold reduced0
  rw [ReducedCompactFactors.minor_eq compactLayout shapeData0 0
    (by decide : 0 < 841) (by decide : 0 < 145) Y0 Z0]
  packed_batched_unit1009 (ReducedCompactFactors.fastMinor compactLayout shapeData0 0
    (by decide : 0 < 841) (by decide : 0 < 145) Y0 Z0) dim 1450

#print axioms unit0
end ResearchVerification.Friedland.SquareH2.EvenSeeded12_145

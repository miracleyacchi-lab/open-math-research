import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_26Shape10
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_26
open Matrix EvenSeededReduced EvenLiteralCertificate EvenReducedCertificate
open PackedUnitReplayTactic1009

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit10 : IsUnit ((EvenReducedCertificate.minor
    (layout plan) reduced10 10 (by decide : 0 < 207) (by decide : 0 < 26)).map
      (Int.castRingHom ℂ)) := by
  rw [layout_eq]
  unfold reduced10
  rw [ReducedCompactFactors.minor_eq compactLayout shapeData10 10
    (by decide : 0 < 207) (by decide : 0 < 26) Y10 Z10]
  packed_unit1009 (ReducedCompactFactors.fastMinor compactLayout shapeData10 10
    (by decide : 0 < 207) (by decide : 0 < 26) Y10 Z10) dim 342

#print axioms unit10
end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_26

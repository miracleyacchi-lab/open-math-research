import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_26Shape6
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_26
open Matrix EvenSeededReduced EvenLiteralCertificate EvenReducedCertificate
open PackedUnitReplayTactic1009

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit6 : IsUnit ((EvenReducedCertificate.minor
    (layout plan) reduced6 6 (by decide : 0 < 207) (by decide : 0 < 26)).map
      (Int.castRingHom ℂ)) := by
  rw [layout_eq]
  unfold reduced6
  rw [ReducedCompactFactors.minor_eq compactLayout shapeData6 6
    (by decide : 0 < 207) (by decide : 0 < 26) Y6 Z6]
  packed_unit1009 (ReducedCompactFactors.fastMinor compactLayout shapeData6 6
    (by decide : 0 < 207) (by decide : 0 < 26) Y6 Z6) dim 392

#print axioms unit6
end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_26

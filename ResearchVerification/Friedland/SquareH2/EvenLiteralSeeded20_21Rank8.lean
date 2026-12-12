import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_21Shape8
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_21
open Matrix EvenSeededReduced EvenLiteralCertificate EvenReducedCertificate
open PackedUnitReplayTactic1009

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit8 : IsUnit ((EvenReducedCertificate.minor
    (layout plan) reduced8 8 (by decide : 0 < 147) (by decide : 0 < 21)).map
      (Int.castRingHom ℂ)) := by
  rw [layout_eq]
  unfold reduced8
  rw [ReducedCompactFactors.minor_eq compactLayout shapeData8 8
    (by decide : 0 < 147) (by decide : 0 < 21) Y8 Z8]
  packed_unit1009 (ReducedCompactFactors.fastMinor compactLayout shapeData8 8
    (by decide : 0 < 147) (by decide : 0 < 21) Y8 Z8) dim 276

#print axioms unit8
end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_21

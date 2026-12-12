import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_28Shape4
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_28
open Matrix EvenSeededReduced EvenLiteralCertificate EvenReducedCertificate
open PackedUnitReplayTactic1009

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit4 : IsUnit ((EvenReducedCertificate.minor
    (layout plan) reduced4 4 (by decide : 0 < 196) (by decide : 0 < 28)).map
      (Int.castRingHom ℂ)) := by
  rw [layout_eq]
  unfold reduced4
  rw [ReducedCompactFactors.minor_eq compactLayout shapeData4 4
    (by decide : 0 < 196) (by decide : 0 < 28) Y4 Z4]
  packed_unit1009 (ReducedCompactFactors.fastMinor compactLayout shapeData4 4
    (by decide : 0 < 196) (by decide : 0 < 28) Y4 Z4) dim 398

#print axioms unit4
end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_28

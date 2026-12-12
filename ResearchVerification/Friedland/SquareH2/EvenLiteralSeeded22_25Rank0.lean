import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25Shape0
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25
open Matrix EvenSeededReduced EvenLiteralCertificate EvenReducedCertificate
open PackedUnitReplayTactic1009

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit0 : IsUnit ((EvenReducedCertificate.minor
    (layout plan) reduced0 0 (by decide : 0 < 197) (by decide : 0 < 25)).map
      (Int.castRingHom ℂ)) := by
  rw [layout_eq]
  unfold reduced0
  rw [ReducedCompactFactors.minor_eq compactLayout shapeData0 0
    (by decide : 0 < 197) (by decide : 0 < 25) Y0 Z0]
  packed_unit1009 (ReducedCompactFactors.fastMinor compactLayout shapeData0 0
    (by decide : 0 < 197) (by decide : 0 < 25) Y0 Z0) dim 400

#print axioms unit0
end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25

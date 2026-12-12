import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_26Shape7
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_26
open Matrix EvenSeededReduced EvenLiteralCertificate EvenReducedCertificate
open PackedUnitReplayTactic1009

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit7 : IsUnit ((EvenReducedCertificate.minor
    (layout plan) reduced7 7 (by decide : 0 < 179) (by decide : 0 < 26)).map
      (Int.castRingHom ℂ)) := by
  rw [layout_eq]
  unfold reduced7
  rw [ReducedCompactFactors.minor_eq compactLayout shapeData7 7
    (by decide : 0 < 179) (by decide : 0 < 26) Y7 Z7]
  packed_unit1009 (ReducedCompactFactors.fastMinor compactLayout shapeData7 7
    (by decide : 0 < 179) (by decide : 0 < 26) Y7 Z7) dim 320

#print axioms unit7
end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_26

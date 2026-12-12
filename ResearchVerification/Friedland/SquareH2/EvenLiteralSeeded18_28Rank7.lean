import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_28Shape7
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_28
open Matrix EvenSeededReduced EvenLiteralCertificate EvenReducedCertificate
open PackedUnitReplayTactic1009

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit7 : IsUnit ((EvenReducedCertificate.minor
    (layout plan) reduced7 7 (by decide : 0 < 196) (by decide : 0 < 28)).map
      (Int.castRingHom ℂ)) := by
  rw [layout_eq]
  unfold reduced7
  rw [ReducedCompactFactors.minor_eq compactLayout shapeData7 7
    (by decide : 0 < 196) (by decide : 0 < 28) Y7 Z7]
  packed_unit1009 (ReducedCompactFactors.fastMinor compactLayout shapeData7 7
    (by decide : 0 < 196) (by decide : 0 < 28) Y7 Z7) dim 360

#print axioms unit7
end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded18_28

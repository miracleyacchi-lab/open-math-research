import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_34Shape2
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_34
open Matrix EvenSeededReduced EvenLiteralCertificate EvenReducedCertificate
open PackedUnitReplayTactic1009

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit2 : IsUnit ((EvenReducedCertificate.minor
    (layout plan) reduced2 2 (by decide : 0 < 269) (by decide : 0 < 34)).map
      (Int.castRingHom ℂ)) := by
  rw [layout_eq]
  unfold reduced2
  rw [ReducedCompactFactors.minor_eq compactLayout shapeData2 2
    (by decide : 0 < 269) (by decide : 0 < 34) Y2 Z2]
  packed_unit1009 (ReducedCompactFactors.fastMinor compactLayout shapeData2 2
    (by decide : 0 < 269) (by decide : 0 < 34) Y2 Z2) dim 526

#print axioms unit2
end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_34

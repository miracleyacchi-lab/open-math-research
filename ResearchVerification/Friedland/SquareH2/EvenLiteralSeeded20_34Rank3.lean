import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_34Shape3
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_34
open Matrix EvenSeededReduced EvenLiteralCertificate EvenReducedCertificate
open PackedUnitReplayTactic1009

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit3 : IsUnit ((EvenReducedCertificate.minor
    (layout plan) reduced3 3 (by decide : 0 < 269) (by decide : 0 < 34)).map
      (Int.castRingHom ℂ)) := by
  rw [layout_eq]
  unfold reduced3
  rw [ReducedCompactFactors.minor_eq compactLayout shapeData3 3
    (by decide : 0 < 269) (by decide : 0 < 34) Y3 Z3]
  packed_unit1009 (ReducedCompactFactors.fastMinor compactLayout shapeData3 3
    (by decide : 0 < 269) (by decide : 0 < 34) Y3 Z3) dim 518

#print axioms unit3
end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded20_34

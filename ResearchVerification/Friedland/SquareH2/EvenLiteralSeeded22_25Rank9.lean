import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25Shape9
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25
open Matrix EvenSeededReduced EvenLiteralCertificate EvenReducedCertificate
open PackedUnitReplayTactic1009

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit9 : IsUnit ((EvenReducedCertificate.minor
    (layout plan) reduced9 9 (by decide : 0 < 197) (by decide : 0 < 25)).map
      (Int.castRingHom ℂ)) := by
  rw [layout_eq]
  unfold reduced9
  rw [ReducedCompactFactors.minor_eq compactLayout shapeData9 9
    (by decide : 0 < 197) (by decide : 0 < 25) Y9 Z9]
  packed_unit1009 (ReducedCompactFactors.fastMinor compactLayout shapeData9 9
    (by decide : 0 < 197) (by decide : 0 < 25) Y9 Z9) dim 374

#print axioms unit9
end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded22_25

import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded16_20Shape1
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009
import ResearchVerification.Friedland.SquareH2.EvenReducedUnits

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded16_20
open Matrix EvenSeededReduced EvenLiteralCertificate EvenReducedCertificate
open PackedUnitReplayTactic1009

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit1 : IsUnit ((EvenReducedCertificate.minor
    (layout plan) reduced1 1 (by decide : 0 < 119) (by decide : 0 < 20)).map
      (Int.castRingHom ℂ)) := by
  rw [layout_eq0]
  unfold reduced1
  rw [ReducedCompactFactors.minor_eq literalLayout0 shapeData1 1
    (by decide : 0 < 119) (by decide : 0 < 20) Y1 Z1]
  packed_unit1009 (ReducedCompactFactors.fastMinor literalLayout0 shapeData1 1
    (by decide : 0 < 119) (by decide : 0 < 20) Y1 Z1) dim 230

#print axioms unit1
end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded16_20

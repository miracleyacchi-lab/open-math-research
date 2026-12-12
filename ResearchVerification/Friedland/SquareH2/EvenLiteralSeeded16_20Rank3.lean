import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded16_20Shape3
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009
import ResearchVerification.Friedland.SquareH2.EvenReducedUnits

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded16_20
open Matrix EvenSeededReduced EvenLiteralCertificate EvenReducedCertificate
open PackedUnitReplayTactic1009

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit3 : IsUnit ((EvenReducedCertificate.minor
    (layout plan) reduced3 3 (by decide : 0 < 119) (by decide : 0 < 20)).map
      (Int.castRingHom ℂ)) := by
  rw [layout_eq0]
  unfold reduced3
  rw [ReducedCompactFactors.minor_eq literalLayout0 shapeData3 3
    (by decide : 0 < 119) (by decide : 0 < 20) Y3 Z3]
  packed_unit1009 (ReducedCompactFactors.fastMinor literalLayout0 shapeData3 3
    (by decide : 0 < 119) (by decide : 0 < 20) Y3 Z3) dim 214

#print axioms unit3
end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded16_20

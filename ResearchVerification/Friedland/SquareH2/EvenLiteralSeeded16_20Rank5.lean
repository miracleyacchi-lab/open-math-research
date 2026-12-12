import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded16_20Shape5
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009
import ResearchVerification.Friedland.SquareH2.EvenReducedUnits

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded16_20
open Matrix EvenSeededReduced EvenLiteralCertificate EvenReducedCertificate
open PackedUnitReplayTactic1009

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit5 : IsUnit ((EvenReducedCertificate.minor
    (layout plan) reduced5 5 (by decide : 0 < 119) (by decide : 0 < 20)).map
      (Int.castRingHom ℂ)) := by
  rw [layout_eq0]
  unfold reduced5
  rw [ReducedCompactFactors.minor_eq literalLayout0 shapeData5 5
    (by decide : 0 < 119) (by decide : 0 < 20) Y5 Z5]
  packed_unit1009 (ReducedCompactFactors.fastMinor literalLayout0 shapeData5 5
    (by decide : 0 < 119) (by decide : 0 < 20) Y5 Z5) dim 236

#print axioms unit5
end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded16_20

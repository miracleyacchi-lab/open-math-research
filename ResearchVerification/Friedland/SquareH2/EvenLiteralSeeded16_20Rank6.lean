import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded16_20Shape6
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009
import ResearchVerification.Friedland.SquareH2.EvenReducedUnits

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded16_20
open Matrix EvenSeededReduced EvenLiteralCertificate EvenReducedCertificate
open PackedUnitReplayTactic1009

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit6 : IsUnit ((EvenReducedCertificate.minor
    (layout plan) reduced6 6 (by decide : 0 < 119) (by decide : 0 < 20)).map
      (Int.castRingHom ℂ)) := by
  rw [layout_eq0]
  unfold reduced6
  rw [ReducedCompactFactors.minor_eq literalLayout0 shapeData6 6
    (by decide : 0 < 119) (by decide : 0 < 20) Y6 Z6]
  packed_unit1009 (ReducedCompactFactors.fastMinor literalLayout0 shapeData6 6
    (by decide : 0 < 119) (by decide : 0 < 20) Y6 Z6) dim 228

#print axioms unit6
end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded16_20

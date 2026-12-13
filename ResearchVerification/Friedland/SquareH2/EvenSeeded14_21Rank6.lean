import ResearchVerification.Friedland.SquareH2.EvenSeeded14_21Shape6
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded14_21
open Matrix EvenSeededReduced EvenLiteralCertificate EvenReducedCertificate
open PackedUnitReplayTactic1009

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit6 : IsUnit ((EvenReducedCertificate.minor
    compactLayout reduced6 6 (by decide : 0 < 115) (by decide : 0 < 21)).map
      (Int.castRingHom ℂ)) := by
  unfold reduced6
  rw [ReducedCompactFactors.minor_eq compactLayout shapeData6 6
    (by decide : 0 < 115) (by decide : 0 < 21) Y6 Z6]
  packed_unit1009 (ReducedCompactFactors.fastMinor compactLayout shapeData6 6
    (by decide : 0 < 115) (by decide : 0 < 21) Y6 Z6) dim 158

#print axioms unit6
end ResearchVerification.Friedland.SquareH2.EvenSeeded14_21

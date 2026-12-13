import ResearchVerification.Friedland.SquareH2.EvenSeeded14_21Shape3
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded14_21
open Matrix EvenSeededReduced EvenLiteralCertificate EvenReducedCertificate
open PackedUnitReplayTactic1009

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit3 : IsUnit ((EvenReducedCertificate.minor
    compactLayout reduced3 3 (by decide : 0 < 115) (by decide : 0 < 21)).map
      (Int.castRingHom ℂ)) := by
  unfold reduced3
  rw [ReducedCompactFactors.minor_eq compactLayout shapeData3 3
    (by decide : 0 < 115) (by decide : 0 < 21) Y3 Z3]
  packed_unit1009 (ReducedCompactFactors.fastMinor compactLayout shapeData3 3
    (by decide : 0 < 115) (by decide : 0 < 21) Y3 Z3) dim 204

#print axioms unit3
end ResearchVerification.Friedland.SquareH2.EvenSeeded14_21

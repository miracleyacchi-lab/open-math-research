import ResearchVerification.Friedland.SquareH2.EvenSeeded14_21Shape5
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded14_21
open Matrix EvenSeededReduced EvenLiteralCertificate EvenReducedCertificate
open PackedUnitReplayTactic1009

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit5 : IsUnit ((EvenReducedCertificate.minor
    compactLayout reduced5 5 (by decide : 0 < 115) (by decide : 0 < 21)).map
      (Int.castRingHom ℂ)) := by
  unfold reduced5
  rw [ReducedCompactFactors.minor_eq compactLayout shapeData5 5
    (by decide : 0 < 115) (by decide : 0 < 21) Y5 Z5]
  packed_unit1009 (ReducedCompactFactors.fastMinor compactLayout shapeData5 5
    (by decide : 0 < 115) (by decide : 0 < 21) Y5 Z5) dim 230

#print axioms unit5
end ResearchVerification.Friedland.SquareH2.EvenSeeded14_21

import ResearchVerification.Friedland.SquareH2.EvenSeeded14_22Shape5
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded14_22
open Matrix EvenSeededReduced EvenLiteralCertificate EvenReducedCertificate
open PackedUnitReplayTactic1009

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit5 : IsUnit ((EvenReducedCertificate.minor
    compactLayout reduced5 5 (by decide : 0 < 121) (by decide : 0 < 22)).map
      (Int.castRingHom ℂ)) := by
  unfold reduced5
  rw [ReducedCompactFactors.minor_eq compactLayout shapeData5 5
    (by decide : 0 < 121) (by decide : 0 < 22) Y5 Z5]
  packed_unit1009 (ReducedCompactFactors.fastMinor compactLayout shapeData5 5
    (by decide : 0 < 121) (by decide : 0 < 22) Y5 Z5) dim 238

#print axioms unit5
end ResearchVerification.Friedland.SquareH2.EvenSeeded14_22

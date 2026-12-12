import ResearchVerification.Friedland.SquareH2.EvenSeeded12_33Shape5
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_33
open Matrix EvenSeededReduced EvenLiteralCertificate EvenReducedCertificate
open PackedUnitReplayTactic1009

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit5 : IsUnit ((EvenReducedCertificate.minor
    compactLayout reduced5 5 (by decide : 0 < 172) (by decide : 0 < 33)).map
      (Int.castRingHom ℂ)) := by
  unfold reduced5
  rw [ReducedCompactFactors.minor_eq compactLayout shapeData5 5
    (by decide : 0 < 172) (by decide : 0 < 33) Y5 Z5]
  packed_unit1009 (ReducedCompactFactors.fastMinor compactLayout shapeData5 5
    (by decide : 0 < 172) (by decide : 0 < 33) Y5 Z5) dim 282

#print axioms unit5
end ResearchVerification.Friedland.SquareH2.EvenSeeded12_33

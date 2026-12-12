import ResearchVerification.Friedland.SquareH2.EvenSeeded12_33Shape0
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_33
open Matrix EvenSeededReduced EvenLiteralCertificate EvenReducedCertificate
open PackedUnitReplayTactic1009

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit0 : IsUnit ((EvenReducedCertificate.minor
    compactLayout reduced0 0 (by decide : 0 < 172) (by decide : 0 < 33)).map
      (Int.castRingHom ℂ)) := by
  unfold reduced0
  rw [ReducedCompactFactors.minor_eq compactLayout shapeData0 0
    (by decide : 0 < 172) (by decide : 0 < 33) Y0 Z0]
  packed_unit1009 (ReducedCompactFactors.fastMinor compactLayout shapeData0 0
    (by decide : 0 < 172) (by decide : 0 < 33) Y0 Z0) dim 330

#print axioms unit0
end ResearchVerification.Friedland.SquareH2.EvenSeeded12_33

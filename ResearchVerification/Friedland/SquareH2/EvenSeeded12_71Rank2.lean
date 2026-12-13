import ResearchVerification.Friedland.SquareH2.EvenSeeded12_71Shape2
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_71
open Matrix EvenSeededReduced EvenLiteralCertificate EvenReducedCertificate
open PackedUnitReplayTactic1009

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit2 : IsUnit ((EvenReducedCertificate.minor
    compactLayout reduced2 2 (by decide : 0 < 398) (by decide : 0 < 71)).map
      (Int.castRingHom ℂ)) := by
  unfold reduced2
  rw [ReducedCompactFactors.minor_eq compactLayout shapeData2 2
    (by decide : 0 < 398) (by decide : 0 < 71) Y2 Z2]
  packed_unit1009 (ReducedCompactFactors.fastMinor compactLayout shapeData2 2
    (by decide : 0 < 398) (by decide : 0 < 71) Y2 Z2) dim 802

#print axioms unit2
end ResearchVerification.Friedland.SquareH2.EvenSeeded12_71

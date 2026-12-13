import ResearchVerification.Friedland.SquareH2.EvenSeeded12_71Shape1
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_71
open Matrix EvenSeededReduced EvenLiteralCertificate EvenReducedCertificate
open PackedUnitReplayTactic1009

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit1 : IsUnit ((EvenReducedCertificate.minor
    compactLayout reduced1 1 (by decide : 0 < 398) (by decide : 0 < 71)).map
      (Int.castRingHom ℂ)) := by
  unfold reduced1
  rw [ReducedCompactFactors.minor_eq compactLayout shapeData1 1
    (by decide : 0 < 398) (by decide : 0 < 71) Y1 Z1]
  packed_unit1009 (ReducedCompactFactors.fastMinor compactLayout shapeData1 1
    (by decide : 0 < 398) (by decide : 0 < 71) Y1 Z1) dim 756

#print axioms unit1
end ResearchVerification.Friedland.SquareH2.EvenSeeded12_71

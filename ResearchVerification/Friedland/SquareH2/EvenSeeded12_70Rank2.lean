import ResearchVerification.Friedland.SquareH2.EvenSeeded12_70Shape2
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_70
open Matrix EvenSeededReduced EvenLiteralCertificate EvenReducedCertificate
open PackedUnitReplayTactic1009

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit2 : IsUnit ((EvenReducedCertificate.minor
    compactLayout reduced2 2 (by decide : 0 < 392) (by decide : 0 < 70)).map
      (Int.castRingHom ℂ)) := by
  unfold reduced2
  rw [ReducedCompactFactors.minor_eq compactLayout shapeData2 2
    (by decide : 0 < 392) (by decide : 0 < 70) Y2 Z2]
  packed_unit1009 (ReducedCompactFactors.fastMinor compactLayout shapeData2 2
    (by decide : 0 < 392) (by decide : 0 < 70) Y2 Z2) dim 652

#print axioms unit2
end ResearchVerification.Friedland.SquareH2.EvenSeeded12_70

import ResearchVerification.Friedland.SquareH2.EvenSeeded12_46Shape3
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_46
open Matrix EvenSeededReduced EvenLiteralCertificate EvenReducedCertificate
open PackedUnitReplayTactic1009

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit3 : IsUnit ((EvenReducedCertificate.minor
    compactLayout reduced3 3 (by decide : 0 < 249) (by decide : 0 < 46)).map
      (Int.castRingHom ℂ)) := by
  unfold reduced3
  rw [ReducedCompactFactors.minor_eq compactLayout shapeData3 3
    (by decide : 0 < 249) (by decide : 0 < 46) Y3 Z3]
  packed_unit1009 (ReducedCompactFactors.fastMinor compactLayout shapeData3 3
    (by decide : 0 < 249) (by decide : 0 < 46) Y3 Z3) dim 502

#print axioms unit3
end ResearchVerification.Friedland.SquareH2.EvenSeeded12_46

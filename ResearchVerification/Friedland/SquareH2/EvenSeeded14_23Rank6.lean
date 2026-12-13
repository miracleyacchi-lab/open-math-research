import ResearchVerification.Friedland.SquareH2.EvenSeeded14_23Shape6
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded14_23
open Matrix EvenSeededReduced EvenLiteralCertificate EvenReducedCertificate
open PackedUnitReplayTactic1009

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit6 : IsUnit ((EvenReducedCertificate.minor
    compactLayout reduced6 6 (by decide : 0 < 128) (by decide : 0 < 23)).map
      (Int.castRingHom ℂ)) := by
  unfold reduced6
  rw [ReducedCompactFactors.minor_eq compactLayout shapeData6 6
    (by decide : 0 < 128) (by decide : 0 < 23) Y6 Z6]
  packed_unit1009 (ReducedCompactFactors.fastMinor compactLayout shapeData6 6
    (by decide : 0 < 128) (by decide : 0 < 23) Y6 Z6) dim 200

#print axioms unit6
end ResearchVerification.Friedland.SquareH2.EvenSeeded14_23

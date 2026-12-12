import ResearchVerification.Friedland.SquareH2.EvenSeeded10_24Shape0
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_24
open Matrix EvenSeededReduced EvenLiteralCertificate EvenReducedCertificate
open PackedUnitReplayTactic1009

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit0 : IsUnit ((EvenReducedCertificate.minor
    (layout plan) reduced0 0 (by decide : 0 < 103) (by decide : 0 < 24)).map
      (Int.castRingHom ℂ)) := by
  rw [layout_eq]
  unfold reduced0
  rw [ReducedCompactFactors.minor_eq compactLayout shapeData0 0
    (by decide : 0 < 103) (by decide : 0 < 24) Y0 Z0]
  packed_unit1009 (ReducedCompactFactors.fastMinor compactLayout shapeData0 0
    (by decide : 0 < 103) (by decide : 0 < 24) Y0 Z0) dim 192

#print axioms unit0
end ResearchVerification.Friedland.SquareH2.EvenSeeded10_24

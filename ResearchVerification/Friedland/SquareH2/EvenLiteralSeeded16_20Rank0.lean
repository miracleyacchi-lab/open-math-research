import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded16_20Shape0
import ResearchVerification.Friedland.SquareH2.PackedUnitReplayTactic1009
import ResearchVerification.Friedland.SquareH2.EvenReducedUnits

/-! The exact rank check is isolated from the failed pilot's shape checks.
All factors and selected columns are defined in Shape0. -/
namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded16_20
open Matrix EvenSeededReduced SquareWidthAnchors EvenLiteralCertificate EvenReducedCertificate
open PackedUnitReplayTactic1009

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit0 : IsUnit ((EvenReducedCertificate.minor
    (layout plan) reduced0 0 (by decide : 0 < 119) (by decide : 0 < 20)).map
      (Int.castRingHom ℂ)) := by
  rw [layout_eq0]
  unfold reduced0
  rw [ReducedCompactFactors.minor_eq literalLayout0 shapeData0 0
    (by decide : 0 < 119) (by decide : 0 < 20) Y0 Z0]
  packed_unit1009 (ReducedCompactFactors.fastMinor literalLayout0 shapeData0 0
    (by decide : 0 < 119) (by decide : 0 < 20) Y0 Z0) dim 240

#print axioms unit0
end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded16_20

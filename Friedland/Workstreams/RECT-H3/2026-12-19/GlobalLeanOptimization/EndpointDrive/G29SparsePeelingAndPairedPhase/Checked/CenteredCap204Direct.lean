import CenteredCap204BenchBase
namespace RectangularH3.Centered.FloorRoster.NewBand26_103_204
open Histogram Packet
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
theorem direct_cap204 : ∀ g : Fin 26, capAt g = true := by decide +kernel
#print axioms direct_cap204
end RectangularH3.Centered.FloorRoster.NewBand26_103_204

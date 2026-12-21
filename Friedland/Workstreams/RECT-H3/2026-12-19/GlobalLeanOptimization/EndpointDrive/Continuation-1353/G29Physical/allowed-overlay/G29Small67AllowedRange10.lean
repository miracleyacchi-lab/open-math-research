import G29Small67AllowedBase

namespace RectangularH3.External.G29.Small67
open RectangularH3.Packet FullPairRoles
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

theorem checked_allowed_range_10 : ∀ t : Fin 192,
    classifyAllowed (Fin.ofNat 2208 (1920+t.val)) := by decide +kernel

end
end RectangularH3.External.G29.Small67

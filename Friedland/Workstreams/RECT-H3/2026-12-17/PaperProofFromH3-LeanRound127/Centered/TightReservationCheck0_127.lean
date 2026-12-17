import TightReservationRaw127
namespace CenteredTightReservedRaw
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem group0 : ∀ i : Fin 5, valid (0 + i.val) = true := by decide +kernel
#print axioms group0
end CenteredTightReservedRaw

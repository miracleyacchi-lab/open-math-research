import FivePacketPlanB41W106
import ThirdCanonicalActualPacketWidth103
namespace RectangularH3.EarlyTransport46.FivePacket106.B41
open scoped BigOperators
open Packet
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
theorem grid : GridSpan 5 41 47 106 := by
  let roster : (Σ i : Fin 5, Fin (M i)) ≃ Fin 106 := (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; decide +kernel))
  refine grid_of_actual_width_canonical_plan103 (by decide +kernel) M roster d Q w plan
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro g j p hg
  subst g
  revert p
  refine Fin.cases ?_ ?_ j
  · change ∀ p : P0, size0 p ≤ 47-(M (target0 p)+M ((finRotate 5).symm (target0 p)))
    decide +kernel
  · intro j
    refine Fin.cases ?_ (fun q => q.elim0) j
    change ∀ p : P1, size1 p ≤ 47-(M (target1 p)+M ((finRotate 5).symm (target1 p)))
    decide +kernel
#print axioms grid
end RectangularH3.EarlyTransport46.FivePacket106.B41

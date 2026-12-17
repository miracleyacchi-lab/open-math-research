import FifthPrefixPlanA11B94W106
open scoped BigOperators
open RectangularH3 RectangularH3.EarlyTransport46 Packet
namespace RectangularH3.EarlyTransport46.LayerPacket106.A11B94
theorem grid : GridSpan 11 94 106 525 := by
  let roster : (Σ i : Fin 11, Fin (M i)) ≃ Fin 525 := (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; decide +kernel))
  exact grid_of_canonical_pure_physical_plan101 (a := 11) (b := 94) (c := 106) (r := 525) (by decide +kernel) M roster d Q w plan
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms grid
end RectangularH3.EarlyTransport46.LayerPacket106.A11B94

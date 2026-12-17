import FifthPrefixPlanA11B85W106
open scoped BigOperators
open RectangularH3 RectangularH3.EarlyTransport46 Packet
namespace RectangularH3.EarlyTransport46.LayerPacket106.A11B85
theorem grid : GridSpan 11 85 97 475 := by
  let roster : (Σ i : Fin 11, Fin (M i)) ≃ Fin 475 := (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; decide +kernel))
  exact grid_of_canonical_pure_physical_plan101 (a := 11) (b := 85) (c := 97) (r := 475) (by decide +kernel) M roster d Q w plan
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms grid
end RectangularH3.EarlyTransport46.LayerPacket106.A11B85

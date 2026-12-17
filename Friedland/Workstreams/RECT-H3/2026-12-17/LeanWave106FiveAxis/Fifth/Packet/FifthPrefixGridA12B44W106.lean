import FifthPrefixPlanA12B44W106
open scoped BigOperators
open RectangularH3 RectangularH3.EarlyTransport46 Packet
namespace RectangularH3.EarlyTransport46.LayerPacket106.A12B44
theorem grid : GridSpan 12 44 57 272 := by
  let roster : (Σ i : Fin 12, Fin (M i)) ≃ Fin 272 := (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; decide +kernel))
  exact grid_of_canonical_pure_physical_plan101 (a := 12) (b := 44) (c := 57) (r := 272) (by decide +kernel) M roster d Q w plan
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms grid
end RectangularH3.EarlyTransport46.LayerPacket106.A12B44

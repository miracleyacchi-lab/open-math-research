import TightReservationBridge127
import TightReservationCheck0_127
import TightReservationCheck1_127
import TightReservationCheck2_127
import TightReservationCheck3_127
import TightReservationCheck4_127

namespace RectangularH3.Centered.Tight.Reservation

theorem all_guards (g : A) : CenteredTightReservedRaw.valid g.val = true := by
  have hg := g.isLt
  by_cases h₀ : g.val < 5
  · simpa only [Nat.zero_add] using CenteredTightReservedRaw.group0 ⟨g.val,h₀⟩
  by_cases h₁ : g.val < 10
  · have he : 5 + (g.val - 5) = g.val := by omega
    simpa only [he] using CenteredTightReservedRaw.group1 ⟨g.val-5,by omega⟩
  by_cases h₂ : g.val < 15
  · have he : 10 + (g.val - 10) = g.val := by omega
    simpa only [he] using CenteredTightReservedRaw.group2 ⟨g.val-10,by omega⟩
  by_cases h₃ : g.val < 20
  · have he : 15 + (g.val - 15) = g.val := by omega
    simpa only [he] using CenteredTightReservedRaw.group3 ⟨g.val-15,by omega⟩
  have he : 20 + (g.val - 20) = g.val := by omega
  simpa only [he] using CenteredTightReservedRaw.group4 ⟨g.val-20,by omega⟩

theorem centered_25_25_89_without_padded_certificate :
    GridSpan 25 25 89 (expected 25 25 89) := grid_of_raw_reservations all_guards

#print axioms all_guards
#print axioms centered_25_25_89_without_padded_certificate
end RectangularH3.Centered.Tight.Reservation

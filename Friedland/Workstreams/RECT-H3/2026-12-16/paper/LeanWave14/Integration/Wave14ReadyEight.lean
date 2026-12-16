import SeedRouteBase
import QuotientSound
import QuotGF2Data8_10_13
import B9Band8_10_20

namespace RectangularH3.ShortPlateau
open QuotientBinary
theorem span_8_10_13 : SpanAt 8 10 13 :=
  complex_of_grid (quotient_grid (by decide) Q8_10_13_old Q8_10_13_proj)

theorem every_eight_gap_three_easy {b : ℕ} (hb : 8≤b)
    (hE : EasyWidth 8 b 3 (expected 8 b (b+3))) :
    GridSpan 8 b (b+3) (expected 8 b (b+3)) := by
  apply from_ready_easy_seeds (by decide) hb (by decide) hE
  intro e t he ht _ hE'
  dsimp only
  intro _
  rcases he with rfl|rfl
  · have ht₂ : t≤29 := by
      have h : expected 8 8 (8+3)=29 := by decide +kernel
      omega
    have htl : 28≤t := by unfold EasyWidth at hE'; omega
    rcases (show t=28 ∨ t=29 by omega) with rfl|rfl
    · exact span_8_10_13
    · exact complex_of_grid (grid_through_eight 8 8 11 (by constructor <;> decide) (by decide))
  · have ht₂ : t≤32 := by
      have h : expected 8 (8+1) ((8+1)+3)=32 := by decide +kernel
      omega
    have htl : 32≤t := by unfold EasyWidth at hE'; omega
    have eq : t=32 := by omega
    subst t
    exact complex_of_grid (Binary.grid_band_8_9_10_20 (c:=12) (by constructor <;> decide) (by decide) (by decide))

#print axioms every_eight_gap_three_easy
end RectangularH3.ShortPlateau

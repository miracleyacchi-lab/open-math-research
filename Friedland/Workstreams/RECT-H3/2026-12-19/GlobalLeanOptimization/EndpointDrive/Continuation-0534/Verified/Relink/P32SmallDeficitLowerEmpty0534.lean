import FiveBottomClosed0450
import P26LowerClampOnlyFive0258
namespace RectangularH3.Backwards107

/-- The exact old P26 family already proves that all small widths and a=4
are excluded on the lower-clamped rank-top. P32 closes the remaining
unbounded family without repeating a single block-star certificate. -/
theorem no_lower_clamp_small_deficit_p32_all0534 {a b c : ℕ}
    (hs : Strict a b c) (hSmall : deficit a b c≤3*b)
    (hTop : c=smallRankHigh0225 a b (expected a b c))
    (hLo : smallRankLow0225 a b (expected a b c)=b+1) :
    ¬scopeAfterEvenFiveBottom0450 a b c := by
  intro hp
  have h26 : scopeAfterLowerOddBoundary0225 a b c := hp.1.1.1.1.1.1
  obtain ⟨rfl,hb,hc⟩ := p26_top_lower_clamped_actual_family0258 hs hSmall hTop hLo h26
  exact no_five_bottom_p32_0450 hb hc hp

#print axioms no_lower_clamp_small_deficit_p32_all0534
end RectangularH3.Backwards107

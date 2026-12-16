import ActualGrid28
import ActualBudget28

/-! Unconditional long even-rank endpoint. The grid is the literal grid
of Target, with factors chosen once before quantifying over targets. -/
namespace RectangularH3.Four.Bins.Shape.Opposite

theorem even_long (b c : ℕ) (hb : 4≤b) (hg : b+3≤c) (hu : c≤3*(b-1))
    (he : expected 4 b c % 2 = 0) : GridSpan 4 b c (expected 4 b c) := by
  let m := expected 4 b c/2
  have hr : expected 4 b c=2*m := by unfold m;omega
  obtain ⟨D,k,l,hl,hm,hB,hM,hd,hC,lo,hi⟩ := exact_budget b c m hb hg hu hr
  rw [hr,hC]
  exact grid_bins hl hm hB hM hd lo hi

#print axioms even_long
end RectangularH3.Four.Bins.Shape.Opposite

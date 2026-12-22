import HigherActualT0Grid1759Light1828Relink1328
import HigherActualWideSqrtInputs1828

namespace RectangularH3.LowDeficit
open RectangularH3.SharedSpine RectangularH3.SharedSpine.Literal

/-- All numerical budgets, actual marked geometry and static charge are
supplied for the original wide square-root branch. -/
theorem higher_actual_wide_sqrt_grid1759
    {a b c : ℕ} (hs : Strict a b c) (hb : 350 ≤ b)
    (hE : 2*b < deficit a b c) (hQ : 4*deficit a b c < 5*L a b)
    (hGap : let f : ℚ := (deficit a b c - L a b : ℕ); (L a b:ℚ) < f^2-2*f) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨k,n,B,hka,hbB,hp,hkT,hCap,hE2,hE3,hRoom,hPos,hBound,hEc,hOpp⟩ :=
    higher_actual_wide_sqrt_inputs1828 hs hb hE hQ hGap
  exact higher_actual_t0_grid1759 hs hka hbB hp hkT hCap hE2 hE3 hRoom hPos hBound hEc hOpp

#print axioms higher_actual_wide_sqrt_grid1759
end RectangularH3.LowDeficit

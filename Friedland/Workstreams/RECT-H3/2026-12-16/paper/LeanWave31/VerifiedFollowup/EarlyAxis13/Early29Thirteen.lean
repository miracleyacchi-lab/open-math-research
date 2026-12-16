import Early29Lift
import Early29Reg13
import EarlyOrbit13_18_30Grid
import EarlyOrbit13_24_26Grid

namespace RectangularH3.Middle29.Early
open SplitBatch27.Upper35

/-- The two non-splitting keys are discharged by genuine tangent certificates,
not via any extrapolation along a rank interval. -/
theorem thirteen {b : ℕ} (w : Wing 13 b) : ShortEnds 13 b := by
  apply short_row w covered13
  intro c _ _ hmem
  have hb := w.2.2.2
  simp only [rest13,List.mem_cons,List.not_mem_nil,or_false,code] at hmem
  rcases hmem with h | h
  · have h₁ : b = 24 := by omega
    have h₂ : c = 26 := by omega
    subst b c
    exact OrbitFixed28.char_grid_13_24_26
  · have h₁ : b = 18 := by omega
    have h₂ : c = 30 := by omega
    subst b c
    exact OrbitFixed28.char_grid_13_18_30

theorem thirteen_early_grid {b c : ℕ} (hs : Strict 13 b c) (hb : b ≤ 64)
    (he : c ≤ L 13 b + 4) : GridSpan 13 b c (expected 13 b c) := by
  by_cases hq : simple 13 b c = true
  · exact simple_grid hs hq
  by_cases hw : ShortPencil.Wide.Certified 13 b c
  · exact ShortPencil.Wide.certified_grid hw
  exact thirteen ⟨by decide,by decide,hs.ordered₁,hb⟩ c hs he (Bool.eq_false_iff.mpr hq) hw

#print axioms thirteen
#print axioms thirteen_early_grid
end RectangularH3.Middle29.Early

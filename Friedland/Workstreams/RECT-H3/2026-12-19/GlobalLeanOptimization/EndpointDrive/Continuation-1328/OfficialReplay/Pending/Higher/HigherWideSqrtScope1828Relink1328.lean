import HigherActualWideSqrtGridNarrow1828Light1828Relink1328

namespace RectangularH3.Backwards107

/-- The wide square-root hit in natural-number scope notation. Using
L+2f<f² avoids an implicit choice of subtraction in the predicate. -/
def higherWideSqrtHit1828 (a b c : ℕ) : Prop :=
  let f := deficit a b c - L a b
  350 ≤ b ∧ 2*b < deficit a b c ∧ 4*deficit a b c < 5*L a b ∧
    L a b + 2*f < f^2

theorem higher_wide_sqrt_hit_grid1828 {a b c : ℕ} (hs : Strict a b c)
    (hh : higherWideSqrtHit1828 a b c) : GridSpan a b c (expected a b c) := by
  rcases hh with ⟨hb,hE,hQ,hGap⟩
  let f := deficit a b c - L a b
  have hQgap : (L a b:ℚ) + 2*(f:ℚ) < (f:ℚ)^2 := by exact_mod_cast hGap
  exact LowDeficit.higher_actual_wide_sqrt_grid1759 hs hb hE hQ (by
    change (L a b:ℚ) < (f:ℚ)^2 - 2*(f:ℚ)
    linarith)

#print axioms higher_wide_sqrt_hit_grid1828
end RectangularH3.Backwards107

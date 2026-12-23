import FourV24OddBudget1225
import FourOrdinaryFinal1520
namespace RectangularH3.Four.V24
open scoped Nat

/-- All actual ordinary long-width a=4 configurations, before any
Scope import. Consume existing exact arithmetic and actual GridSpan.
The exceptional paired δ>0 branch is explicitly not asserted. -/
theorem four_long_ordinary_grid1520 {b c:ℕ} (hs:Strict 4 b c)
    (hb:10≤b) (hlong:b+4≤c) (hNP:¬Paired1225 b c) :
    GridSpan 4 b c (expected 4 b c) := by
  have hupper : c≤3*(b-1) := Nat.le_of_lt hs.upper
  let m := expected 4 b c/2
  have hm : expected 4 b c=2*m ∨ expected 4 b c=2*m+1 := by
    dsimp [m]; omega
  rcases hm with hm|hm
  · obtain ⟨D,k,l,hL,hLm,hB,hM,hD,hC,_,hBudget⟩ :=
      exact_budget1225 b c m (by omega) (by omega) hupper hm
    have hR := (rank_bounds1225 b c (by omega) (by omega) hupper).2.2.1
    rw [hm]
    exact ordinary_even_grid1442 hD (by omega) hB hM hC hL hLm hBudget
  · obtain ⟨D,k,l,hB,hM,hC,hD,hK,hL,hLm⟩ :=
      odd_parameters1225 hs hlong hm
    by_cases hO : k*l≤(D+2)*m
    · rw [hm]
      exact ordinary_odd_grid1442 hD hK hB hM hC (by omega) hLm hO (second1225 hB hM hK hO)
    · exact (hNP (paired_of_gap1225 hB hM hC hm hK hLm (by omega))).elim

#print axioms four_long_ordinary_grid1520
end RectangularH3.Four.V24

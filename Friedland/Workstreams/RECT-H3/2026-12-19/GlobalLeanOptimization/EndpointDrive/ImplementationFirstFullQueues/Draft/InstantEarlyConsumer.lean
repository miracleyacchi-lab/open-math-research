import ParametricPaperOrderProbe
import EarlyDiagonal127
import BoundaryPlateau
namespace RectangularH3.Backwards107.Parametric

theorem instant_early_of_actual_residual {tail : ℕ → ℕ → Prop} {P : Scope}
    (thirdTail : ∀ {a b : ℕ}, Strict a b (a+b+1) → tail a b → Goal a b (a+b+1))
    (rest : ∀ {a b c : ℕ}, Need tail P a b c → c≤L a b+4 →
      L a b<deficit a b c → ¬ EarlyEvenDiagonalHit127 a b c → c≠a+b+1 → Goal a b c)
    {a b c : ℕ} (h : Need tail P a b c) (he : c≤L a b+4) : Goal a b c := by
  by_cases ht : deficit a b c≤L a b
  · exact Boundary.strict_terminal_grid h.strict ht
  by_cases hd : EarlyEvenDiagonalHit127 a b c
  · exact early_even_diagonal_grid127 h.strict hd
  by_cases h3 : c=a+b+1
  · have htail := h.third h3
    subst c
    exact thirdTail h.strict htail
  · exact rest h he (Nat.lt_of_not_ge ht) hd h3

#print axioms instant_early_of_actual_residual
end RectangularH3.Backwards107.Parametric

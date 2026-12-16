import OddClosedLarge
import FourOddThree
import OddException

/-! Exact assembly of the whole strict E=L+2 layer from just the
three four-row pressure certificates. Those inputs are kept explicit
until their own modular products are checked. -/
namespace RectangularH3.Four

theorem strict_second_of_pressure
    (g11 : GridSpan 4 11 25 (expected 4 11 25))
    (g25 : GridSpan 4 25 66 (expected 4 25 66))
    (g27 : GridSpan 4 27 72 (expected 4 27 72))
    {a b c : ℕ} (h : Strict a b c) (hE : deficit a b c = L a b+2) :
    GridSpan a b c (expected a b c) := by
  by_cases h4 : a=4
  · subst a
    exact four_second_of_pressure g11 g25 g27 h hE
  rcases Nat.even_or_odd (a+b) with he|⟨m,hm⟩
  · exact even_grid h hE he
  · have ha := h.first
    exact odd_second_of_broad
      (fun _ _ _ _ h ha hE hab hm hb _ => odd_shared_large_grid h ha hE hab hm hb)
      h (by omega) hE hm

#print axioms strict_second_of_pressure
end RectangularH3.Four

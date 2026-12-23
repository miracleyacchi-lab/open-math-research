import P37EarlyAncestorFacts0853
import T4EvenScope0143

namespace RectangularH3.Backwards107

theorem p37_even_four_width0853 {a b c : ℕ}
    (hs : Strict a b c) (ha : 8≤a) (he : b%2=0 ∨ a%2=0)
    (hc : c=L a b+4) (hp : scopeAfterFive10140812 a b c) :
    b≤a*a-a := by
  have hc' : c=a+b+2 := by unfold L at hc; have := hs.first; omega
  have hp24 := (p37_early_ancestor_facts0853 hp).2.1
  rw [hc'] at hs hp24
  exact early_four_even_p24_bound0143 hs ha he hp24

#print axioms p37_even_four_width0853
end RectangularH3.Backwards107

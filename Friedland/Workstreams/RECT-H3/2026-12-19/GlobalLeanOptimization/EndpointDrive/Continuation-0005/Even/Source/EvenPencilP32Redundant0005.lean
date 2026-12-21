import OfficialMixedD2Literal2342
import EvenPencilAlreadyMatching0005

namespace RectangularH3.Backwards107
open Boundary.Matching

def evenPairOneHit0005 (a b c : ℕ) : Prop :=
  let r := expected a b c
  EvenPairOneTest0005 a b c r ∨ EvenPairOneTest0005 a c b r ∨ EvenPairOneTest0005 b c a r

theorem even_pair_one_hit_is_old_matching_0005 {a b c : ℕ}
    (h : evenPairOneHit0005 a b c) : allBoundaryMatchingHit0702 a b c := by
  rcases h with h|h|h
  · exact Or.inl (even_pair_one_test_implies_matching_0005 h)
  · exact Or.inr (Or.inl (even_pair_one_test_implies_matching_0005 h))
  · exact Or.inr (Or.inr (even_pair_one_test_implies_matching_0005 h))

theorem p32_no_even_pair_one_0005 {a b c : ℕ}
    (hs : scopeAfterMixedD2Literal2342 a b c) : ¬ evenPairOneHit0005 a b c := by
  intro he
  have hm := even_pair_one_hit_is_old_matching_0005 he
  have h := hs
  clear hs he
  repeat' first | exact h.2.2 hm | replace h := h.1

#print axioms even_pair_one_hit_is_old_matching_0005
#print axioms p32_no_even_pair_one_0005
end RectangularH3.Backwards107

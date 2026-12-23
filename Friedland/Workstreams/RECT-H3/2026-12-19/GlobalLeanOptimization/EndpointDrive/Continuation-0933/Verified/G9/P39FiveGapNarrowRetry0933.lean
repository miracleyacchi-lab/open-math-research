import P39FiveGapResidual0933
import FiveGapFiveNarrowArithmetic0933
namespace RectangularH3.Backwards107

theorem five_p39_gap_five_narrow0933 {b c : ℕ}
    (hs : Strict 5 b c)
    (ht : c=smallRankHigh0225 5 b (expected 5 b c))
    (hp : scopeAfterFive8120853 5 b c) :
    b+6≤c ∨ (b=5 ∧ c=10) ∨
      ∃ m, (m=10 ∨ m=11 ∨ m=12 ∨ m=13 ∨ m=15 ∨ m=16 ∨ m=18 ∨ m=21) ∧
        b=2*m ∧ c=2*m+5 :=
  five_gap_five_narrow_of_residual0933 hs
    (p36_no_activeGroupedHit0411_0812 hp.1.1.1)
    (p36_scope_small_deficit_ancestor_facts0812 hp.1.1.1).1
    (five_p39_gap_five_residual0933 hs ht hp)
#print axioms five_p39_gap_five_narrow0933
end RectangularH3.Backwards107

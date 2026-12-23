import Five812CutP380853
import FourP37Top0853
import FourRemainderWide0853
import P36ExtraAncestorNegatives0812
namespace RectangularH3.Backwards107
theorem four_p39_remainder_bound0853 {b c s : ℕ}
    (hs : Strict 4 b c) (hp : scopeAfterFive8120853 4 b c)
    (htop : c=smallRankHigh0225 4 b (expected 4 b c))
    (he : deficit 4 b c=L 4 b+s) (hs3 : 3≤s) (hhalf : 2*s≤L 4 b) :
    b+s+2≤4*s*(s+2) := by
  have hi := four_p37_rank_top_interior0853 hs hp.1.1 htop
  have hn := p36_no_remainderActualHit2258_0812 hp.1.1.1
  exact le_of_not_gt (fun hw => hn (four_wide_remainder_hit0853 he hs3 hhalf hi.2.2.1 hw))
#print axioms four_p39_remainder_bound0853
end RectangularH3.Backwards107

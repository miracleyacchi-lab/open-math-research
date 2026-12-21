import D8PairAbstractSum1445
import D8PairTail0A1445
import D8PairTail0B1445
namespace RectangularH3.Case3aD8Gale
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

private theorem add_words : tailWord0A1445 + tailWord0B1445 = pairWord0Part31445 := by
  decide +kernel
theorem pair_piece0Part31445 :
    (List.ofFn (fun k => pairTerm01445 (pairPiece0Part31445 k))).sum = pairWord0Part31445 :=
  verified_split_terms1445 (m:=55) (n:=55) (fun k => pairTerm01445 (pairPiece0Part31445 k))
    tailWord0A1445 tailWord0B1445 pairWord0Part31445 tail_piece0A1445 tail_piece0B1445 add_words
#print axioms pair_piece0Part31445
end RectangularH3.Case3aD8Gale

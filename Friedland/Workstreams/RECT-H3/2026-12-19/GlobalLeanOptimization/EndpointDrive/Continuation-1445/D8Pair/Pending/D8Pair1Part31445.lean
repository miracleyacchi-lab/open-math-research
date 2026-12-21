import D8PairAbstractSum1445
import D8PairTail1A1445
import D8PairTail1B1445
namespace RectangularH3.Case3aD8Gale
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

private theorem add_words : tailWord1A1445 + tailWord1B1445 = pairWord1Part31445 := by
  decide +kernel
theorem pair_piece1Part31445 :
    (List.ofFn (fun k => pairTerm11445 (pairPiece1Part31445 k))).sum = pairWord1Part31445 :=
  verified_split_terms1445 (m:=55) (n:=55) (fun k => pairTerm11445 (pairPiece1Part31445 k))
    tailWord1A1445 tailWord1B1445 pairWord1Part31445 tail_piece1A1445 tail_piece1B1445 add_words
#print axioms pair_piece1Part31445
end RectangularH3.Case3aD8Gale

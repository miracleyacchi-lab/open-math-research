import D8PairData11445
namespace RectangularH3.Case3aD8Gale
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem pair_piece1Part21445 :
    (List.ofFn (fun k => pairTerm11445 (pairPiece1Part21445 k))).sum = pairWord1Part21445 := by
  decide +kernel
#print axioms pair_piece1Part21445
end RectangularH3.Case3aD8Gale

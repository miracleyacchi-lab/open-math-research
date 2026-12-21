import D8PairData11445
namespace RectangularH3.Case3aD8Gale
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem pair_piece1Part11445 :
    (List.ofFn (fun k => pairTerm11445 (pairPiece1Part11445 k))).sum = pairWord1Part11445 := by
  decide +kernel
#print axioms pair_piece1Part11445
end RectangularH3.Case3aD8Gale

import D8PairData01445
namespace RectangularH3.Case3aD8Gale
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem pair_piece0Part01445 :
    (List.ofFn (fun k => pairTerm01445 (pairPiece0Part01445 k))).sum = pairWord0Part01445 := by
  decide +kernel
#print axioms pair_piece0Part01445
end RectangularH3.Case3aD8Gale

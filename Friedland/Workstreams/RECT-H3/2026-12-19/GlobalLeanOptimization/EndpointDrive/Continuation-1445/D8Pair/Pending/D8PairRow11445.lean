import D8PairAbstractSum1445
import D8Pair1Part01445
import D8Pair1Part11445
import D8Pair1Part21445
import D8Pair1Part31445
namespace RectangularH3.Case3aD8Gale
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
 
private theorem words_to_pack :
    pairWord1Part01445 + (pairWord1Part11445 + (pairWord1Part21445 + pairWord1Part31445)) =
      pack pairBase (List.ofFn pairRes11445) + 1009 * pack pairBase (List.ofFn pairQ11445) := by
  decide +kernel

private theorem rowpack :
    (∑ j, pairInv11445 j * (xword j * yword j)) =
      pack pairBase (List.ofFn pairRes11445) + 1009 * pack pairBase (List.ofFn pairQ11445) :=
  (fastPair_read1422 pairInv11445).symm.trans
    (verified_four_terms1445 (pairTerm11445) pairWord1Part01445 pairWord1Part11445
      pairWord1Part21445 pairWord1Part31445 _
      pair_piece1Part01445 pair_piece1Part11445 pair_piece1Part21445 pair_piece1Part31445 words_to_pack)
theorem pair_row_1_physical1445 :
    ∀ k, (∑ j, (pairInv11445 j : ZMod 1009) * (PN j k : ZMod 1009)) =
      (pairRes11445 k : ZMod 1009) :=
  physical_pair_row1422 _ _ _ (fun _ => Nat.mod_lt _ (by decide)) (fun _ => Nat.mod_lt _ (by decide))
    (fun k => by
      have hR : pairRes11445 k < 1009 := Nat.mod_lt _ (by decide)
      have hQ : pairQ11445 k < 1073741824 := Nat.mod_lt _ (by decide)
      have h := Nat.add_le_add (Nat.le_of_lt_succ hR)
        (Nat.mul_le_mul_left 1009 (Nat.le_of_lt_succ hQ))
      exact lt_of_le_of_lt h (by decide)) rowpack
#print axioms pair_row_1_physical1445
end RectangularH3.Case3aD8Gale

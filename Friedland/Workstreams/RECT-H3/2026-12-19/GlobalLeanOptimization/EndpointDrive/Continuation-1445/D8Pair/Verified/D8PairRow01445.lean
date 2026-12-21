import D8PairAbstractSum1445
import D8Pair0Part01445
import D8Pair0Part11445
import D8Pair0Part21445
import D8Pair0Part31445
namespace RectangularH3.Case3aD8Gale
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
 
private theorem words_to_pack :
    pairWord0Part01445 + (pairWord0Part11445 + (pairWord0Part21445 + pairWord0Part31445)) =
      pack pairBase (List.ofFn pairRes01445) + 1009 * pack pairBase (List.ofFn pairQ01445) := by
  decide +kernel

private theorem rowpack :
    (∑ j, pairInv01445 j * (xword j * yword j)) =
      pack pairBase (List.ofFn pairRes01445) + 1009 * pack pairBase (List.ofFn pairQ01445) :=
  (fastPair_read1422 pairInv01445).symm.trans
    (verified_four_terms1445 (pairTerm01445) pairWord0Part01445 pairWord0Part11445
      pairWord0Part21445 pairWord0Part31445 _
      pair_piece0Part01445 pair_piece0Part11445 pair_piece0Part21445 pair_piece0Part31445 words_to_pack)
theorem pair_row_0_physical1445 :
    ∀ k, (∑ j, (pairInv01445 j : ZMod 1009) * (PN j k : ZMod 1009)) =
      (pairRes01445 k : ZMod 1009) :=
  physical_pair_row1422 _ _ _ (fun _ => Nat.mod_lt _ (by decide)) (fun _ => Nat.mod_lt _ (by decide))
    (fun k => by
      have hR : pairRes01445 k < 1009 := Nat.mod_lt _ (by decide)
      have hQ : pairQ01445 k < 1073741824 := Nat.mod_lt _ (by decide)
      have h := Nat.add_le_add (Nat.le_of_lt_succ hR)
        (Nat.mul_le_mul_left 1009 (Nat.le_of_lt_succ hQ))
      exact lt_of_le_of_lt h (by decide)) rowpack
#print axioms pair_row_0_physical1445
end RectangularH3.Case3aD8Gale

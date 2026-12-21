import CyclicReceiverData0134
import G29OneTargetLiteralFill13

namespace RectangularH3.G29OneTarget

theorem receiver_bound_13_0134 :
    ∀ v : Fin (ell 13), (((reserved 13).filter fun z => z.coordinate == v.val).map
      Reserved.cost).sum ≤ K 13 := by decide +kernel

theorem receiver_unique_13_0134 :
    ((reserved 13).map (fun z => (z.donor,z.coordinate))).Nodup := by decide +kernel

theorem receiver_codes_13_0134 :
    increasing (nativeCodes (excluded 13)) = true := by decide +kernel

def actualReceiverData130134 : ActualReceiverData0134 13 where
  fill := fillerLiteral13
  checked := filler_literal_ok_13
  bound := receiver_bound_13_0134
  unique := receiver_unique_13_0134
  codes := (increasing_pairwise _ receiver_codes_13_0134).imp Nat.ne_of_lt

#print axioms actualReceiverData130134
end RectangularH3.G29OneTarget

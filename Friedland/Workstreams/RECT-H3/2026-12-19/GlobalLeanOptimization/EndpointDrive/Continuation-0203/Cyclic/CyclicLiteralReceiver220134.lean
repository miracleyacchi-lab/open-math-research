import CyclicReceiverData0134
import G29OneTargetLiteralFill22

namespace RectangularH3.G29OneTarget

theorem receiver_bound_22_0134 :
    ∀ v : Fin (ell 22), (((reserved 22).filter fun z => z.coordinate == v.val).map
      Reserved.cost).sum ≤ K 22 := by decide +kernel

theorem receiver_unique_22_0134 :
    ((reserved 22).map (fun z => (z.donor,z.coordinate))).Nodup := by decide +kernel

theorem receiver_codes_22_0134 :
    increasing (nativeCodes (excluded 22)) = true := by decide +kernel

def actualReceiverData220134 : ActualReceiverData0134 22 where
  fill := fillerLiteral22
  checked := filler_literal_ok_22
  bound := receiver_bound_22_0134
  unique := receiver_unique_22_0134
  codes := (increasing_pairwise _ receiver_codes_22_0134).imp Nat.ne_of_lt

#print axioms actualReceiverData220134
end RectangularH3.G29OneTarget

import CyclicReceiverData0134
import G29OneTargetLiteralFill14

namespace RectangularH3.G29OneTarget

theorem receiver_bound_14_0134 :
    ∀ v : Fin (ell 14), (((reserved 14).filter fun z => z.coordinate == v.val).map
      Reserved.cost).sum ≤ K 14 := by decide +kernel

theorem receiver_unique_14_0134 :
    ((reserved 14).map (fun z => (z.donor,z.coordinate))).Nodup := by decide +kernel

theorem receiver_codes_14_0134 :
    increasing (nativeCodes (excluded 14)) = true := by decide +kernel

def actualReceiverData140134 : ActualReceiverData0134 14 where
  fill := fillerLiteral14
  checked := filler_literal_ok_14
  bound := receiver_bound_14_0134
  unique := receiver_unique_14_0134
  codes := (increasing_pairwise _ receiver_codes_14_0134).imp Nat.ne_of_lt

#print axioms actualReceiverData140134
end RectangularH3.G29OneTarget

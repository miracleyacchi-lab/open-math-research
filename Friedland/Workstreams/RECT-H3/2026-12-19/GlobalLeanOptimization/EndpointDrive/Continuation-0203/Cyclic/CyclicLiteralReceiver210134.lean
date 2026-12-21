import CyclicReceiverData0134
import G29OneTargetLiteralFill21

namespace RectangularH3.G29OneTarget

theorem receiver_bound_21_0134 :
    ∀ v : Fin (ell 21), (((reserved 21).filter fun z => z.coordinate == v.val).map
      Reserved.cost).sum ≤ K 21 := by decide +kernel

theorem receiver_unique_21_0134 :
    ((reserved 21).map (fun z => (z.donor,z.coordinate))).Nodup := by decide +kernel

theorem receiver_codes_21_0134 :
    increasing (nativeCodes (excluded 21)) = true := by decide +kernel

def actualReceiverData210134 : ActualReceiverData0134 21 where
  fill := fillerLiteral21
  checked := filler_literal_ok_21
  bound := receiver_bound_21_0134
  unique := receiver_unique_21_0134
  codes := (increasing_pairwise _ receiver_codes_21_0134).imp Nat.ne_of_lt

#print axioms actualReceiverData210134
end RectangularH3.G29OneTarget

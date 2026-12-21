import CyclicReceiverData0134
import G29OneTargetLiteralFill19

namespace RectangularH3.G29OneTarget

theorem receiver_bound_19_0134 :
    ∀ v : Fin (ell 19), (((reserved 19).filter fun z => z.coordinate == v.val).map
      Reserved.cost).sum ≤ K 19 := by decide +kernel

theorem receiver_unique_19_0134 :
    ((reserved 19).map (fun z => (z.donor,z.coordinate))).Nodup := by decide +kernel

theorem receiver_codes_19_0134 :
    increasing (nativeCodes (excluded 19)) = true := by decide +kernel

def actualReceiverData190134 : ActualReceiverData0134 19 where
  fill := fillerLiteral19
  checked := filler_literal_ok_19
  bound := receiver_bound_19_0134
  unique := receiver_unique_19_0134
  codes := (increasing_pairwise _ receiver_codes_19_0134).imp Nat.ne_of_lt

#print axioms actualReceiverData190134
end RectangularH3.G29OneTarget

import CyclicReceiverData0134
import G29OneTargetLiteralFill18

namespace RectangularH3.G29OneTarget

theorem receiver_bound_18_0134 :
    ∀ v : Fin (ell 18), (((reserved 18).filter fun z => z.coordinate == v.val).map
      Reserved.cost).sum ≤ K 18 := by decide +kernel

theorem receiver_unique_18_0134 :
    ((reserved 18).map (fun z => (z.donor,z.coordinate))).Nodup := by decide +kernel

theorem receiver_codes_18_0134 :
    increasing (nativeCodes (excluded 18)) = true := by decide +kernel

def actualReceiverData180134 : ActualReceiverData0134 18 where
  fill := fillerLiteral18
  checked := filler_literal_ok_18
  bound := receiver_bound_18_0134
  unique := receiver_unique_18_0134
  codes := (increasing_pairwise _ receiver_codes_18_0134).imp Nat.ne_of_lt

#print axioms actualReceiverData180134
end RectangularH3.G29OneTarget

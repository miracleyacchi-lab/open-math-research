import BandFolded1To2Mark0To21552
import GaleDonorFoldedIdentity1522

namespace RectangularH3.BandCoordinate.Mixed1522
open Gale Matrix R1T0
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3000000
theorem band_inverse_row1_marks0to2_1552 (r : Fin 1) (b : Fin 2) (k : Gt) :
    let t : Ot := ⟨0+b.val, by omega⟩
    (∑ i : Dt × Qt, (R1T0.leftRow r i : ZMod 1009) * donorReduced1522 L H pi eta i (t,k)) =
      if 10*t.val+k.val = 1+r.val then 1 else 0 := by
  let t : Ot := ⟨0+b.val, by omega⟩
  change (∑ i : Dt × Qt, (R1T0.leftRow r i : ZMod 1009) * donorReduced1522 L H pi eta i (t,k)) =
    (if 10*t.val+k.val = 1+r.val then 1 else 0)
  have hp := R1T0.folded_matches_target1522 r b k
  dsimp only at hp
  rw [Fintype.sum_prod_type] at hp ⊢
  have hc (d : Dt) :
      (∑ q : Qt, (R1T0.leftRow r (d,q) : ZMod 1009) *
        donorReduced1522 L H pi eta (d,q) (t,k)) =
      (∑ i : Qt ⊕ Gt, (R1T0.aNat r t (d,i) : ZMod 1009) * H (.inr t) (R1T0.coordinate (d,i)) k) := by
    simp only [R1T0.aCast,R1T0.coordinate]
    exact donor_packed_weight_fold1522 L H pi eta
      (fun i => (R1T0.leftRow r i : ZMod 1009)) (fun d g => (R1T0.vWeight r d g : ZMod 1009)) (R1T0.vCast r) d t k
  rw [Finset.sum_congr rfl (fun d _ => hc d)]
  simpa only [R1T0.target,Nat.cast_ite,Nat.cast_zero,Nat.cast_one] using hp

#print axioms band_inverse_row1_marks0to2_1552
end
end RectangularH3.BandCoordinate.Mixed1522

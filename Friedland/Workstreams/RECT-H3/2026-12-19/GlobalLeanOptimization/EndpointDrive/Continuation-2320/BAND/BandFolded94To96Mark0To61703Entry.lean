import BandFolded94To96Mark0To61703
import GaleDonorFoldedIdentity1522

namespace RectangularH3.BandCoordinate.Mixed1522
open Gale Matrix N94T0
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3000000
theorem band_inverse_row94_marks0to6_1703 (r : Fin 2) (b : Fin 6) (k : Gt) :
    let t : Ot := ⟨0+b.val, by omega⟩
    (∑ i : Dt × Qt, (N94T0.leftRow r i : ZMod 1009) * donorReduced1522 L H pi eta i (t,k)) =
      if 10*t.val+k.val = 94+r.val then 1 else 0 := by
  let t : Ot := ⟨0+b.val, by omega⟩
  change (∑ i : Dt × Qt, (N94T0.leftRow r i : ZMod 1009) * donorReduced1522 L H pi eta i (t,k)) =
    (if 10*t.val+k.val = 94+r.val then 1 else 0)
  have hp := N94T0.folded_matches_target1522 r b k
  dsimp only at hp
  rw [Fintype.sum_prod_type] at hp ⊢
  have hc (d : Dt) :
      (∑ q : Qt, (N94T0.leftRow r (d,q) : ZMod 1009) *
        donorReduced1522 L H pi eta (d,q) (t,k)) =
      (∑ i : Qt ⊕ Gt, (N94T0.aNat r t (d,i) : ZMod 1009) * H (.inr t) (N94T0.coordinate (d,i)) k) := by
    simp only [N94T0.aCast,N94T0.coordinate]
    exact donor_packed_weight_fold1522 L H pi eta
      (fun i => (N94T0.leftRow r i : ZMod 1009)) (fun d g => (N94T0.vWeight r d g : ZMod 1009)) (N94T0.vCast r) d t k
  rw [Finset.sum_congr rfl (fun d _ => hc d)]
  simpa only [N94T0.target,Nat.cast_ite,Nat.cast_zero,Nat.cast_one] using hp

#print axioms band_inverse_row94_marks0to6_1703
end
end RectangularH3.BandCoordinate.Mixed1522

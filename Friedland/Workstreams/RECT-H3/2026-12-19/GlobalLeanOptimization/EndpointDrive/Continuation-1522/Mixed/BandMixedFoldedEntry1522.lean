import BandMixedFoldedData1522
import GaleDonorFoldedIdentity1522

namespace RectangularH3.BandCoordinate.Mixed1522
open Gale Matrix
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3000000
theorem band_first_left_inverse_two_marks1522 (b : Fin 2) (k : Gt) :
    let t : Ot := Fin.castLE (by decide : 2≤12) b
    (∑ i : Dt × Qt, (leftRow i : ZMod 1009) * donorReduced1522 L H pi eta i (t,k)) =
      if t=0 ∧ k=0 then 1 else 0 := by
  let t : Ot := Fin.castLE (by decide : 2≤12) b
  change (∑ i : Dt × Qt, (leftRow i : ZMod 1009) * donorReduced1522 L H pi eta i (t,k)) =
    (if t=0 ∧ k=0 then 1 else 0)
  have hp := folded_matches_target1522 b k
  dsimp only at hp
  rw [Fintype.sum_prod_type] at hp ⊢
  have hc (d : Dt) :
      (∑ q : Qt, (leftRow (d,q) : ZMod 1009) *
        donorReduced1522 L H pi eta (d,q) (t,k)) =
      (∑ i : Qt ⊕ Gt, (aNat t (d,i) : ZMod 1009) * H (.inr t) (coordinate (d,i)) k) := by
    simp only [aCast,coordinate]
    exact donor_packed_weight_fold1522 L H pi eta
      (fun i => (leftRow i : ZMod 1009)) (fun d g => (vWeight d g : ZMod 1009)) vCast d t k
  rw [Finset.sum_congr rfl (fun d _ => hc d)]
  simpa only [target,Nat.cast_ite,Nat.cast_zero,Nat.cast_one] using hp

#print axioms band_first_left_inverse_two_marks1522
end
end RectangularH3.BandCoordinate.Mixed1522

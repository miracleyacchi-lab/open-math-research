import BandFolded0To1Mark2To121552
import GaleDonorFoldedIdentity1522

namespace RectangularH3.BandCoordinate.Mixed1522
open Gale Matrix R0T2
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3000000
theorem band_inverse_row0_marks2to12_1552 (r : Fin 1) (b : Fin 10) (k : Gt) :
    let t : Ot := ⟨2+b.val, by omega⟩
    (∑ i : Dt × Qt, (R0T2.leftRow r i : ZMod 1009) * donorReduced1522 L H pi eta i (t,k)) =
      if 10*t.val+k.val = 0+r.val then 1 else 0 := by
  let t : Ot := ⟨2+b.val, by omega⟩
  change (∑ i : Dt × Qt, (R0T2.leftRow r i : ZMod 1009) * donorReduced1522 L H pi eta i (t,k)) =
    (if 10*t.val+k.val = 0+r.val then 1 else 0)
  have hp := R0T2.folded_matches_target1522 r b k
  dsimp only at hp
  rw [Fintype.sum_prod_type] at hp ⊢
  have hc (d : Dt) :
      (∑ q : Qt, (R0T2.leftRow r (d,q) : ZMod 1009) *
        donorReduced1522 L H pi eta (d,q) (t,k)) =
      (∑ i : Qt ⊕ Gt, (R0T2.aNat r t (d,i) : ZMod 1009) * H (.inr t) (R0T2.coordinate (d,i)) k) := by
    simp only [R0T2.aCast,R0T2.coordinate]
    exact donor_packed_weight_fold1522 L H pi eta
      (fun i => (R0T2.leftRow r i : ZMod 1009)) (fun d g => (R0T2.vWeight r d g : ZMod 1009)) (R0T2.vCast r) d t k
  rw [Finset.sum_congr rfl (fun d _ => hc d)]
  simpa only [R0T2.target,Nat.cast_ite,Nat.cast_zero,Nat.cast_one] using hp

#print axioms band_inverse_row0_marks2to12_1552
end
end RectangularH3.BandCoordinate.Mixed1522

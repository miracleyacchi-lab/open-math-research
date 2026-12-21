import BandFolded88To90Mark9To122320
import GaleDonorFoldedIdentity1522

namespace RectangularH3.BandCoordinate.Mixed1522
open Gale Matrix S88T9
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3000000
theorem band_inverse_row88_marks9to12_2320 (r : Fin 2) (b : Fin 3) (k : Gt) :
    let t : Ot := ⟨9+b.val, by omega⟩
    (∑ i : Dt × Qt, (S88T9.leftRow r i : ZMod 1009) * donorReduced1522 L H pi eta i (t,k)) =
      if 10*t.val+k.val = 88+r.val then 1 else 0 := by
  let t : Ot := ⟨9+b.val, by omega⟩
  change (∑ i : Dt × Qt, (S88T9.leftRow r i : ZMod 1009) * donorReduced1522 L H pi eta i (t,k)) =
    (if 10*t.val+k.val = 88+r.val then 1 else 0)
  have hp := S88T9.folded_matches_target1522 r b k
  dsimp only at hp
  rw [Fintype.sum_prod_type] at hp ⊢
  have hc (d : Dt) :
      (∑ q : Qt, (S88T9.leftRow r (d,q) : ZMod 1009) *
        donorReduced1522 L H pi eta (d,q) (t,k)) =
      (∑ i : Qt ⊕ Gt, (S88T9.aNat r t (d,i) : ZMod 1009) * H (.inr t) (S88T9.coordinate (d,i)) k) := by
    simp only [S88T9.aCast,S88T9.coordinate]
    exact donor_packed_weight_fold1522 L H pi eta
      (fun i => (S88T9.leftRow r i : ZMod 1009)) (fun d g => (S88T9.vWeight r d g : ZMod 1009)) (S88T9.vCast r) d t k
  rw [Finset.sum_congr rfl (fun d _ => hc d)]
  simpa only [S88T9.target,Nat.cast_ite,Nat.cast_zero,Nat.cast_one] using hp

#print axioms band_inverse_row88_marks9to12_2320
end
end RectangularH3.BandCoordinate.Mixed1522

import D8SmallFoldPrefixR64To65M91828
import GaleDonorFoldedIdentity1522

namespace RectangularH3.D8Coordinate.Small1552
open Gale Matrix PrefixR64To65M9
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3000000
theorem d8_inverse_rows64to65_1624 (r : Fin 1) (b : Fin 9) (k : Gt) :
    let t : Ot := ⟨0+b.val, by omega⟩
    (∑ i : Dt × Qt, (leftRow r i : ZMod 1009) * donorReduced1522 L H pi eta i (t,k)) =
      if 8*t.val+k.val=64+r.val then 1 else 0 := by
  let t : Ot := ⟨0+b.val, by omega⟩
  change (∑ i : Dt × Qt, (leftRow r i : ZMod 1009) * donorReduced1522 L H pi eta i (t,k)) =
    (if 8*t.val+k.val=64+r.val then 1 else 0)
  have hp := folded_matches_target1522 r b k
  dsimp only at hp
  rw [Fintype.sum_prod_type] at hp ⊢
  have hc (d : Dt) :
      (∑ q : Qt, (leftRow r (d,q) : ZMod 1009) *
        donorReduced1522 L H pi eta (d,q) (t,k)) =
      (∑ i : Qt ⊕ Gt, (aNat r t (d,i) : ZMod 1009) * H (.inr t) (coordinate (d,i)) k) := by
    simp only [aCast,coordinate]
    exact donor_packed_weight_fold1522 L H pi eta
      (fun i => (leftRow r i : ZMod 1009)) (fun d g => (vWeight r d g : ZMod 1009)) (vCast r) d t k
  rw [Finset.sum_congr rfl (fun d _ => hc d)]
  simpa only [target,Nat.cast_ite,Nat.cast_zero,Nat.cast_one] using hp

#print axioms d8_inverse_rows64to65_1624
end
end RectangularH3.D8Coordinate.Small1552

namespace RectangularH3.D8Coordinate.Small1552
open Gale Matrix PrefixR64To65M9
open scoped BigOperators
noncomputable section

theorem d8_inverse_required_rows64to65_1828 (i : Fin 1) (t : Ot) (k : Gt)
    (h : 8*t.val+k.val ≤ 64+i.val) :
    (∑ j : Dt × Qt, (leftRow i j : ZMod 1009) * donorReduced1522 L H pi eta j (t,k)) =
    if 8*t.val+k.val=64+i.val then 1 else 0 := by
  have ht : t.val < 9 := by omega
  have hc : (⟨0+(⟨t.val, ht⟩ : Fin 9).val, by omega⟩ : Ot) = t := by
    apply Fin.ext
    simp
  simpa only [hc, Nat.zero_add] using d8_inverse_rows64to65_1624 i ⟨t.val, ht⟩ k

#print axioms d8_inverse_required_rows64to65_1828
end
end RectangularH3.D8Coordinate.Small1552

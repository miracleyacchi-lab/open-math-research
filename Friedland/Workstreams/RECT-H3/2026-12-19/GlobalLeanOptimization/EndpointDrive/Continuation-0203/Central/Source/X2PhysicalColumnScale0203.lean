import X2LiteralDonor0134
import Mathlib.Tactic.Ring

namespace RectangularH3.X2
variable {K B E I J : Type*} [Field K]
variable [Fintype B]

def LiteralDonor0134.scaleYZ0203 (D : LiteralDonor0134 K B E I J) (dy dz : K) :
    LiteralDonor0134 K B E I J :=
  ⟨D.slope,D.speed,fun l r => dy*D.y l r,fun l r => dz*D.z l r⟩

omit [Fintype B] in
theorem ordinary_scale_yz0203 (D : LiteralDonor0134 K B E I J) (dy dz : K)
    (l : B ⊕ E) (r : I × J) :
    ordinary0134 (D.scaleYZ0203 dy dz) l r = dy*dz*ordinary0134 D l r := by
  unfold ordinary0134 LiteralDonor0134.scaleYZ0203
  ring

theorem primary_scale_yz0203 (D : LiteralDonor0134 K B E I J) (dy dz : K)
    (l : B ⊕ E) (w : B → K) (r : I × J) :
    primaryDifference0134 (D.scaleYZ0203 dy dz) l w r =
    dy*dz*primaryDifference0134 D l w r := by
  unfold primaryDifference0134 LiteralDonor0134.scaleYZ0203
  rw [show (∑ i, w i * ((D.speed (.inl i)-D.speed l)/(D.slope (.inl i)-D.slope l)) * (dy*D.y (.inl i) r.1)) =
      dy * ∑ i,w i * ((D.speed (.inl i)-D.speed l)/(D.slope (.inl i)-D.slope l)) * D.y (.inl i) r.1 by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring]
  ring

theorem secondary_scale_yz0203 (D : LiteralDonor0134 K B E I J) (dy dz a : K)
    (l : E) (w : B → K) (r : I × J) :
    secondaryDifference0134 (D.scaleYZ0203 dy dz) a l w r =
    dy*dz*secondaryDifference0134 D a l w r := by
  unfold secondaryDifference0134 LiteralDonor0134.scaleYZ0203
  rw [show (∑ i,w i*slopeDiagonal0113 (fun j => D.slope (.inl j)) a i*(dy*D.y (.inl i) r.1)) =
      dy * ∑ i,w i*slopeDiagonal0113 (fun j => D.slope (.inl j)) a i*D.y (.inl i) r.1 by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring]
  ring

#print axioms ordinary_scale_yz0203
#print axioms primary_scale_yz0203
#print axioms secondary_scale_yz0203
end RectangularH3.X2

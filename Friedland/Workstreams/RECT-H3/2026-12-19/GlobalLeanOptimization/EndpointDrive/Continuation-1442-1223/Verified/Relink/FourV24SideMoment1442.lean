import FourMarkedFrameCore1405
namespace RectangularH3.Four.V24
open Matrix
open scoped BigOperators Matrix
noncomputable section

theorem side_marked_moment1442 {b D m:ℕ}
    (t:Fin m→ℂ) (Y:Matrix (Fin b) (Fin m) ℂ) (w:Fin D→Fin m→ℂ)
    (u:ℕ) (j:Fin D) (i:Fin m) (v:Fin b) :
    (∑ h ∈ Finset.range u,t i^(u-1-h)*(∑ a:Fin m,w j a*t a^h*Y v a))=
      markedMoment1405 t Y w u j i v := by
  unfold markedMoment1405
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro h _
  ring

#print axioms side_marked_moment1442
end
end RectangularH3.Four.V24

import FourPhysicalConfig1520
import WidthFirstOrder1302
namespace RectangularH3.Four.V24
open Matrix
open scoped BigOperators Matrix
noncomputable section

/-- Actual tangent-matrix affine correction; consume precisely the two
matrix certificates with fully explicit index types. -/
theorem tangent_affine_grid1520 {a b c r:ℕ} {K:Type} [Fintype K]
    (x p:Fin r→Fin a→ℂ) (y:Fin r→Fin b→ℂ) (z:Fin r→Fin c→ℂ)
    (V:Matrix (ArmIndex a b c r) K ℂ)
    (hK:tangentMatrix x y z * V=0)
    (hA:Function.Surjective (Matrix.fromCols (tangentMatrix x y z)
      ((tangentMatrix (fun j h=>x j h+p j h) y z-tangentMatrix x y z)*V)).mulVec) :
    GridSpan a b c r := by
  classical
  let M:=tangentMatrix x y z
  let N:=tangentMatrix (fun j h=>x j h+p j h) y z-M
  have hA' : Function.Surjective (Matrix.fromCols (M*(1:Matrix (ArmIndex a b c r) (ArmIndex a b c r) ℂ)) (N*V)).mulVec := by
    rw [Matrix.mul_one]
    exact hA
  obtain ⟨lam,_,hFull⟩:=WidthStep.first_order_surjective1302 M N (1:Matrix (ArmIndex a b c r) (ArmIndex a b c r) ℂ) V hK hA'
  have hT : Function.Surjective (tangentMatrix (fun j h=>x j h+lam*p j h) y z).mulVec := by
    rw [tangent_affine1442]
    exact hFull
  exact grid_of_complex (complexSpan_of_tangent_matrix _ _ _ hT)

#print axioms tangent_affine_grid1520
end
end RectangularH3.Four.V24

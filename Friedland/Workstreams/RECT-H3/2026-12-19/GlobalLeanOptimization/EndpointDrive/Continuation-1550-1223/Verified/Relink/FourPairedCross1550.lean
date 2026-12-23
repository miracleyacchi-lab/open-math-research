import ProjectedTangent
namespace RectangularH3.Four.V24
open Matrix
open scoped BigOperators Matrix
noncomputable section

/-- The literal difference C_j(z_i)-B_i(y_j) in the original labelled
arm columns. The reverse pair is the same construction with i,j swapped. -/
def pairedCrossDependency1550 {a b c r:ℕ}
    (y:Fin r→Fin b→ℂ) (z:Fin r→Fin c→ℂ) (i j:Fin r) :
    ArmIndex a b c r→ℂ := fun q =>
  match q.2 with
  | .inl _=>0
  | .inr (.inl v)=>if q.1=i then -(y j v) else 0
  | .inr (.inr k)=>if q.1=j then z i k else 0

theorem paired_cross_action1550 {a b c r:ℕ}
    (x:Fin r→Fin a→ℂ) (y:Fin r→Fin b→ℂ) (z:Fin r→Fin c→ℂ) (i j:Fin r) :
    (tangentMatrix x y z).mulVec (pairedCrossDependency1550 y z i j)=
      fun (h,v,k)=>(x j h-x i h)*y j v*z i k := by
  classical
  funext ⟨h,v,k⟩
  rw [tangentMatrix_action]
  simp only [pairedCrossDependency1550,zero_mul,zero_add,mul_ite,mul_zero]
  rw [Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq',mul_assoc]
  ring

/-- For one equal-slope pair, the exact original differences are base
kernel columns. Their actual first-order images are the two physical
velocity differences; no formal derivative or unrelated rank assumed. -/
theorem paired_cross_first_order1550 {a b c r:ℕ}
    (x p:Fin r→Fin a→ℂ) (y:Fin r→Fin b→ℂ) (z:Fin r→Fin c→ℂ) (i j:Fin r)
    (hx:x i=x j) :
    (tangentMatrix x y z).mulVec (pairedCrossDependency1550 y z i j)=0 ∧
    (tangentMatrix (fun q h=>x q h+p q h) y z-tangentMatrix x y z).mulVec
      (pairedCrossDependency1550 y z i j)=fun (h,v,k)=>(p j h-p i h)*y j v*z i k := by
  have hzero:(tangentMatrix x y z).mulVec (pairedCrossDependency1550 y z i j)=0 := by
    rw [paired_cross_action1550]
    ext ⟨h,v,k⟩
    change (x j h-x i h)*y j v*z i k=0
    rw [hx,sub_self,zero_mul,zero_mul]
  refine ⟨hzero,?_⟩
  rw [Matrix.sub_mulVec,hzero,sub_zero,paired_cross_action1550]
  funext ⟨h,v,k⟩
  change (x j h+p j h-(x i h+p i h))*y j v*z i k=(p j h-p i h)*y j v*z i k
  rw [hx]
  ring

#print axioms paired_cross_action1550
#print axioms paired_cross_first_order1550
end
end RectangularH3.Four.V24

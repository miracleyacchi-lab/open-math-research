import FourPairedP2Actual1550
namespace RectangularH3.Four.V24
open Matrix
open scoped BigOperators Matrix
noncomputable section

/-- With the chosen common finite A0⁻¹, alter only each actual mark's
preceding row. The initial ordinary row Pinit is retained exactly.
This is the original §6.21 solve with a nonzero prescribed initial
ordinary image, unlike the zero-initial auxiliary solve. -/
theorem paired_predecessor_keep_initial1716 {R:Type*} [Fintype R] {M D k:ℕ}
    (pre:Fin D↪R) (t:Fin M→ℂ) (Y:Matrix R (Fin M) ℂ) (w:Fin D→Fin M→ℂ)
    (x:ℂ) (Pinit:Matrix (Fin k) R ℂ) (T:Fin D→Fin k→ℂ)
    (hOnto:Function.Surjective (Matrix.of (fun j a=>∑ i,
      w j i*Y (pre a) i/(1-t i*x))).mulVec) :
    ∃P2:Matrix (Fin k) R ℂ,
      (∀h r,(∀j,pre j≠r)→P2 h r=Pinit h r) ∧
      ∀j h,∑ i:Fin M,w j i*(P2.mulVec (fun r=>Y r i) h)/(1-t i*x)=T j h := by
  classical
  let base (j:Fin D) (h:Fin k):ℂ:=
    ∑i:Fin M,w j i*(Pinit.mulVec (fun r=>Y r i) h)/(1-t i*x)
  choose coeff hCoeff using fun h:Fin k=>hOnto (fun j=>T j h-base j h)
  let Padd:Matrix (Fin k) R ℂ:=fun h r=>∑ a:Fin D,if pre a=r then coeff h a else 0
  let P2:=Pinit+Padd
  refine ⟨P2,?_,?_⟩
  · intro h r hr
    change Pinit h r+(∑ a:Fin D,if pre a=r then coeff h a else 0)=Pinit h r
    simp [hr]
  · intro j h
    have hRead (i:Fin M):Padd.mulVec (fun r=>Y r i) h=
        ∑ a:Fin D,coeff h a*Y (pre a) i:=by
      unfold Matrix.mulVec dotProduct Padd
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      simp
    have hCorr:(∑i:Fin M,w j i*(Padd.mulVec (fun r=>Y r i) h)/(1-t i*x))=
        T j h-base j h:=by
      simp_rw [hRead,Finset.mul_sum,div_eq_mul_inv,Finset.sum_mul]
      rw [Finset.sum_comm]
      calc
        _=∑ a:Fin D,(∑ i:Fin M,w j i*Y (pre a) i/(1-t i*x))*coeff h a:=by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _=T j h-base j h:=congrFun (hCoeff h) j
    unfold P2
    simp only [Matrix.add_mulVec,Pi.add_apply,mul_add,add_div,Finset.sum_add_distrib]
    change base j h+_=T j h
    rw [hCorr]
    ring

#print axioms paired_predecessor_keep_initial1716
end
end RectangularH3.Four.V24

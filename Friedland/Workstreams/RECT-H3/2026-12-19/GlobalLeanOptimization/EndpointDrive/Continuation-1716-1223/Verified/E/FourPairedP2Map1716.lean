import FourPairedP2Actual1550
namespace RectangularH3.Four.V24
open Matrix
open scoped BigOperators Matrix
noncomputable section

/-- Solve the original reciprocal marked-image equations by ONE linear
map P2 supported on the actual predecessor rows of the same Y.
The finite pole-free A0 inverse is obtained from the same moment
frame; the target column vectors are not changed in this solve. -/
theorem paired_predecessor_map1716 {R:Type*} [Fintype R] {M D k:ℕ}
    (row:R↪Fin M) (mark:Fin D↪Fin M) (pre:Fin D↪R)
    (hp:∀j,(row (pre j)).val+1=(mark j).val)
    (hdis:∀x j,row x≠mark j)
    (t:Fin M→ℂ) (Y:Matrix R (Fin M) ℂ) (w:Fin D→Fin M→ℂ)
    (hY:∀j,Y.mulVec (w j)=0)
    (hMoment:∀j i x u,u-1≤(mark j).val →
      markedMoment1405 t Y w u j i x =
        if (row x).val≤(mark j).val ∧ (mark j).val-(row x).val<u
        then t i^(u-1-((mark j).val-(row x).val)) else 0)
    (T:Fin D→Fin k→ℂ) :
    ∃x:ℂ,x≠0 ∧ (∀i,1-t i*x≠0) ∧
      ∃P2:Matrix (Fin k) R ℂ,
        (∀h r,(∀j,pre j≠r)→P2 h r=0) ∧
        ∀j h,∑ i:Fin M,w j i*(P2.mulVec (fun r=>Y r i) h)/(1-t i*x)=T j h := by
  classical
  obtain ⟨x,hx,hPole,hDet,hOnto⟩:=paired_marked_predecessor_open1550 row mark pre hp hdis t Y w hY hMoment
  choose coeff hCoeff using fun h:Fin k=>hOnto (fun j=>T j h)
  let P2:Matrix (Fin k) R ℂ:=fun h r=>∑ a:Fin D, if pre a=r then coeff h a else 0
  refine ⟨x,hx,hPole,P2,?_,?_⟩
  · intro h r hr
    simp [P2,hr]
  · intro j h
    have hRead (i:Fin M):P2.mulVec (fun r=>Y r i) h=∑ a:Fin D,coeff h a*Y (pre a) i:=by
      unfold Matrix.mulVec dotProduct P2
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      simp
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
      _=T j h:=congrFun (hCoeff h) j

#print axioms paired_predecessor_map1716
end
end RectangularH3.Four.V24

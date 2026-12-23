import WidthRowKernelLift1405
import WidthSecBlock1405
namespace RectangularH3.WidthStep
open Matrix MvPolynomial
open scoped BigOperators

variable {E A B C : Type*}
  [Fintype E] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq E] [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- Same original raw and the same physical derivative. The
non-incidence of other secured edges to this high row is expressed
by hD, itself supplied by the accepted native schedule. -/
theorem sec_derivative_read1405 (f g : E→A) (s : A→ℂ)
    (i l : A) (sec : E) (v : WidthRaw E A B C→ℂ) (d : E→A→ℂ)
    (hD : ∀ e : {e // edgeInc1405 f g i e},∀ j,
        d e.val j=if e.val=sec then if j=l then 1 else 0 else 0)
    (q : NewTen A B C→ℂ)
    (hq : (quotientAt1302 s (fromEdges1140 f g v))ᵀ.mulVec q=0) :
    let M:=quotientAt1302 s (fromEdges1140 f g v)
    let N:=quotientAt1302 s (shiftRaw1302 (fromEdges1140 f g v) d 1)-M
    (N*rowVelocity1405 f g s i)ᵀ.mulVec q=
      ((secDerivative1405 f g s i l sec).map (eval v))ᵀ.mulVec (physicalRow1338 q l) := by
  classical
  let w := fromEdges1140 f g v
  let M := quotientAt1302 s w
  let N := quotientAt1302 s (shiftRaw1302 w d 1)-M
  let W : Matrix (AllArms E A B C) _ ℂ := rowVelocity1405 f g s i
  let D := (secDerivative1405 f g s i l sec).map (eval v)
  change (N*W)ᵀ.mulVec q=Dᵀ.mulVec (physicalRow1338 q l)
  rw [Matrix.transpose_mul,←Matrix.mulVec_mulVec]
  funext j
  change dotProduct (W.col j) (Nᵀ.mulVec q)=_
  rw [dotProduct_comm,Matrix.mulVec_transpose,←Matrix.dotProduct_mulVec]
  rcases j with e|e|j
  · have hW : W.col (.inl e)=normalBVelocity1302 s e.val i (otherEnd1405 f g i e.val) := rfl
    rw [hW,normal_B_velocity_read1302]
    by_cases he : e.val=sec
    · rw [show normalBPair1302 N q s e.val i _=
          ((s (otherEnd1405 f g i e.val)-s l)/(s (otherEnd1405 f g i e.val)-s i))*
            edgeBResidual1302 s w q e.val l from
          secured_B_one_slot1302 s w q hq d e.val i _ l (by intro j; rw [hD e j,if_pos he])]
      simp [D,secDerivative1405,Matrix.mulVec,dotProduct,Matrix.transpose_apply,
        Matrix.map_apply,he,Fintype.sum_sum_type,edgeBResidual1302,w,physicalRow1338,
        rawY1140,fromEdges1140,Finset.mul_sum,mul_assoc]
    · rw [show normalBPair1302 N q s e.val i _=0 from by
          rw [normal_B_derivative1302 s w q hq d e.val i _]
          simp [hD,he]]
      simp [D,secDerivative1405,Matrix.mulVec,dotProduct,Matrix.transpose_apply,
        Matrix.map_apply,he,Fintype.sum_sum_type]
  · have hW : W.col (.inr (.inl e))=normalCVelocity1302 s e.val i (otherEnd1405 f g i e.val) := rfl
    rw [hW,normal_C_velocity_read1302]
    by_cases he : e.val=sec
    · rw [show normalCPair1302 N q s e.val i _=
          ((s (otherEnd1405 f g i e.val)-s l)/(s (otherEnd1405 f g i e.val)-s i))*
            edgeCResidual1302 s w q e.val l from
          secured_C_one_slot1302 s w q hq d e.val i _ l (by intro j; rw [hD e j,if_pos he])]
      simp [D,secDerivative1405,Matrix.mulVec,dotProduct,Matrix.transpose_apply,
        Matrix.map_apply,he,Fintype.sum_sum_type,edgeCResidual1302,w,physicalRow1338,
        rawZ1140,fromEdges1140,Finset.mul_sum,mul_assoc]
    · rw [show normalCPair1302 N q s e.val i _=0 from by
          rw [normal_C_derivative1302 s w q hq d e.val i _]
          simp [hD,he]]
      simp [D,secDerivative1405,Matrix.mulVec,dotProduct,Matrix.transpose_apply,
        Matrix.map_apply,he,Fintype.sum_sum_type]
  · have hW : W.col (.inr (.inr j))=Pi.single (.inr j.val,.inl i) (1:ℂ) := rfl
    rw [hW,Matrix.mulVec_single_one]
    have hCol : N.col (.inr j.val,.inl i)=0 := by
      funext k
      change quotientAt1302 s (shiftRaw1302 w d 1) k (.inr j.val,.inl i)-
        M k (.inr j.val,.inl i)=0
      rw [new_arm_shift_invariant1302,sub_self]
    rw [hCol,dotProduct_zero]
    simp [D,secDerivative1405,Matrix.mulVec,dotProduct,Matrix.transpose_apply,
      Matrix.map_apply]

#print axioms sec_derivative_read1405
end RectangularH3.WidthStep

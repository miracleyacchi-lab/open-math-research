import WidthRowVelocity1405
namespace RectangularH3.WidthStep
open Matrix MvPolynomial
open scoped BigOperators

variable {E A B C : Type*}
  [Fintype E] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq E] [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- Literal row velocities have exactly the specified reduced-row
matrix after passing to the quotient by physical own-arm columns. -/
theorem row_velocity_own_read1405 (f g : E→A) (hfg : ∀ e,f e≠g e)
    (s : A→ℂ) (hs : Function.Injective s) (v : WidthRaw E A B C→ℂ)
    (q : NewTen A B C→ℂ)
    (hq : (quotientAt1302 s (fromEdges1140 f g v)*ownVelocitySelector1302)ᵀ.mulVec q=0)
    (i : A) :
    (quotientAt1302 s (fromEdges1140 f g v)*rowVelocity1405 f g s i)ᵀ.mulVec q=
      ((activeRowMatrix1338 (edgeInc1405 f g) s i).map (eval v))ᵀ.mulVec
        (physicalRow1338 q i) := by
  classical
  let M := quotientAt1302 s (fromEdges1140 f g v)
  let W : Matrix (AllArms E A B C) _ ℂ := rowVelocity1405 f g s i
  let R := (activeRowMatrix1338 (edgeInc1405 f g) s i).map (eval v)
  change (M*W)ᵀ.mulVec q=Rᵀ.mulVec (physicalRow1338 q i)
  rw [Matrix.transpose_mul,←Matrix.mulVec_mulVec]
  funext j
  change dotProduct (W.col j) (Mᵀ.mulVec q)=_
  rw [dotProduct_comm,Matrix.mulVec_transpose,←Matrix.dotProduct_mulVec]
  rcases j with e|e|j
  · have hW : W.col (.inl e)=normalBVelocity1302 s e.val i (otherEnd1405 f g i e.val) := rfl
    rw [hW,normal_B_edge_own1405 f g hfg s hs v q hq i e]
    symm
    have he : edgeInc1405 f g i e.val := e.property
    simp [R,activeRowMatrix1338,Matrix.mulVec,dotProduct,Matrix.transpose_apply,
      activeRowEmbed1338,rowMatrix1140,he,Fintype.sum_sum_type,oldYEval1140]
  · have hW : W.col (.inr (.inl e))=normalCVelocity1302 s e.val i (otherEnd1405 f g i e.val) := rfl
    rw [hW,normal_C_edge_own1405 f g hfg s hs v q hq i e]
    symm
    have he : edgeInc1405 f g i e.val := e.property
    simp [R,activeRowMatrix1338,Matrix.mulVec,dotProduct,Matrix.transpose_apply,
      activeRowEmbed1338,rowMatrix1140,he,Fintype.sum_sum_type,oldZEval1140]
  · have hW : W.col (.inr (.inr j))=Pi.single (.inr j.val,.inl i) (1:ℂ) := rfl
    rw [hW,Matrix.mulVec_single_one,dotProduct_comm]
    change Mᵀ.mulVec q (.inr j.val,.inl i)=_
    rw [foreign_arm_own1405 f g s v q hq i j.val]
    symm
    simp only [R,activeRowMatrix1338,Matrix.mulVec,dotProduct,Matrix.transpose_apply,
      Matrix.map_apply,Matrix.submatrix_apply,id_eq,activeRowEmbed1338,rowMatrix1140,
      map_mul,map_sub,eval_C,eval_X,Fintype.sum_sum_type,Fintype.sum_unique]
    simp_rw [mul_assoc,←Finset.mul_sum]
    simp [newUEval1140,newVEval1140,add_assoc]

/-- A kernel of the mathematical high row really lifts to a kernel
of the original projected physical matrix. The actual correction
uses only its original own-arm columns. Their derivative is zero,
so the first-order action of the lifted kernel is unchanged. -/
theorem row_kernel_physical_lift1405
    (f g : E→A) (hfg : ∀ e,f e≠g e) (s : A→ℂ) (hs : Function.Injective s)
    (v : WidthRaw E A B C→ℂ) (i : A)
    (u : ActiveRowCol1338 (edgeInc1405 f g) i→ℂ)
    (hu : ((activeRowMatrix1338 (edgeInc1405 f g) s i).map (eval v)).mulVec u=0)
    (d : E→A→ℂ) :
    let M := quotientAt1302 s (fromEdges1140 f g v)
    let N := quotientAt1302 s (shiftRaw1302 (fromEdges1140 f g v) d 1)-M
    ∃ z : AllArms E A B C→ℂ, M.mulVec z=0 ∧
      N.mulVec z=N.mulVec ((rowVelocity1405 f g s i).mulVec u) := by
  classical
  let w := fromEdges1140 f g v
  let M := quotientAt1302 s w
  let N := quotientAt1302 s (shiftRaw1302 w d 1)-M
  let W : Matrix (AllArms E A B C) _ ℂ := rowVelocity1405 f g s i
  let O : Matrix (AllArms E A B C) (Arms A A (Plus B) (Plus C)) ℂ := ownVelocitySelector1302
  let z := W.mulVec u
  have hTest (q : NewTen A B C→ℂ) (hq : (M*O)ᵀ.mulVec q=0) :
      dotProduct q (M.mulVec z)=0 := by
    change dotProduct q (M.mulVec (W.mulVec u))=0
    rw [Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose]
    rw [row_velocity_own_read1405 f g hfg s hs v q hq i]
    rw [Matrix.mulVec_transpose,←Matrix.dotProduct_mulVec,hu,dotProduct_zero]
  obtain ⟨b,hb⟩:=own_compensation_kernel1302 M O z hTest
  refine ⟨z-O.mulVec b,hb,?_⟩
  change N.mulVec (z-O.mulVec b)=N.mulVec z
  rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec]
  have hn : N*O=0 := own_velocity_derivative_zero1302 s w d
  rw [Matrix.mulVec_mulVec b N O,hn,Matrix.zero_mulVec,sub_zero]

#print axioms row_velocity_own_read1405
#print axioms row_kernel_physical_lift1405
end RectangularH3.WidthStep

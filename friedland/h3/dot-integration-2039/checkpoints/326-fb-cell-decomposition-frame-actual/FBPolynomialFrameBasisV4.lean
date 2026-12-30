import FBActualFrameAmbientV3
import FBPolyMatrixEvalV4

/- Exact polynomial chart to actual annihilator basis.  It uses the
   genuine frame on physical radial columns, a nonzero complement
   determinant, and the literal normalized adjugate. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K : Type*} [Field K]

variable {R E J : Type*} [Fintype R] [Fintype E]
variable [DecidableEq R] [DecidableEq E]

/-- Every valid point of the literal rational frame chart produces a real
    radial matrix and an annihilator basis, and the original record matrix
    is the actual product of representatives with that basis.  No claim
    is made of the chart's surjective slope here. -/
theorem actual_polynomial_frame_basis
    (M : Matrix (R⊕E) (R⊕E) (Polynomial K))
    (H : Matrix E (R⊕E) (Polynomial K)) (P : Matrix (R⊕E) J (Polynomial K))
    (zeroRad : ∀ e r,H e (.inl r)=0) (t:K)
    (den : M.det.eval t≠0) (guard : (H.submatrix id Sum.inr).det.eval t≠0) :
    let Rad := (M.map (Polynomial.evalRingHom t)).transpose.submatrix Sum.inl id
    let V := (P.map (Polynomial.evalRingHom t)).transpose
    ∃ N : Matrix (R⊕E) E K,
      Function.Surjective Rad.mulVec ∧ Function.Injective N.mulVec ∧
      LinearMap.range N.mulVecLin=LinearMap.ker Rad.mulVecLin ∧
      ∀ j e,(V*N) j e=((H*M.adjugate*P) e j).eval t/M.det.eval t := by
  classical
  dsimp only
  let Mt:=M.map (Polynomial.evalRingHom t)
  let Ht:=H.map (Polynomial.evalRingHom t)
  let Pt:=P.map (Polynomial.evalRingHom t)
  let A:=M.adjugate.map (Polynomial.evalRingHom t)
  let L:= (M.det.eval t)⁻¹ • A
  let Ct:=Ht.submatrix id Sum.inr
  let Cinv:=Ct.det⁻¹ • Ct.adjugate
  have hma:Mt*A=M.det.eval t•(1:Matrix (R⊕E) (R⊕E) K) := by
    have h:=congrArg (fun X:Matrix (R⊕E) (R⊕E) (Polynomial K)=>X.map (Polynomial.evalRingHom t)) (Matrix.mul_adjugate M)
    simpa only [eval_matrix_mul,eval_matrix_smul,eval_matrix_one,Mt,A] using h
  have ham:A*Mt=M.det.eval t•(1:Matrix (R⊕E) (R⊕E) K) := by
    have h:=congrArg (fun X:Matrix (R⊕E) (R⊕E) (Polynomial K)=>X.map (Polynomial.evalRingHom t)) (Matrix.adjugate_mul M)
    simpa only [eval_matrix_mul,eval_matrix_smul,eval_matrix_one,Mt,A] using h
  have ml:Mt*L=1 := by
    change Mt*((M.det.eval t)⁻¹ • A)=1
    rw [Matrix.mul_smul,hma,smul_smul,inv_mul_cancel₀ den,one_smul]
  have lm:L*Mt=1 := by
    change ((M.det.eval t)⁻¹ • A)*Mt=1
    rw [Matrix.smul_mul,ham,smul_smul,inv_mul_cancel₀ den,one_smul]
  have hdC:Ct.det≠0 := by
    have h: (H.submatrix id Sum.inr).det.eval t=Ct.det := by
      change (Polynomial.evalRingHom t) (H.submatrix id Sum.inr).det=Ct.det
      rw [RingHom.map_det]
      rfl
    rw [←h]
    exact guard
  have invC:=actual_frame_adjugate_inverse Ct hdC
  have hzero:∀ e r,Ht e (.inl r)=0 := by
    intro e r
    change (Polynomial.evalRingHom t) (H e (.inl r))=0
    rw [zeroRad,map_zero]
  have act:=actual_frame_quotient Mt L Ht Cinv ml lm hzero invC.1 invC.2
  refine ⟨(Ht*L).transpose,act.1,act.2.1,act.2.2,?_⟩
  intro j e
  change (Pt.transpose*(Ht*L).transpose) j e= _
  rw [←Matrix.transpose_mul]
  change ((Ht*L)*Pt) e j= _
  have ev : (H*M.adjugate*P).map (Polynomial.evalRingHom t)=Ht*A*Pt := by
    rw [eval_matrix_mul,eval_matrix_mul]
  have evE:=congrArg (fun X:Matrix E J K=>X e j) ev
  change ((H*M.adjugate*P) e j).eval t=(Ht*A*Pt) e j at evE
  rw [evE]
  change ((Ht*((M.det.eval t)⁻¹ • A))*Pt) e j=((Ht*A*Pt) e j)/M.det.eval t
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv]
  ac_rfl

#print axioms actual_polynomial_frame_basis
end RectangularH3.FBOriginalV24

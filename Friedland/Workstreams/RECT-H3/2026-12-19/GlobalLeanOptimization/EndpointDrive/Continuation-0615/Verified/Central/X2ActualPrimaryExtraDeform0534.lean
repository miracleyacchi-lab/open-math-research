import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.StdBasis
namespace RectangularH3.X2
open Matrix MvPolynomial LinearMap
open scoped BigOperators
variable {K B T N I : Type*} [Field K] [Fintype B] [Fintype T]
  [DecidableEq B] [DecidableEq T]
local notation "F" => (B⊕T)

/-- The primary q carry needs full owner projection onto, NOT basic
projection onto. The desired residual columns can be reached at parameter
1 even if their frame is singular there. At parameter 0 the domain
change is identity, so its determinant is a nonzero polynomial.
All basic-supported vectors and protected extra columns stay fixed
throughout the deformation. -/
theorem x2_actual_primary_extra_deform0534
    (Y : Matrix N F K) (P : (N→K)→ₗ[K](I→K))
    (hP : Function.Surjective (P.comp Y.mulVecLin))
    (keep : Finset T) (y : T→I→K)
    (hKeep : ∀ q∈keep,y q=P (Y.col (.inr q))) :
    ∃ Cmat : Matrix F F (MvPolynomial Unit K),
      eval 0 Cmat.det≠0 ∧
      (∀ t : Unit→K,∀ x:F→K,(∀ q:T,x (.inr q)=0)→(Cmat.map (eval t)).mulVec x=x) ∧
      (∀ t : Unit→K,∀ q∈keep,(Y*(Cmat.map (eval t))).col (.inr q)=Y.col (.inr q)) ∧
      (∀ q,P ((Y*(Cmat.map (eval (1 : Unit→K)))).col (.inr q))=y q) := by
  classical
  let v (q : T) : F→K := if q∈keep then 0 else (hP (y q-P (Y.col (.inr q)))).choose
  have hv (q:T) : P (Y.mulVec (v q))=y q-P (Y.col (.inr q)) := by
    by_cases hq:q∈keep
    · rw [show v q=0 from if_pos hq,hKeep q hq,Matrix.mulVec_zero,map_zero,sub_self]
    · simpa only [v,if_neg hq,LinearMap.comp_apply,Matrix.mulVecLin_apply] using
        (hP (y q-P (Y.col (.inr q)))).choose_spec
  let Z : Matrix F F K := fun i j=>Sum.elim (fun _=>0) (fun q=>v q i) j
  let Cmat : Matrix F F (MvPolynomial Unit K) := 1 + (X () : MvPolynomial Unit K) • (Z.map (C : K →+* MvPolynomial Unit K))
  have he (t : Unit→K) : Cmat.map (eval t)=1+t () • Z := by
    ext i j
    change eval t ((1 : Matrix F F (MvPolynomial Unit K)) i j+X ()*C (Z i j)) =
      (1 : Matrix F F K) i j+t ()*Z i j
    rw [map_add,map_mul,eval_X,eval_C]
    congr 1
    by_cases hij : i=j <;> simp [Matrix.one_apply,hij]
  have hZ (x:F→K) (hx : ∀ q:T,x (.inr q)=0) : Z.mulVec x=0 := by
    funext i
    change ∑ l:F,Z i l*x l=0
    apply Finset.sum_eq_zero
    rintro (l|q) _
    · simp [Z]
    · rw [hx,mul_zero]
  have hC (t : Unit→K) (x:F→K) (hx : ∀ q:T,x (.inr q)=0) :
      (Cmat.map (eval t)).mulVec x=x := by
    rw [he,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,hZ x hx,smul_zero,add_zero]
  have hCol (t : Unit→K) (q:T) :
      (Cmat.map (eval t)).col (.inr q)=Pi.basisFun K F (.inr q)+t () • v q := by
    rw [he]
    funext i
    by_cases hi : i=.inr q <;> simp [Pi.basisFun_apply,Z,hi] <;> rfl
  have hRead (q:T) : Y.mulVec (Pi.basisFun K F (.inr q))=Y.col (.inr q) := by
    funext i
    simp [Matrix.mulVec,dotProduct,Pi.basisFun_apply,Pi.single_apply]
  refine ⟨Cmat,?_,hC,?_,?_⟩
  · rw [(eval (0 : Unit→K)).map_det]
    change (Cmat.map (eval 0)).det≠0
    rw [he]
    simp
  · intro t q hq
    change Y.mulVec ((Cmat.map (eval t)).col (.inr q))=_
    rw [hCol,show v q=0 from if_pos hq,smul_zero,add_zero,hRead]
  · intro q
    change P (Y.mulVec ((Cmat.map (eval (1 : Unit→K))).col (.inr q)))=_
    rw [hCol]
    change P (Y.mulVec (Pi.basisFun K F (.inr q)+(1:K) • v q))=_
    rw [one_smul,Matrix.mulVec_add,map_add,hRead,hv,add_sub_cancel]
#print axioms x2_actual_primary_extra_deform0534
end RectangularH3.X2

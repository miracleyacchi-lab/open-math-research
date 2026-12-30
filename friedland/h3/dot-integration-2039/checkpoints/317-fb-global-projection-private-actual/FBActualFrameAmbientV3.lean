import FBActualFrameQuotient
import Mathlib.LinearAlgebra.Matrix.Adjugate

/- Exact ambient-index form of the verified moving-frame quotient.  The
   coordinate equivalence is one fixed ambient reindexing, not a change
   of physical factor labels. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K R E U J : Type*} [Field K] [Fintype R] [Fintype E] [Fintype U]
variable [DecidableEq R] [DecidableEq E]

omit [DecidableEq R] [DecidableEq E] in
theorem frame_basis_reindex (e : U ≃ R⊕E)
    (Rad : Matrix R (R⊕E) K) (N : Matrix (R⊕E) E K)
    (sur : Function.Surjective Rad.mulVec) (inj : Function.Injective N.mulVec)
    (ker : LinearMap.range N.mulVecLin=LinearMap.ker Rad.mulVecLin) :
    let Rad' : Matrix R U K := Rad.submatrix id e
    let N' : Matrix U E K := N.submatrix e id
    Function.Surjective Rad'.mulVec ∧ Function.Injective N'.mulVec ∧
      LinearMap.range N'.mulVecLin=LinearMap.ker Rad'.mulVecLin := by
  classical
  dsimp only
  let Rad' := Rad.submatrix id e
  let N' := N.submatrix e id
  have hr (x : U→K) : Rad'.mulVec x=Rad.mulVec (fun i=>x (e.symm i)) := by
    funext r
    change (∑ u:U,Rad r (e u)*x u)=∑ i:R⊕E,Rad r i*x (e.symm i)
    simpa only [Equiv.symm_apply_apply] using (Equiv.sum_comp e (fun i=>Rad r i*x (e.symm i)))
  have hn (x : E→K) (u:U) : N'.mulVec x u=N.mulVec x (e u):=rfl
  refine ⟨?_,?_,?_⟩
  · intro y
    obtain ⟨x,hx⟩:=sur y
    refine ⟨fun u=>x (e u),?_⟩
    rw [hr]
    simpa only [Equiv.apply_symm_apply] using hx
  · intro x y h
    apply inj
    funext i
    have z:=congrFun h (e.symm i)
    change N'.mulVec x (e.symm i)=N'.mulVec y (e.symm i) at z
    calc
      N.mulVec x i = N'.mulVec x (e.symm i) := by rw [hn,Equiv.apply_symm_apply]
      _ = N'.mulVec y (e.symm i) := z
      _ = N.mulVec y i := by rw [hn,Equiv.apply_symm_apply]
  · ext x
    rw [LinearMap.mem_range,LinearMap.mem_ker]
    constructor
    · rintro ⟨v,hv⟩
      change N'.mulVec v=x at hv
      have h : N.mulVec v=(fun i=>x (e.symm i)) := by
        funext i
        have z:=congrFun hv (e.symm i)
        simpa only [hn,Equiv.apply_symm_apply] using z
      have hx : (fun i=>x (e.symm i))∈LinearMap.range N.mulVecLin := ⟨v,h⟩
      rw [ker,LinearMap.mem_ker] at hx
      change Rad'.mulVec x=0
      rw [hr]
      exact hx
    · intro hx
      change Rad'.mulVec x=0 at hx
      rw [hr] at hx
      have hh : (fun i=>x (e.symm i))∈LinearMap.ker Rad.mulVecLin := hx
      rw [←ker,LinearMap.mem_range] at hh
      obtain ⟨v,hv⟩:=hh
      change N.mulVec v=(fun i=>x (e.symm i)) at hv
      refine ⟨v,?_⟩
      change N'.mulVec v=x
      funext u
      have z:=congrFun hv (e u)
      simpa only [hn,Equiv.symm_apply_apply] using z

/-- An actual adjugate normalized by the nonzero determinant supplies
    precisely a two-sided inverse; no computational inversion needed. -/
theorem actual_frame_adjugate_inverse {N:Type*} [Fintype N] [DecidableEq N]
    (M : Matrix N N K) (hd : M.det≠0) :
    M*(M.det⁻¹ • M.adjugate)=1 ∧ (M.det⁻¹ • M.adjugate)*M=1 := by
  constructor
  · rw [Matrix.mul_smul,Matrix.mul_adjugate,smul_smul,inv_mul_cancel₀ hd,one_smul]
  · rw [Matrix.smul_mul,Matrix.adjugate_mul,smul_smul,inv_mul_cancel₀ hd,one_smul]

#print axioms frame_basis_reindex
#print axioms actual_frame_adjugate_inverse
end RectangularH3.FBOriginalV24

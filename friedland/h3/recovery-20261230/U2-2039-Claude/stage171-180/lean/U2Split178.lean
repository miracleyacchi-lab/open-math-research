import U2Split177
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7200000
set_option maxRecDepth 45000
variable {σ I E : Type*} [Fintype I] [AddCommGroup E] [Module ℂ E]

theorem top178 (e:(I→ℂ) ≃ₗ[ℂ] E) (S:(σ→ℂ)→Set E) (x:σ→ℂ)
    (top:span ℂ (S x)=⊤)
    (h:∀v∈S x,∃p:I→MvPolynomial σ ℂ,V177 e x p=v ∧ ∀y,V177 e y p∈span ℂ (S y)):
    Holds177 (fun y=>span ℂ (S y)=⊤):=by
  classical
  have one (j:I):e (fun i=>if i=j then 1 else 0)∈span ℂ (S x):=by rw [top];trivial
  choose p basis mem using fun j=>extend177 e S x h _ (one j)
  let M:Matrix I I (MvPolynomial σ ℂ):=Matrix.of fun i j=>p j i
  have point:M.map (MvPolynomial.eval x)=1:=by
    ext i j
    have u:=congrFun (e.injective (basis j)) i
    rw [Matrix.one_apply]
    exact u
  refine ⟨M.det,fun bad=>?_,fun y hy=>?_⟩
  · have t:=det_map_eval M x
    rw [point,Matrix.det_one,bad,map_zero] at t
    exact one_ne_zero t
  let A:=M.map (MvPolynomial.eval y)
  have u:IsUnit A.det:=(isUnit_iff_ne_zero.mpr (by unfold A;rw [det_map_eval];exact hy))
  change span ℂ (S y)=⊤
  rw [eq_top_iff]
  intro v _
  let q:=A⁻¹.mulVec (e.symm v)
  have qv:A.mulVec q=e.symm v:=by
    unfold q
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv A u,Matrix.one_mulVec]
  have eq:∑j,q j • V177 e y (p j)=v:=by
    simp only [V177,←map_smul,←map_sum]
    apply e.symm.injective
    rw [LinearEquiv.symm_apply_apply,←qv]
    funext i
    simp only [Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    refine sum_congr rfl (fun j _=>?_ )
    exact mul_comm _ _
  rw [←eq]
  exact sum_mem (fun j _=>smul_mem _ (q j) (mem j y))

#print axioms top178
end
end RectangularH3.U2Jan

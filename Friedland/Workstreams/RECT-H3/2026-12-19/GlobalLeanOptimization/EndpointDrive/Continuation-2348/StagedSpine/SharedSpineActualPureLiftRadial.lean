import SharedSpineContactIdentity
import SharedSpineContactActualContain

namespace RectangularH3.SharedSpine
open Module LinearMap TensorProduct
open scoped TensorProduct
variable {C V : Type*} [AddCommGroup C] [Module ℂ C]
    [AddCommGroup V] [Module ℂ V]

/-- Recover genuine third velocities on the same radial basis, with no
auxiliary radial directions. The projected pure lift and the unquotiented
three-arm pure lift are identical modulo exactly the original radial span. -/
theorem lift_projected_pure_via_literal_radial_basis
    {I : Type*} [Fintype I] (R : Submodule ℂ V) (b : Basis I ℂ R)
    (x : C ⊗[ℂ] V) (e : C) (v : V)
    (h : R.mkQ.lTensor C x = e ⊗ₜ[ℂ] R.mkQ v) :
    ∃ u : I → C, x + ∑ i, u i ⊗ₜ[ℂ] (b i : V) = e ⊗ₜ[ℂ] v := by
  classical
  let E := (e ⊗ₜ[ℂ] v) - x
  have hE : R.mkQ.lTensor C E = 0 := by
    rw [show E = e ⊗ₜ[ℂ] v - x from rfl,map_sub,LinearMap.lTensor_tmul,h,sub_self]
  let τ := TensorProduct.comm ℂ C V
  let τq := TensorProduct.comm ℂ C (V ⧸ R)
  have hcomm (w : C ⊗[ℂ] V) :
      R.mkQ.rTensor C (τ w) = τq (R.mkQ.lTensor C w) := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [τ,τq,LinearMap.rTensor_tmul,LinearMap.lTensor_tmul]
    | add a b ha hb => simp [map_add,ha,hb]
  have hτ : τ E ∈ LinearMap.ker (R.mkQ.rTensor C) := by
    rw [LinearMap.mem_ker,hcomm,hE,map_zero]
  rw [ker_rTensor_complex, Submodule.ker_mkQ] at hτ
  obtain ⟨w,hw⟩ := hτ
  let τR := TensorProduct.comm ℂ C R
  have hτ' (w : C ⊗[ℂ] R) :
      R.subtype.rTensor C (τR w) = τ (R.subtype.lTensor C w) := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [τ,τR,LinearMap.rTensor_tmul,LinearMap.lTensor_tmul]
    | add a b ha hb => simp [map_add,ha,hb]
  have hz : R.subtype.lTensor C (τR.symm w) = E := by
    apply τ.injective
    rw [← hτ',τR.apply_symm_apply]
    exact hw
  let f : (I → C) →ₗ[ℂ] C ⊗[ℂ] R :=
    ∑ i, ((TensorProduct.mk ℂ C R).flip (b i)).comp (LinearMap.proj i)
  have hf (u : I → C) : f u = ∑ i, u i ⊗ₜ[ℂ] b i := by
    simp [f]
  have hs : Function.Surjective f := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => exact ⟨0,map_zero f⟩
    | tmul a v =>
      refine ⟨fun i => b.repr v i • a,?_⟩
      have hb : a ⊗ₜ[ℂ] v = ∑ i, a ⊗ₜ[ℂ] ((b.repr v i) • b i) := by
        have hrepr := congrArg (fun p : R => a ⊗ₜ[ℂ] p) (b.sum_repr v).symm
        simpa only [TensorProduct.tmul_sum] using hrepr
      rw [hf,hb]
      apply Finset.sum_congr rfl
      intro i _
      rw [TensorProduct.smul_tmul,TensorProduct.tmul_smul]
    | add v w hv hw =>
      obtain ⟨j,hj⟩ := hv
      obtain ⟨k,hk⟩ := hw
      exact ⟨j+k,by rw [map_add,hj,hk]⟩
  obtain ⟨u,hu⟩ := hs (τR.symm w)
  refine ⟨u,?_⟩
  rw [← hu,hf,map_sum] at hz
  simp only [LinearMap.lTensor_tmul] at hz
  change x + ∑ i, u i ⊗ₜ[ℂ] R.subtype (b i) = e ⊗ₜ[ℂ] v
  rw [hz]
  dsimp [E]
  abel

#print axioms lift_projected_pure_via_literal_radial_basis
end RectangularH3.SharedSpine

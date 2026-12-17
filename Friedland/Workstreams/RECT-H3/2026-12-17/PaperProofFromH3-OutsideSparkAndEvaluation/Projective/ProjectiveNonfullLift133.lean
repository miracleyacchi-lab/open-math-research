import ProjectiveSupportMotion133
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! CONTACT_FLAG, nonfull-support branch: a maximal fixed conormal
forces all v⊗e into the actual Jacobian range when e∈ker T and v
annihilates its support. This is the literal lift used before varying the
marked pairs; it is not the later contact-radical assertion. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module Polynomial TensorProduct
open scoped TensorProduct
noncomputable section
variable {K X Y : Type*} [Field K] [Infinite K]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

/-- Linear maps instead of chosen coordinates, using the already checked
polynomial first-coefficient rank identity. -/
theorem maximal_line_kernel_into_support133 (T S : X →ₗ[K] Y)
    (hmax : ∀ t : K, finrank K (LinearMap.range (T+t • S)) ≤ finrank K (LinearMap.range T)) :
    LinearMap.ker T ≤ (LinearMap.range T).comap S := by
  classical
  let bx := Module.finBasis K X
  let by₁ := Module.finBasis K Y
  let A := LinearMap.toMatrix bx by₁ T
  let E := LinearMap.toMatrix bx by₁ S
  let F := affineLine A E
  have hF (t : K) : atParam F t = LinearMap.toMatrix bx by₁ (T+t • S) := by
    change atParam (affineLine A E) t = _
    rw [atParam_line',map_add,map_smul]
  have h0 : atParam F 0 = A := by rw [hF,zero_smul,add_zero]
  have h1 : pCoeff 1 F = E := by
    apply Matrix.ext
    intro i j
    simp [F,pCoeff,affineLine,smul_eq_mul]
  have hr (t : K) : (atParam F t).rank = finrank K (LinearMap.range (T+t • S)) := by
    rw [hF,Matrix.rank_eq_finrank_range_toLin _ by₁ bx,Matrix.toLin_toMatrix]
  have hP := polynomial_first_coeff_maps_relations132 F 1 (by simp)
    (fun t _ => by rw [hr t,hr 0,zero_smul,add_zero]; exact hmax t)
  rw [h0,h1] at hP
  intro x hx
  have hx0 : bx.equivFun x ∈ LinearMap.ker A.mulVecLin := by
    apply LinearMap.mem_ker.mpr
    change LinearMap.toMatrix bx by₁ T *ᵥ bx.repr x = 0
    rw [LinearMap.toMatrix_mulVec_repr,LinearMap.mem_ker.mp hx,map_zero]
    rfl
  obtain ⟨u,hu⟩ : E.mulVecLin (bx.equivFun x) ∈ LinearMap.range A.mulVecLin := hP hx0
  let y := bx.equivFun.symm u
  have hy : (⇑(bx.repr y) : Fin (finrank K X) → K) = u := bx.equivFun.apply_symm_apply u
  refine ⟨y,by₁.equivFun.injective ?_⟩
  change (⇑(by₁.repr (T y)) : Fin (finrank K Y) → K) = ⇑(by₁.repr (S x))
  rw [← LinearMap.toMatrix_mulVec_repr bx by₁ T,← LinearMap.toMatrix_mulVec_repr bx by₁ S,hy]
  exact hu

variable {W C : Type*}
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  [AddCommGroup C] [Module K C] [FiniteDimensional K C]

def conormalView133 (φ : Module.Dual K (W ⊗[K] C)) : C →ₗ[K] Module.Dual K W :=
  (TensorProduct.curry φ).flip

omit [Infinite K] [FiniteDimensional K W] [FiniteDimensional K C] in
theorem conormal_tmul133 (φ : Module.Dual K (W ⊗[K] C)) (v : W) (e : C) :
    conormalView133 φ e v = φ (v ⊗ₜ[K] e) := by
  exact TensorProduct.curry_apply φ v e

theorem nonfull_support_jacobian_lift133
    (M : Submodule K (W ⊗[K] C)) (φ : Module.Dual K (W ⊗[K] C))
    (hφ : φ ∈ M.dualAnnihilator)
    (hmax : ∀ ψ ∈ M.dualAnnihilator, finrank K (LinearMap.range (conormalView133 ψ)) ≤
      finrank K (LinearMap.range (conormalView133 φ)))
    (v : W) (e : C)
    (hv : v ∈ (LinearMap.range (conormalView133 φ)).dualCoannihilator)
    (he : e ∈ LinearMap.ker (conormalView133 φ)) :
    v ⊗ₜ[K] e ∈ M := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff M _).mp
  intro ψ hψ
  have hline (t : K) : conormalView133 (φ+t • ψ) =
      conormalView133 φ + t • conormalView133 ψ := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro u
    simp only [conormal_tmul133,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  have hlin := maximal_line_kernel_into_support133 (conormalView133 φ) (conormalView133 ψ)
    (fun t => by rw [← hline]; exact hmax _ (M.dualAnnihilator.add_mem hφ
      (M.dualAnnihilator.smul_mem t hψ)))
  rw [← conormal_tmul133]
  exact (Submodule.mem_dualCoannihilator v).mp hv (conormalView133 ψ e) (hlin he)

#print axioms maximal_line_kernel_into_support133
#print axioms nonfull_support_jacobian_lift133
end
end RectangularH3.Projective

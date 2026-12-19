import CoreFanIntrinsicRecord321
import CoreFanJointPartialBlocks320
import CoreFanRecordVelocity281
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Intrinsic graph columns and literal scalar-slot columns, prepared
for the one joint rational Jacobian. Horizontal directions are a basis
of the actual compatible velocity space, not independent formal marks. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module
open scoped BigOperators
noncomputable section

theorem fan_matrix_of_basis_onto322 {E F σ τ : Type*}
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (v : Basis σ ℂ E) (G : E →ₗ[ℂ] F) (g : F ≃ₗ[ℂ] (τ → ℂ))
    (hG : Function.Surjective G) :
    Function.Surjective (Matrix.of fun i j => g (G (v j)) i).mulVec := by
  classical
  let L := g.toLinearMap.comp (G.comp v.equivFun.symm.toLinearMap)
  have hL : Function.Surjective L :=
    g.surjective.comp (hG.comp v.equivFun.symm.surjective)
  have hEq : L.toMatrix' = Matrix.of fun i j => g (G (v j)) i := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    change g (G (v.equivFun.symm (Pi.single j 1))) i = g (G (v j)) i
    have hx : v.equivFun.symm (Pi.single j 1) = v j := by
      rw [Basis.equivFun_symm_apply]
      simp [Pi.single_apply,ite_smul]
    rw [hx]
  rw [← hEq]
  intro y
  obtain ⟨u,hu⟩ := hL y
  exact ⟨u,(LinearMap.toMatrix'_mulVec L u).trans hu⟩

theorem fan_linear_comp_partials322 {τ κ : Type*} [Fintype τ] [Fintype κ]
    (E : (τ → ℂ) →ₗ[ℂ] (κ → ℂ))
    (f : ℂ → τ → ℂ) (v : τ → ℂ) (s : ℂ)
    (h : ∀ i, HasDerivAt (fun t => f t i) (v i) s) :
    ∀ j, HasDerivAt (fun t => E (f t) j) (E v j) s := by
  classical
  intro j
  have he (z : τ → ℂ) : E z j = ∑ i, z i * E (Pi.single i 1) j := by
    have hz : z = ∑ i, z i • (Pi.single i 1 : τ → ℂ) := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [hz]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have hf : (fun t => E (f t) j) = fun t => ∑ i, f t i * E (Pi.single i 1) j :=
    funext fun t => he (f t)
  rw [hf, he v]
  exact HasDerivAt.fun_sum (fun i _ => (h i).mul_const (E (Pi.single i 1) j))

/-- Exact input/output coordinate change for the physical slot derivative. -/
def fanSlotCurry322 {I J : Type*} : (I × J → ℂ) ≃ₗ[ℂ] (I → J → ℂ) where
  toFun f i j := f (i,j)
  invFun f p := f p.1 p.2
  left_inv f := by funext p; rcases p with ⟨i,j⟩; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem fan_scalar_joint_matrix322 {I Q : Type*} [Fintype I] [Fintype Q]
    [DecidableEq Q] {h B : ℕ}
    (Fcore : Fin h → Matrix Q (Fin B) ℂ) (Fbase : I → Matrix Q (Fin B) ℂ)
    (hCore : Function.Surjective
      (Matrix.of (fun j (v : Fin h × Fin B) => Fcore v.1 j v.2)).mulVec) :
    ∃ lam : ℂ, lam ≠ 0 ∧ ∃ (M : Matrix (I × Q) (I × (Fin h × Fin B)) ℂ),
      Function.Surjective M.mulVec ∧
      ∀ v,
        M *ᵥ v = fanSlotCurry322.symm (fanScalarVelocity281 lam Fcore Fbase (fanSlotCurry322 v)) := by
  classical
  obtain ⟨lam,hLam,hOnto⟩ := fan_scalar_velocity_onto281 Fcore Fbase hCore
  let L := fanSlotCurry322.symm.toLinearMap.comp
    ((fanScalarVelocity281 lam Fcore Fbase).comp fanSlotCurry322.toLinearMap)
  have hh : Function.Surjective L :=
    fanSlotCurry322.symm.surjective.comp (hOnto.comp fanSlotCurry322.surjective)
  refine ⟨lam,hLam,L.toMatrix',?_ ,?_⟩
  · intro y
    obtain ⟨v,hv⟩ := hh y
    exact ⟨v,(LinearMap.toMatrix'_mulVec L v).trans hv⟩
  · intro v
    exact LinearMap.toMatrix'_mulVec L v

#print axioms fan_matrix_of_basis_onto322
#print axioms fan_linear_comp_partials322
#print axioms fan_scalar_joint_matrix322
end
end RectangularH3.FortyEight.SmallWide

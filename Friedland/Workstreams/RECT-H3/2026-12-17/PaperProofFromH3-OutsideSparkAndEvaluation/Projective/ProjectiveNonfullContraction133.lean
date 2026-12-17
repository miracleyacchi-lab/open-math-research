import ProjectiveNonfullLift133

/-! Once the literal lifted pair velocities have passed the fixed proof's
moving-pair contact test, contraction closes the p<c alternative. The
contact test itself is intentionally an explicit, separate premise. -/
namespace RectangularH3.Projective
open LinearMap Module TensorProduct
open scoped TensorProduct
noncomputable section
variable {K W C I : Type*} [Field K] [Infinite K] [Fintype I]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  [AddCommGroup C] [Module K C] [FiniteDimensional K C]

theorem nonfull_contact_from_projected_lifts133
    (M : Submodule K (W ⊗[K] C)) (φ : Module.Dual K (W ⊗[K] C))
    (hφ : φ ∈ M.dualAnnihilator)
    (hmax : ∀ ψ ∈ M.dualAnnihilator, finrank K (LinearMap.range (conormalView133 ψ)) ≤
      finrank K (LinearMap.range (conormalView133 φ)))
    (hp : finrank K (LinearMap.range (conormalView133 φ)) < finrank K C)
    (J : I → Submodule K W) (z : I → C)
    (hle : (⨆ i, J i) ≤ (LinearMap.range (conormalView133 φ)).dualCoannihilator)
    (hLift : ∀ v ∈ (LinearMap.range (conormalView133 φ)).dualCoannihilator,
      ∀ e ∈ LinearMap.ker (conormalView133 φ), v ⊗ₜ[K] e ∈ M →
      ∃ u : I → W, (∀ i, u i ∈ J i) ∧ v ⊗ₜ[K] e = ∑ i, u i ⊗ₜ[K] z i) :
    (⨆ i, J i).dualAnnihilator = LinearMap.range (conormalView133 φ) := by
  classical
  let T := conormalView133 φ
  have hker : LinearMap.ker T ≠ ⊥ := by
    intro hz
    have hn := T.finrank_range_add_finrank_ker
    rw [hz,finrank_bot,add_zero] at hn
    exact (Nat.ne_of_lt hp) hn
  obtain ⟨e,he,he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hdExist : ∃ δ : Module.Dual K C, δ e ≠ 0 := by
    by_contra! h
    exact he0 ((Module.forall_dual_apply_eq_zero_iff K e).mp h)
  obtain ⟨δ,hδ⟩ := hdExist
  let D := (δ e)⁻¹ • δ
  have hD : D e = 1 := by simp [D,smul_eq_mul,hδ]
  let Cq : W ⊗[K] C →ₗ[K] W := TensorProduct.lift
    (((LinearMap.lsmul K W).comp D).flip)
  have htmul (v : W) (x : C) : Cq (v ⊗ₜ[K] x) = D x • v := by
    exact TensorProduct.lift.tmul v x
  have hrev : (LinearMap.range T).dualCoannihilator ≤ ⨆ i, J i := by
    intro v hv
    have hm := nonfull_support_jacobian_lift133 M φ hφ hmax v e hv he
    obtain ⟨u,hu,hEq⟩ := hLift v hv e he hm
    have hC := congrArg (fun x => Cq x) hEq
    rw [htmul,hD,one_smul,map_sum] at hC
    simp only [htmul] at hC
    rw [hC]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ ((le_iSup J i) (hu i))
  have hS : (⨆ i, J i) = (LinearMap.range T).dualCoannihilator := hle.antisymm hrev
  rw [hS,Subspace.dualCoannihilator_dualAnnihilator_eq]

#print axioms nonfull_contact_from_projected_lifts133
end
end RectangularH3.Projective

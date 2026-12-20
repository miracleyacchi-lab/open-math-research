import SharedSpineArbitraryRankPencil
import SharedSpineContactPureLift
import SharedSpineContactIdentity

namespace RectangularH3.SharedSpine
open Module LinearMap TensorProduct
open scoped TensorProduct BigOperators

/-- The LIFTS pure lift from a maximal-rank member of the actual
annihilator. Every pencil direction used is in the same annihilator,
so no separate generic rank assumption for differently chosen records. -/
theorem pure_lift_of_maximal_normal {C V : Type*}
    [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (M : Submodule ℂ (C ⊗[ℂ] V))
    (T₀ : Dual ℂ (C ⊗[ℂ] V)) (hT₀ : T₀ ∈ M.dualAnnihilator)
    (hmax : ∀ G ∈ M.dualAnnihilator,
      finrank ℂ (LinearMap.range (TensorProduct.curry G)) ≤
        finrank ℂ (LinearMap.range (TensorProduct.curry T₀)))
    (e : C) (he : e ∈ LinearMap.ker (TensorProduct.curry T₀))
    (v : V) (hv : ∀ F ∈ LinearMap.range (TensorProduct.curry T₀), F v = 0) :
    e ⊗ₜ[ℂ] v ∈ M := by
  by_contra! hn
  obtain ⟨G,hG,hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have hGN : G ∈ M.dualAnnihilator := (Submodule.mem_dualAnnihilator _).2 (by
    intro x hx
    have hm : G x ∈ M.map G := Submodule.mem_map_of_mem hx
    simpa only [hmap, Submodule.mem_bot] using hm)
  have hr (t : ℂ) :
      finrank ℂ (LinearMap.range (TensorProduct.curry T₀ + t • TensorProduct.curry G)) ≤
        finrank ℂ (LinearMap.range (TensorProduct.curry T₀)) := by
    have H : T₀+t • G ∈ M.dualAnnihilator :=
      Submodule.add_mem _ hT₀ (Submodule.smul_mem _ t hGN)
    have heq : TensorProduct.curry (T₀+t • G) =
        TensorProduct.curry T₀ + t • TensorProduct.curry G := by
      ext x y
      rfl
    calc
      _ = finrank ℂ (LinearMap.range (TensorProduct.curry (T₀+t • G))) :=
        (congrArg (fun L : C →ₗ[ℂ] Dual ℂ V => finrank ℂ (LinearMap.range L)) heq).symm
      _ ≤ _ := hmax _ H
  have hE := linear_rank_pencil_maps_ker _ _ hr he
  exact hG (hv _ hE)

variable {C V : Type*} [AddCommGroup C] [Module ℂ C] [AddCommGroup V] [Module ℂ V]

/-- The actual projected tangent before enforcing membership in J.
The maps D_i are the literal pair derivatives in the radial quotient,
using the same third marks. -/
noncomputable def projectedMovingArm {r : ℕ} {U : Fin r → Type*}
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    (z : Fin r → C) (D : ∀ i, U i →ₗ[ℂ] V) :
    (∀ i, U i) →ₗ[ℂ] C ⊗[ℂ] V :=
  ∑ i, (TensorProduct.mk ℂ C V (z i)).comp ((D i).comp (LinearMap.proj i))

theorem projectedMovingArm_apply {r : ℕ} {U : Fin r → Type*}
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    (z : Fin r → C) (D : ∀ i, U i →ₗ[ℂ] V) (u : ∀ i, U i) :
    projectedMovingArm z D u = ∑ i, z i ⊗ₜ[ℂ] D i (u i) := by
  simp only [projectedMovingArm, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, TensorProduct.mk_apply]

/-- Pure lifts and same-label contact readback give precisely the
hcontain required by the earlier literal_contact_dimension_identity.
The remaining contact premise hcontact is the original differentiated
statement that EVERY chosen pure lift has all pair components in J. -/
theorem contain_of_maximal_normal_and_contact
    [FiniteDimensional ℂ C] [FiniteDimensional ℂ V]
    {r : ℕ} {U : Fin r → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    (z : Fin r → C) (D : ∀ i, U i →ₗ[ℂ] V)
    (T₀ : Dual ℂ (C ⊗[ℂ] V))
    (hT₀ : T₀ ∈ (LinearMap.range (projectedMovingArm z D)).dualAnnihilator)
    (hmax : ∀ G ∈ (LinearMap.range (projectedMovingArm z D)).dualAnnihilator,
      finrank ℂ (LinearMap.range (TensorProduct.curry G)) ≤
        finrank ℂ (LinearMap.range (TensorProduct.curry T₀)))
    (S : Submodule ℂ V)
    (hS : ∀ (v : S) (F : Dual ℂ V), F ∈ LinearMap.range (TensorProduct.curry T₀) → F v = 0)
    (J : Fin r → Submodule ℂ S)
    (hcontact : ∀ (e : LinearMap.ker (TensorProduct.curry T₀)) (v : S) (u : ∀ i, U i),
      projectedMovingArm z D u = (e : C) ⊗ₜ[ℂ] (v : V) →
      ∀ i, D i (u i) ∈ (J i).map S.subtype) :
    LinearMap.range ((LinearMap.ker (TensorProduct.curry T₀)).subtype.rTensor S) ≤
      LinearMap.range (selectedTerm z J) := by
  classical
  let A := projectedMovingArm z D
  let W := LinearMap.range A
  have hQ : Function.Injective (S.subtype.lTensor C) := by
    obtain ⟨q,hq⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
    have h : (q.lTensor C).comp (S.subtype.lTensor C) = LinearMap.id := by
      rw [← LinearMap.lTensor_comp, hq, LinearMap.lTensor_id]
    intro x y hxy
    have H := congrArg (q.lTensor C) hxy
    exact (LinearMap.congr_fun h x).symm.trans (H.trans (LinearMap.congr_fun h y))
  apply contact_tensor_ker_contained_of_annihilators z J (TensorProduct.curry T₀)
  intro φ hAnn e v
  have hP : (e : C) ⊗ₜ[ℂ] (v : V) ∈ W :=
    pure_lift_of_maximal_normal W T₀ hT₀ hmax e e.property v (hS v)
  obtain ⟨u,hu⟩ := hP
  have hJ := hcontact e v u hu
  choose j hj hj' using hJ
  let j₀ : ∀ i, J i := fun i => ⟨j i,hj i⟩
  have hread : selectedTerm z J j₀ = (e : C) ⊗ₜ[ℂ] (v : S) := by
    apply hQ
    rw [selectedTerm_apply, map_sum, LinearMap.lTensor_tmul]
    rw [projectedMovingArm_apply] at hu
    change _ = (e : C) ⊗ₜ[ℂ] (v : V)
    rw [← hu]
    apply Finset.sum_congr rfl
    intro i _
    rw [LinearMap.lTensor_tmul]
    change z i ⊗ₜ[ℂ] S.subtype (j i) = _
    rw [hj' i]
  rw [← hread, selectedTerm_apply, map_sum]
  exact Finset.sum_eq_zero (fun i _ => hAnn i (j₀ i))

#print axioms pure_lift_of_maximal_normal
#print axioms contain_of_maximal_normal_and_contact
end RectangularH3.SharedSpine

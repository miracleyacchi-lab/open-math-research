import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Prod
/-! A contact flag can be computed from the same marked data using
ordinary linear systems. No independently sampled contact plane is
used. The contact radical is a projected bordered kernel, and the
dimensions of its annihilator flag are rank differences. -/
namespace RectangularH3.Projective
open Module LinearMap
noncomputable section
set_option linter.unusedSectionVars false

variable {K U A V T : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup A] [Module K A] [AddCommGroup V] [Module K V]
  [AddCommGroup T] [Module K T]

/- The restricted-Hessian radical is already identified with a
projected bordered kernel by FortyEight.Mixed.project_radical. Here
the new step is computing moving joint flag dimensions from ranks
of the matrices of those kernel projections. -/

/-- Dimension of the projection of the genuine kernel, using two
ordinary ranks rather than a choice of moving kernel bases. -/
theorem rank_projected_kernel [FiniteDimensional K U]
    (F : U →ₗ[K] A) (X : U →ₗ[K] V) :
    finrank K ((LinearMap.ker F).map X) + finrank K (LinearMap.range F) =
      finrank K (LinearMap.range (F.prod X)) := by
  have hk : LinearMap.ker (F.prod X) ≤ LinearMap.ker F := by
    rw [LinearMap.ker_prod]
    exact inf_le_left
  have he : finrank K (LinearMap.ker (X.domRestrict (LinearMap.ker F))) =
      finrank K (LinearMap.ker (F.prod X)) := by
    rw [LinearMap.ker_domRestrict]
    have hh : ((LinearMap.ker (F.prod X)).comap (LinearMap.ker F).subtype) =
        (LinearMap.ker X).comap (LinearMap.ker F).subtype := by
      ext z
      simp only [Submodule.mem_comap,LinearMap.ker_prod,Submodule.mem_inf,Submodule.subtype_apply]
      exact ⟨And.right,fun hz => ⟨z.property,hz⟩⟩
    rw [← hh]
    exact (Submodule.comapSubtypeEquivOfLe hk).finrank_eq
  have h₁ := F.finrank_range_add_finrank_ker
  have h₂ := (X.domRestrict (LinearMap.ker F)).finrank_range_add_finrank_ker
  have h₃ := (F.prod X).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,he] at h₂
  omega

/-- Adjoining an actual fixed marked tangent to the contact sum uses
extra free inputs, rather than treating its incidence as independent. -/
theorem projected_kernel_add_range
    (F : U →ₗ[K] A) (X : U →ₗ[K] V) (Y : T →ₗ[K] V) :
    (LinearMap.ker (F.comp (LinearMap.fst K U T))).map (X.coprod Y) =
      ((LinearMap.ker F).map X) ⊔ LinearMap.range Y := by
  ext z
  constructor
  · rintro ⟨⟨x,y⟩,hx,rfl⟩
    exact Submodule.mem_sup.mpr ⟨X x,⟨x,hx,rfl⟩,Y y,⟨y,rfl⟩,rfl⟩
  · intro hz
    rcases Submodule.mem_sup.mp hz with ⟨u,⟨x,hx,rfl⟩,v,⟨y,rfl⟩,rfl⟩
    exact ⟨(x,y),hx,rfl⟩

theorem coflag_as_annihilator
    (F : U →ₗ[K] A) (X : U →ₗ[K] V) (Y : T →ₗ[K] V) :
    (((LinearMap.ker F).map X).dualAnnihilator ⊓ (LinearMap.range Y).dualAnnihilator) =
      ((LinearMap.ker (F.comp (LinearMap.fst K U T))).map (X.coprod Y)).dualAnnihilator := by
  rw [projected_kernel_add_range,Submodule.dualAnnihilator_sup_eq]

#print axioms rank_projected_kernel
#print axioms coflag_as_annihilator
end
end RectangularH3.Projective

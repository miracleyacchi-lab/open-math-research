import U2Choices78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 2900000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

namespace Receiver79
variable {X Y Z:Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z]

theorem right_section (U:Submodule ℂ Y) (Q:Y →ₗ[ℂ] Z) :
    ∃ s:Z →ₗ[ℂ] Y,(∀ z,s z∈U) ∧ ∀z∈U.map Q,Q (s z)=z := by
  let f:=Q.domRestrict U
  obtain ⟨T,ct⟩:=f.range.exists_isCompl
  have onto:f.rangeRestrict.range=⊤:=by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨z,x,hx⟩
    exact ⟨x,Subtype.ext hx⟩
  obtain ⟨r,hr⟩:=f.rangeRestrict.exists_rightInverse_of_surjective onto
  let p:=f.range.projectionOnto T ct
  refine ⟨U.subtype.comp (r.comp p),fun z=>(r (p z)).property,?_⟩
  intro z hz
  have h:z∈f.range:=by rw [show f=Q.domRestrict U from rfl,LinearMap.range_domRestrict];exact hz
  have g:f.rangeRestrict (r (p z))=p z := DFunLike.congr_fun hr _
  exact (congrArg Subtype.val g).trans (Submodule.projection_apply_left ct ⟨z,h⟩)

theorem compat (A B:Submodule ℂ X) :
    ∃ p:X →ₗ[ℂ] X,(∀x,p x∈B) ∧ (∀ x∈B,p x=x) ∧ ∀ x∈A,p x∈A := by
  obtain ⟨C,hc,ha⟩:=remove_meet B A
  obtain ⟨D,hd⟩:=(B ⊔ C).exists_isCompl
  have e:IsCompl B (C ⊔ D) := by
    constructor
    · apply Submodule.disjoint_def.mpr
      intro x xb xs
      obtain ⟨y,yc,z,zd,eq⟩:=Submodule.mem_sup.mp xs
      have z0:z=0:=Submodule.disjoint_def.mp hd.disjoint z
        (by rw [show z=x-y by rw [←eq];abel]; exact (B ⊔ C).sub_mem ((show B≤B ⊔ C from le_sup_left) xb) ((show C≤B ⊔ C from le_sup_right) yc)) zd
      rw [z0,add_zero] at eq
      exact Submodule.disjoint_def.mp hc x xb (eq ▸ yc)
    exact codisjoint_iff.mpr (by rw [←sup_assoc,hd.sup_eq_top])
  refine ⟨B.projection _ e,Submodule.projection_apply_mem e,fun x hx=>
    Submodule.projection_apply_left e ⟨x,hx⟩,?_⟩
  intro x hx
  have h:x∈(B ⊓ A) ⊔ C:=by rwa [ha]
  obtain ⟨y,hy,z,hz,rfl⟩:=Submodule.mem_sup.mp h
  rw [map_add,Submodule.projection_apply_left e ⟨y,hy.1⟩,
      Submodule.projection_apply_right e ⟨z,(show C≤C ⊔ D from le_sup_left) hz⟩,add_zero]
  exact hy.2

#print axioms right_section
#print axioms compat
end Receiver79
end
end RectangularH3.U2Jan.High77

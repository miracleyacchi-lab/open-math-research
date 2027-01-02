import U2Reach78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 2000000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

variable {X Y:Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y]

theorem lift_block (M:Submodule ℂ X) (Q:X →ₗ[ℂ] Y) (g:Y ≃ₗ[ℂ] Y)
    (keep:(M.map Q).map g.toLinearMap=M.map Q) :
    ∃ e:↥M ≃ₗ[ℂ] ↥M, ∀ x:↥M,Q (e x)=g (Q x) := by
  let L:=(Q.domRestrict M).rangeRestrict
  have full:Function.Surjective L:=by
    rintro ⟨y,u,hu⟩
    exact ⟨u,Subtype.ext hu⟩
  have fix:((Q.domRestrict M).range).map g.toLinearMap=(Q.domRestrict M).range :=
    by rw [LinearMap.range_domRestrict,keep]
  let r:= (Submodule.equivMapOfInjective g.toLinearMap g.injective (Q.domRestrict M).range).trans
    (LinearEquiv.ofEq _ _ fix)
  let l:=r.toLinearMap.comp L
  have onto:Function.Surjective l:=r.surjective.comp full
  let Z:Submodule ℂ ↥M:=⊥
  obtain ⟨e,_,he⟩:=Lift.relative l L onto full Z.subtype Z.subtype Z.injective_subtype Z.injective_subtype
    rfl (by intro x;have h:Z.subtype x=0:=x.property;rw [h,map_zero,map_zero])
  exact ⟨e,fun x=>congrArg Subtype.val (he x)⟩

/-- A quotient automorphism preserving the image of the prescribed intersection
can be lifted without moving either the sender space or the intersection. -/
theorem lift_flag (U M:Submodule ℂ X) (sub:M≤U) (Q:X →ₗ[ℂ] Y) (g:Y ≃ₗ[ℂ] Y)
    (full:Function.Surjective (Q.domRestrict U)) (keep:(M.map Q).map g.toLinearMap=M.map Q) :
    ∃ e:X ≃ₗ[ℂ] X, U.map e.toLinearMap=U ∧ M.map e.toLinearMap=M ∧
      ∀ x∈U,Q (e x)=g (Q x) := by
  obtain ⟨m,act⟩:=lift_block M Q g keep
  let l:=Q.domRestrict U
  let j:=Submodule.inclusion sub
  obtain ⟨e,h,t⟩:=Lift.relative (g.toLinearMap.comp l) l (g.surjective.comp full) full
    j (j.comp m.toLinearMap) (Submodule.inclusion_injective sub) ((Submodule.inclusion_injective sub).comp m.injective)
    rfl (fun y=>(act y).symm)
  obtain ⟨F,H⟩:=Lift.extend_pair U.subtype (U.subtype.comp e.toLinearMap) U.injective_subtype
    (U.injective_subtype.comp e.injective) rfl
  have H0 (x:↥U):F x.val=(e x).val:=H x
  have H1 (x:↥M):F x.val=(m x).val:=(H0 (j x)).trans (congrArg Subtype.val (h x))
  refine ⟨F,map_block F e H0,map_block F m H1,?_⟩
  intro x hx
  exact (congrArg Q (H0 ⟨x,hx⟩)).trans (t ⟨x,hx⟩)

#print axioms lift_block
#print axioms lift_flag
end
end RectangularH3.U2Jan.High77

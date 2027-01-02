import U2Columns78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 2500000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

variable {X Y:Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]

omit [FiniteDimensional ℂ X] in
theorem remove_meet (A B:Submodule ℂ X) :
    ∃ C:Submodule ℂ X, Disjoint A C ∧ (A ⊓ B) ⊔ C=B := by
  obtain ⟨L,hL⟩:=(A ⊓ B).exists_isCompl
  refine ⟨B ⊓ L,?_,le_antisymm (sup_le inf_le_right inf_le_left) ?_⟩
  · rw [Submodule.disjoint_def]
    exact fun x hx h=>Submodule.disjoint_def.mp hL.disjoint x ⟨hx,h.1⟩ h.2
  intro x hx
  have h:x∈(A ⊓ B) ⊔ L:=by rw [hL.sup_eq_top];exact Submodule.mem_top
  obtain ⟨a,ha,b,hb,e⟩:=Submodule.mem_sup.mp h
  refine Submodule.mem_sup.mpr ⟨a,ha,b,⟨?_,hb⟩,e⟩
  rw [←e] at hx
  simpa using B.sub_mem hx ha.2

theorem match_part {A P:Submodule ℂ X} {B Q:Submodule ℂ Y}
    (p:P≤A) (q:Q≤B) (d:finrank ℂ ↥A=finrank ℂ ↥B) (e:finrank ℂ ↥P=finrank ℂ ↥Q) :
    ∃ f:↥A ≃ₗ[ℂ] ↥B, ∃ g:↥P ≃ₗ[ℂ] ↥Q,
    ∀ t:↥P, (f (Submodule.inclusion p t)).val=(g t).val := by
  let g:=LinearEquiv.ofFinrankEq _ _ e
  let L:=(Submodule.inclusion q).comp g.toLinearMap
  have il:Function.Injective L := (Submodule.inclusion_injective q).comp g.injective
  obtain ⟨f,eq⟩:=Lift.extend_pair (Submodule.inclusion p) L (Submodule.inclusion_injective _) il d
  exact ⟨f,g,fun t=>congrArg Subtype.val (eq t)⟩

omit [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y] in
theorem map_block {A:Submodule ℂ X} {B:Submodule ℂ Y} (e:X ≃ₗ[ℂ] Y)
    (f:↥A ≃ₗ[ℂ] ↥B) (acts:∀ x:↥A,e x.val=(f x).val) :
    A.map e.toLinearMap=B := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact (acts ⟨x,hx⟩).symm ▸ (f ⟨x,hx⟩).property
  intro y hy
  obtain ⟨x,hx⟩:=f.surjective ⟨y,hy⟩
  exact ⟨x,x.property,(acts x).trans (congrArg Subtype.val hx)⟩

theorem orbit (A B:Submodule ℂ X) (P Q:Submodule ℂ Y)
    (dim:finrank ℂ X=finrank ℂ Y) (left:finrank ℂ ↥A=finrank ℂ ↥P)
    (right:finrank ℂ ↥B=finrank ℂ ↥Q)
    (both:finrank ℂ ↥(A ⊔ B)=finrank ℂ ↥(P ⊔ Q)) :
    ∃ e:X ≃ₗ[ℂ] Y, A.map e.toLinearMap=P ∧ B.map e.toLinearMap=Q := by
  have it:finrank ℂ ↥(A ⊓ B)=finrank ℂ ↥(P ⊓ Q) := by
    have x:=A.finrank_sup_add_finrank_inf_eq B
    have y:=P.finrank_sup_add_finrank_inf_eq Q
    omega
  obtain ⟨C,dc,c⟩:=remove_meet A B
  obtain ⟨R,dr,r⟩:=remove_meet P Q
  have cr:finrank ℂ ↥C=finrank ℂ ↥R := by
    have u:=(A ⊓ B).finrank_sup_add_finrank_inf_eq C
    have v:=(P ⊓ Q).finrank_sup_add_finrank_inf_eq R
    rw [c,disjoint_iff.mp (dc.mono_left inf_le_left),finrank_bot] at u
    rw [r,disjoint_iff.mp (dr.mono_left inf_le_left),finrank_bot] at v
    omega
  obtain ⟨f,g,fg⟩:=match_part inf_le_left inf_le_left left it
  let m:=LinearEquiv.ofFinrankEq _ _ cr
  let z:=f.prodCongr m
  let j:=(P.subtype.coprod R.subtype).comp z.toLinearMap
  have inj:Function.Injective j:=(separate _ _ dr).comp z.injective
  obtain ⟨e,act⟩:=Lift.extend_pair _ j (separate _ _ dc) inj dim
  have first (a:↥A) : e a.val=(f a).val := by
    have h:e (a.val+((0:↥C).val))=(f a).val+(m 0).val:=act (a,0)
    simpa using h
  have last (a:↥C) : e a.val=(m a).val := by
    have h:e (((0:↥A).val)+a.val)=(f 0).val+(m a).val:=act (0,a)
    simpa using h
  have mid (a:↥(A ⊓ B)) : e a.val=(g a).val :=
    (first (Submodule.inclusion inf_le_left a)).trans (fg a)
  refine ⟨e,map_block e f first,?_⟩
  calc
    _ = ((A ⊓ B) ⊔ C).map e.toLinearMap := congrArg (Submodule.map e.toLinearMap) c.symm
    _ = (A ⊓ B).map e.toLinearMap ⊔ C.map e.toLinearMap := Submodule.map_sup _ _ _
    _ = Q := by rw [map_block e g mid,map_block e m last,r]

#print axioms orbit
end
end RectangularH3.U2Jan.High77

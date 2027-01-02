import U2Projection79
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

def Feasible (A B:Submodule ℂ X) (U V H:Submodule ℂ Y) (Q:Y →ₗ[ℂ] Z) (L:X →ₗ[ℂ] Z) :=
  (∀ x,L x∈U.map Q) ∧ (∀ x∈A,L x∈(U ⊓ V).map Q) ∧
  (∀ x∈B,L x∈(U ⊓ H).map Q) ∧ (∀ x∈A ⊓ B,L x∈((U ⊓ V) ⊓ H).map Q)

def Represents (A B:Submodule ℂ X) (U V H:Submodule ℂ Y)
    (Q:Y →ₗ[ℂ] Z) (L:X →ₗ[ℂ] Z) (F:X →ₗ[ℂ] Y) :=
  (∀ x,F x∈U) ∧ (∀ x∈A,F x∈V) ∧ (∀ x∈B,F x∈H) ∧ (∀ x,Q (F x)=L x)

/-- Exact image of the linear constraints, with no transversality hypothesis. -/
theorem lifting (A B:Submodule ℂ X) (U V H:Submodule ℂ Y) (Q:Y →ₗ[ℂ] Z) (L:X →ₗ[ℂ] Z) :
    Feasible A B U V H Q L ↔ ∃ F,Represents A B U V H Q L F := by
  constructor
  · rintro ⟨h0,hA,hB,hI⟩
    obtain ⟨p,pB,pFix,pA⟩:=compat A B
    obtain ⟨q,qA,qFix,_⟩:=compat A A
    obtain ⟨r,rI,rFix,_⟩:=compat A (A ⊓ B)
    obtain ⟨s,ms,es⟩:=right_section U Q
    obtain ⟨f,mf,ef⟩:=right_section (U ⊓ V) Q
    obtain ⟨g,mg,eg⟩:=right_section (U ⊓ H) Q
    obtain ⟨j,mj,ej⟩:=right_section ((U ⊓ V) ⊓ H) Q
    let q0:=(LinearMap.id-q).comp (LinearMap.id-p)
    let q1:=q.comp (LinearMap.id-p)
    let q2:=(LinearMap.id-r).comp p
    let q3:=r.comp p
    let F:= (s.comp (L.comp q0))+(f.comp (L.comp q1))+(g.comp (L.comp q2))+(j.comp (L.comp q3))
    have form (x:X):F x=s (L ((x-p x)-q (x-p x)))+f (L (q (x-p x)))+
        g (L (p x-r (p x)))+j (L (r (p x))) := rfl
    refine ⟨F,?_,?_,?_,?_⟩
    · intro x
      rw [form]
      exact U.add_mem (U.add_mem (U.add_mem (ms _) (mf _).1) (mg _).1) (mj _).1.1
    · intro x hx
      rw [form,qFix _ (A.sub_mem hx (pA x hx)),rFix _ ⟨pA x hx,pB x⟩,sub_self,sub_self,
        map_zero,map_zero,map_zero,zero_add,add_zero]
      exact V.add_mem (mf _).2 (mj _).1.2
    · intro x hx
      rw [form,pFix x hx,sub_self,map_zero,sub_zero,map_zero,map_zero,map_zero,zero_add,zero_add]
      exact H.add_mem (mg _).2 (mj _).2
    intro x
    have hx:=rI (p x)
    rw [form,map_add,map_add,map_add,es _ (h0 _),ef _ (hA _ (qA _)),
      eg _ (hB _ (B.sub_mem (pB x) hx.2)),ej _ (hI _ hx),←map_add,←map_add,←map_add]
    congr 1
    abel
  rintro ⟨F,u,v,h,q⟩
  exact ⟨fun x=>⟨_,u x,q x⟩,fun x hx=>⟨_,⟨u x,v x hx⟩,q x⟩,
    fun x hx=>⟨_,⟨u x,h x hx⟩,q x⟩,fun x hx=>⟨_,⟨⟨u x,v x hx.1⟩,h x hx.2⟩,q x⟩⟩

#print axioms lifting
end Receiver79
end
end RectangularH3.U2Jan.High77

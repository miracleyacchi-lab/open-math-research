import U2Summary79
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 3600000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open RectangularH3.DuetU2
namespace Receiver79
open Glue78 Glue78.Relax
open Global78 Open78
variable {m k l:ℕ} {I:Type} 

open Assembly

variable {M N R:Submodule ℂ (C b)} {A B:Submodule ℂ (C m)}
  {Q:C b →ₗ[ℂ] C k} {L:C m →ₗ[ℂ] C k}

theorem splice (full:M.map Q=⊤) (old:Feasible A B M N R Q L)
    (P:Submodule ℂ (C m)) (D:C m →ₗ[ℂ] C k) :
    (∀w∈P ⊓ (A ⊔ B),D w=L w) ↔
      ∃ J,Feasible A B M N R Q J ∧ (∀w∈A ⊔ B,J w=L w) ∧ (∀w∈P,J w=D w) := by
  constructor
  · intro eq
    obtain ⟨p,inp,fix,rest⟩:=compat (A ⊔ B) P
    let J:=L+(D-L).comp p
    have form (w):J w=L w+(D (p w)-L (p w)):=rfl
    have keep:∀ w∈A ⊔ B,J w=L w:=by
      intro w hw
      rw [form,eq _ ⟨inp w,rest w hw⟩,sub_self,add_zero]
    refine ⟨J,⟨by rw [full]; exact fun _=>Submodule.mem_top,?_,?_,?_⟩,keep,?_⟩
    · intro w hw
      rw [keep w (Submodule.mem_sup_left hw)]
      exact old.2.1 w hw
    · intro w hw
      rw [keep w (Submodule.mem_sup_right hw)]
      exact old.2.2.1 w hw
    · intro w hw
      rw [keep w (Submodule.mem_sup_left hw.1)]
      exact old.2.2.2 w hw
    intro w hw
    rw [form,fix _ hw]
    abel
  rintro ⟨J,_,keep,act⟩ w hw
  exact (act w hw.1).symm.trans (keep w hw.2)

def baseCols (I:Finset (Fin m)) : Submodule ℂ (C m) :=
  span ℂ (Set.range fun j:↥I=>Pi.single j.val (1:ℂ))

theorem select_cols (full:M.map Q=⊤) (old:Feasible A B M N R Q L)
    (I:Finset (Fin m)) (free:Disjoint (baseCols I) (A ⊔ B)) (y:↥I → C k) :
    ∃ J,Feasible A B M N R Q J ∧ (∀w∈A ⊔ B,J w=L w) ∧
      (∀ j:↥I,J (Pi.single j.val 1)=y j) := by
  classical
  let D:C m →ₗ[ℂ] C k:=∑ j:↥I,(LinearMap.proj j.val).smulRight (y j)
  have agrees (w:C m) (hw:w∈baseCols I ⊓ (A ⊔ B)) : D w=L w := by
    rw [Submodule.disjoint_def.mp free w hw.1 hw.2,map_zero,map_zero]
  obtain ⟨J,g,h,e⟩:=(splice full old (baseCols I) D).mp agrees
  refine ⟨J,g,h,fun i=>?_⟩
  rw [e _ (Submodule.subset_span ⟨i,rfl⟩)]
  simp [D,LinearMap.sum_apply,Pi.single_apply,ite_smul]

#print axioms splice
#print axioms select_cols
end Receiver79
end
end RectangularH3.U2Jan.High77

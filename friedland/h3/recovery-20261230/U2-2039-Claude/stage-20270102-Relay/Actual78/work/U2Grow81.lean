import U2Final80
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 4500000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open RectangularH3.DuetU2
namespace Flex81
open Pieces80
open Receiver79
open Glue78 Glue78.Relax
open Global78 Open78
variable {m k l:ℕ} {I:Type} 

open Assembly


theorem missing (S:Submodule ℂ (Repeat.V k l)) (h:S≠⊤) :
    ∃ y:C k,∃ z:C l,tensor y z∉S := by
  by_contra! g
  apply h
  apply top_unique
  have full:span ℂ {x:Repeat.V k l | ∃ y z,x=tensor y z}=⊤:=span_tens_top
  rw [←full]
  apply Submodule.span_le.mpr
  rintro _ ⟨y,z,rfl⟩
  exact g _ _

variable {ι:Type} [Fintype ι] [DecidableEq ι]
theorem grow (S:Submodule ℂ (Repeat.V k l)) (Y:ι → C k) (I:Finset ι) (j:ι) (hj:j∉I)
    (small:finrank ℂ (Repeat.V k l)≤finrank ℂ ↥(S ⊔ I.sup (row Y l))+Iᶜ.card) :
    ∃ y:C k,∀ P:ι → C k, P j=y → (∀ i∈I,P i=Y i) →
      finrank ℂ (Repeat.V k l)≤finrank ℂ ↥(S ⊔ (insert j I).sup (row P l))+(insert j I)ᶜ.card := by
  let A:=S ⊔ I.sup (row Y l)
  have step (P:ι → C k) (eq:∀ i∈I,P i=Y i) : A≤S ⊔ (insert j I).sup (row P l) := by
    refine sup_le_sup le_rfl (Finset.sup_le fun i hi=>?_)
    have e:row Y l i=row P l i:=by simp only [row,eq i hi]
    rw [e]
    exact Finset.le_sup (Finset.mem_insert_of_mem hi)
  by_cases h:A=⊤
  · refine ⟨0,fun P _ e=>?_⟩
    have g:=Submodule.finrank_mono (step P e)
    rw [h,finrank_top] at g
    exact g.trans (Nat.le_add_right _ _)
  obtain ⟨y,z,hz⟩:=missing A h
  refine ⟨y,fun P atj eq=>?_⟩
  have ext:A<S ⊔ (insert j I).sup (row P l):=by
    refine lt_of_le_not_ge (step P eq) fun le=>hz (le ?_)
    apply Submodule.mem_sup_right
    apply Finset.le_sup (f:=row P l) (Finset.mem_insert_self j I)
    exact Submodule.subset_span ⟨z,by rw [atj]⟩
  have r:=Submodule.finrank_lt_finrank_of_lt ext
  have u:=I.card_add_card_compl
  have v:=(insert j I).card_add_card_compl
  rw [Finset.card_insert_of_notMem hj] at v
  change finrank ℂ (Repeat.V k l)≤finrank ℂ ↥A+Iᶜ.card at small
  omega

#print axioms missing
#print axioms grow

end Flex81
end
end RectangularH3.U2Jan.High77


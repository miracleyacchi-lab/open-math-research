import U2Final79
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 3100000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open RectangularH3.DuetU2
namespace Receiver79
open Glue78 Glue78.Relax
open Global78 Open78
variable {m k l:ℕ} {I:Type} 

open Assembly


variable {X:Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
variable {ι:Type} [Fintype ι] [DecidableEq ι]
open Finset

/-- A rank test for filling the space with one choice in each of the indicated
sets. Independent core rows are not assumed. -/
def Enough (S:Submodule ℂ X) (D:ι → Set X) :=
  ∀ I:Finset ι,finrank ℂ X ≤ finrank ℂ ↥(S ⊔ I.sup (fun j=>span ℂ (D j))) + Iᶜ.card

theorem hall_iff (S:Submodule ℂ X) (D:ι → Set X) (ne:∀j,(D j).Nonempty) :
    Enough S D ↔ ∃ f:ι → X,(∀ j,f j∈D j) ∧ S ⊔ span ℂ (Set.range f)=⊤ := by
  constructor
  · intro h
    have tot:=h ∅
    rw [sup_empty,sup_bot_eq,compl_empty,card_univ] at tot
    let e:=finrank ℂ ↥S+Fintype.card ι-finrank ℂ X
    apply fill_top S D ne e
    · intro I
      have w:=h I
      have g:=finrank_map_mkQ_add S (I.sup (fun j=>span ℂ (D j)))
      rw [sup_comm] at g
      have := I.card_add_card_compl
      unfold e
      omega
    unfold e
    omega
  rintro ⟨f,inD,h⟩ I
  let U:=I.sup (fun j=>span ℂ (D j))
  let g:↥(Iᶜ) → X:=fun j=>f j.val
  let P:=span ℂ (Set.range g)
  have bound:finrank ℂ ↥P ≤ Iᶜ.card :=
    (finrank_range_le_card (R:=ℂ) g).trans (Fintype.card_coe _).le
  have eq:(S ⊔ U) ⊔ P=⊤:=by
    apply top_unique
    rw [←h]
    apply sup_le (le_sup_left.trans le_sup_left)
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    by_cases h0:j∈I
    · apply Submodule.mem_sup_left
      apply Submodule.mem_sup_right
      exact (Finset.le_sup (f:=fun i=>span ℂ (D i)) h0) (Submodule.subset_span (inD j))
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨j,Finset.mem_compl.mpr h0⟩,rfl⟩)
  have bnd:=Submodule.finrank_sup_add_finrank_inf_eq (S ⊔ U) P
  rw [eq,finrank_top] at bnd
  change finrank ℂ X ≤ finrank ℂ ↥(S ⊔ U) + Iᶜ.card
  omega

#print axioms hall_iff
end Receiver79
end
end RectangularH3.U2Jan.High77

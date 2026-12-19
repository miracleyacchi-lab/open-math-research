import CoreFanContactOmission453
import Mathlib.Data.Finset.Card

namespace RectangularH3.FortyEight.SmallWide
open Module LinearMap
noncomputable section

def selectedContact514 {K S I : Type*} [Field K] [AddCommGroup S] [Module K S]
    (D : I → Submodule K S) (U : Finset I) : Submodule K S :=
  ⨆ i : U, D i.val

theorem selected_contact_mono514 {K S I : Type*} [Field K] [AddCommGroup S] [Module K S]
    (D : I → Submodule K S) {U V : Finset I} (h : U⊆V) :
    selectedContact514 D U≤selectedContact514 D V := by
  apply iSup_le
  intro i
  exact le_iSup (fun j : V => D j.val) ⟨i.val,h i.property⟩

/-- With actual equal-cardinality span symmetry, every subset as
large as the full rank spans. A plateau at a non-full span would
put every remaining labelled plane in that same span. -/
theorem contact_symmetric_cover514 {K S I : Type*} [Field K] [DecidableEq I]
    [AddCommGroup S] [Module K S] [FiniteDimensional K S]
    (D : I → Submodule K S)
    (hSym : ∀ U V : Finset I, U.card=V.card →
      finrank K (selectedContact514 D U)=finrank K (selectedContact514 D V))
    (U : Finset I) (hU : finrank K ↥(⨆ i, D i)≤U.card) :
    selectedContact514 D U=⨆ i, D i := by
  classical
  let F := selectedContact514 D
  let S₀ : Submodule K S := ⨆ i, D i
  have hle (V : Finset I) : F V≤S₀ := iSup_le (fun i : V => le_iSup D i.val)
  have hStep (V : Finset I) (i : I) (hi : i∉V) (hn : F V≠S₀) :
      finrank K (F V)<finrank K (F (insert i V)) := by
    have hVi : F V≤F (insert i V) := selected_contact_mono514 D (Finset.subset_insert i V)
    apply lt_of_le_of_ne (Submodule.finrank_mono hVi)
    intro he
    apply hn
    apply le_antisymm (hle V)
    apply iSup_le
    intro j
    by_cases hj : j∈V
    · exact le_iSup (fun j' : V => D j'.val) ⟨j,hj⟩
    · have hVj : F V≤F (insert j V) := selected_contact_mono514 D (Finset.subset_insert j V)
      have hr : finrank K (F V)=finrank K (F (insert j V)) := he.trans
        (hSym _ _ (by rw [Finset.card_insert_of_notMem hi,Finset.card_insert_of_notMem hj]))
      have hEq := Submodule.eq_of_le_of_finrank_le hVj hr.ge
      rw [hEq]
      exact le_iSup (fun u : (insert j V : Finset I) => D u.val) ⟨j,Finset.mem_insert_self j V⟩
  have hRank (V : Finset I) (hV : F V≠S₀) : V.card≤finrank K (F V) := by
    induction V using Finset.induction_on with
    | empty => simp
    | @insert i V hi ih =>
      have hnv : F V≠S₀ := by
        intro he
        apply hV
        exact le_antisymm (hle _) (he ▸ selected_contact_mono514 D (Finset.subset_insert i V))
      have ha := ih hnv
      have hb := hStep V i hi hnv
      rw [Finset.card_insert_of_notMem hi]
      omega
  by_contra hn
  have h₁ := hRank U hn
  exact hn (Submodule.eq_of_le_of_finrank_le (hle U) (hU.trans h₁))

#print axioms contact_symmetric_cover514
end
end RectangularH3.FortyEight.SmallWide

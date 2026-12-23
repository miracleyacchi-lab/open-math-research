import EvenDivisorRemainingPartner1302
namespace RectangularH3.EvenDivisor
open Matrix

/-- The actual complement of the earlier selected marks has D−q*s
elements. Select every remaining mark, with no independent allocation. -/
theorem remaining_marks1302 {D q s : ℕ} (α : Fin q × Fin s ↪ Fin D) :
    ∃ β : Fin (D-q*s) ↪ Fin D,
      (∀ g j h, α (g,j)≠β h) ∧
      (∀ x : Fin D, (¬∃ p,α p=x) ↔ ∃ h,β h=x) := by
  classical
  let S : Set (Fin D) := (Set.range α)ᶜ
  have hcard : Fintype.card S=D-q*s := by
    change Fintype.card ((Set.range α)ᶜ : Set (Fin D))=D-q*s
    rw [Fintype.card_compl_set,Fintype.card_range α]
    simp
  let e : Fin (D-q*s) ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  let β : Fin (D-q*s) ↪ Fin D :=
    ⟨fun i=>(e i).val,fun i j h=>e.injective (Subtype.ext h)⟩
  refine ⟨β,?_,?_⟩
  · intro g j h heq
    have hn : (e h).val∈S := (e h).property
    exact hn ⟨(g,j),heq⟩
  · intro x
    constructor
    · intro hx
      let y : S := ⟨x,hx⟩
      exact ⟨e.symm y,by change (e (e.symm y)).val=x; simp [y]⟩
    · rintro ⟨h,rfl⟩
      exact (e h).property

#print axioms remaining_marks1302
end RectangularH3.EvenDivisor

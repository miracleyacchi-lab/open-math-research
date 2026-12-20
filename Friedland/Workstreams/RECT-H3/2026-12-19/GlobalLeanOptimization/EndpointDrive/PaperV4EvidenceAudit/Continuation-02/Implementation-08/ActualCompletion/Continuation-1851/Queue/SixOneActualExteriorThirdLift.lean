import SixOneActualThirdCoords
import Mathlib.Logic.Equiv.Set
namespace RectangularH3.FirstAxes.SixOne
open Function
open scoped BigOperators
noncomputable section

theorem lift_literal_exterior_third_marks
    {A C L F T : Type*} [Fintype F] (R : A → Set L) (z : L → C → ℂ) (g : A)
    (free : F ↪ L) (hfree : ∀ j, free j ∉ R g)
    (frame : ((C → ℂ) ⧸ SixOneThirdRemoved.removed R z g) ≃ₗ[ℂ] (T → ℂ))
    (Z : F → T → ℂ) :
    ∃ z' : L → C → ℂ,
      (∀ j, j ∉ Set.range free → z' j = z j) ∧
      (∀ j, frame ((SixOneThirdRemoved.removed R z g).mkQ (z' (free j))) = Z j) ∧
      SixOneThirdRemoved.removed R z' g = SixOneThirdRemoved.removed R z g := by
  classical
  have hq : Function.Surjective (frame.toLinearMap.comp (SixOneThirdRemoved.removed R z g).mkQ) :=
    frame.surjective.comp (SixOneThirdRemoved.removed R z g).mkQ_surjective
  choose u hu using fun j => hq (Z j)
  let z' : L → C → ℂ := fun l =>
    if hl : l ∈ Set.range free then u (free.toEquivRange.symm ⟨l,hl⟩) else z l
  have hout (j : L) (hj : j ∉ Set.range free) : z' j = z j := by
    change (if hl : j ∈ Set.range free then u (free.toEquivRange.symm ⟨j,hl⟩) else z j) = z j
    exact dif_neg hj
  refine ⟨z',hout,?_,?_⟩
  · intro j
    have he : z' (free j) = u j := by
      have hmem : free j ∈ Set.range free := ⟨j,rfl⟩
      rw [show z' (free j) = u (free.toEquivRange.symm ⟨free j,hmem⟩) from dif_pos hmem]
      exact congrArg u (free.toEquivRange.symm_apply_apply j)
    rw [he]
    exact hu j
  · unfold SixOneThirdRemoved.removed
    congr 1
    apply Set.image_congr
    intro j hj
    exact hout j (by rintro ⟨i,rfl⟩; exact hfree i hj)

end
end RectangularH3.FirstAxes.SixOne

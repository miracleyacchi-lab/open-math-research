import X2NativeKernelFrame0203
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace RectangularH3.X2
open Module LinearMap Submodule

variable {B E : Type} [Fintype B] [Fintype E]

/-- Read a basis of the retained actual coefficient space on its original
basic sites, with no change on the nonbasic sites (which were zero). -/
theorem x2_retained_basic_basis1818
    (S : Submodule ℂ (B ⊕ E → ℂ))
    (hbasic : ∀ x ∈ S, ∀ j : E, x (.inr j) = 0) :
    let n := finrank ℂ S
    ∃ w : Fin n → B → ℂ,
      let v : Fin n → B ⊕ E → ℂ := fun j => nativeBasicLift0203 (E:=E) (w j)
      LinearIndependent ℂ v ∧ Submodule.span ℂ (Set.range v) = S := by
  intro n
  let f := Module.finBasis ℂ S
  let w : Fin n → B → ℂ := fun j i => (f j : B ⊕ E → ℂ) (.inl i)
  let v : Fin n → B ⊕ E → ℂ := fun j => (f j : B ⊕ E → ℂ)
  have he (j : Fin n) : nativeBasicLift0203 (E:=E) (w j) = v j := by
    funext i
    rcases i with i | i
    · rfl
    · exact (hbasic _ (f j).2 i).symm
  have hi : LinearIndependent ℂ v := by
    exact f.linearIndependent.map' S.subtype S.ker_subtype
  have hspan : Submodule.span ℂ (Set.range v) = S := by
    change Submodule.span ℂ (Set.range (S.subtype ∘ f)) = S
    rw [Set.range_comp, ← Submodule.map_span, f.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  have hread : (fun j => nativeBasicLift0203 (E:=E) (w j)) = v := funext he
  exact ⟨w,hread.symm ▸ hi,hread.symm ▸ hspan⟩

#print axioms x2_retained_basic_basis1818
end RectangularH3.X2

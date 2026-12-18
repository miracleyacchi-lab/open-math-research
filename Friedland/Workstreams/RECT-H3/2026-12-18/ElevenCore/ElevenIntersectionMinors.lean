import ElevenPolynomialGenericSelection

namespace RectangularH3.ElevenCore

variable {A B V : Type*}
  [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The combined frame has image equal to the sum of the two planes. -/
def combinedFrame (f : A →ₗ[ℂ] V) (g : B →ₗ[ℂ] V) :
    A × B →ₗ[ℂ] V := f.coprod g

theorem combinedFrame_range (f : A →ₗ[ℂ] V) (g : B →ₗ[ℂ] V) :
    (combinedFrame f g).range = f.range ⊔ g.range := by
  exact LinearMap.range_coprod f g

/-- A lower bound on the rank of the combined frame bounds the
intersection dimension, without requiring transverse intersection. -/
theorem intersection_bound_of_combined_rank
    (f : A →ₗ[ℂ] V) (g : B →ₗ[ℂ] V) (k : ℕ)
    (h : k ≤ Module.finrank ℂ (combinedFrame f g).range) :
    Module.finrank ℂ (f.range ⊓ g.range) + k ≤
      Module.finrank ℂ A + Module.finrank ℂ B := by
  have hd := Submodule.finrank_sup_add_finrank_inf_eq f.range g.range
  rw [combinedFrame_range] at h
  have hf := LinearMap.finrank_range_le f
  have hg := LinearMap.finrank_range_le g
  omega

/-- A selected square minor can certify a lower rank bound via a
linear injection into the image of the full frame. -/
theorem range_rank_of_selected_injection
    {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (f : A →ₗ[ℂ] V) (j : E →ₗ[ℂ] A)
    (h : Function.Injective (f.comp j)) :
    Module.finrank ℂ E ≤ Module.finrank ℂ f.range := by
  let g : E →ₗ[ℂ] f.range :=
    (f.comp j).codRestrict f.range (fun e => ⟨j e,rfl⟩)
  have hg : Function.Injective g := by
    intro x y he
    exact h (congrArg Subtype.val he)
  exact LinearMap.finrank_le_finrank_of_injective hg

#print axioms intersection_bound_of_combined_rank
end RectangularH3.ElevenCore

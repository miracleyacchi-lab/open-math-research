import ElevenTangentWitness

namespace RectangularH3.ElevenCore

variable {A B : Type*} [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]

/-- Graph coordinates for the open Grassmann chart transverse to B. -/
noncomputable def graphEmbedding (L : A →ₗ[ℂ] B) : A →ₗ[ℂ] A × B :=
  (LinearMap.id : A →ₗ[ℂ] A).prod L

noncomputable def graphSpace (L : A →ₗ[ℂ] B) : Submodule ℂ (A × B) :=
  (graphEmbedding L).range

theorem graphEmbedding_injective (L : A →ₗ[ℂ] B) :
    Function.Injective (graphEmbedding L) := by
  intro a b h
  exact congrArg Prod.fst h

theorem mem_graphSpace (L : A →ₗ[ℂ] B) (a : A) (b : B) :
    (a,b) ∈ graphSpace L ↔ b = L a := by
  constructor
  · rintro ⟨v,hv⟩
    have ha : v = a := congrArg Prod.fst hv
    have hb : L v = b := congrArg Prod.snd hv
    simpa [ha] using hb.symm
  · intro h
    exact ⟨a, by simp [graphEmbedding, h]⟩

theorem graphSpace_injective :
    Function.Injective (graphSpace : (A →ₗ[ℂ] B) → Submodule ℂ (A × B)) := by
  intro L M h
  ext a
  have ha : (a,L a) ∈ graphSpace L := (mem_graphSpace L a _).mpr rfl
  rw [h] at ha
  exact (mem_graphSpace M a _).mp ha

/-- A parametrized plane whose first projection is invertible has
graph coordinate equal to its second projection composed with the inverse. -/
theorem range_is_graph (f : A →ₗ[ℂ] A × B)
    (e : A ≃ₗ[ℂ] A) (he : ∀ a, (f a).1 = e a) :
    f.range = graphSpace ((LinearMap.snd ℂ A B).comp e.symm.toLinearMap) := by
  ext p
  rcases p with ⟨a,b⟩
  rw [mem_graphSpace]
  constructor
  · rintro ⟨v,hv⟩
    have h1 := congrArg Prod.fst hv
    have h2 := congrArg Prod.snd hv
    have hv' : v = e.symm a := by
      apply e.injective
      simpa [← he] using h1
    simpa [LinearMap.comp_apply, ← hv'] using h2.symm
  · intro h
    refine ⟨e.symm a, ?_⟩
    apply Prod.ext
    · simp [he]
    · exact h.symm

#print axioms range_is_graph
#print axioms graphSpace_injective

end RectangularH3.ElevenCore

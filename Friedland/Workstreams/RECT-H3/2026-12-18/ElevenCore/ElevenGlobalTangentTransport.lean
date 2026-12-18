import ElevenGlobalQuotientChart

namespace RectangularH3.ElevenCore
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {A W : I → Type*}
  [∀ s, AddCommGroup (A s)] [∀ s, Module ℂ (A s)]
  [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]

def assembleTangent (M : ∀ s t, A s →ₗ[ℂ] W t) :
    (∀ s, A s) →ₗ[ℂ] (∀ t, W t) :=
  LinearMap.pi fun t => ∑ s, (M s t).comp (LinearMap.proj s)

theorem assembleTangent_surjective :
    Function.Surjective (assembleTangent (A := A) (W := W)) := by
  classical
  intro L
  let M : ∀ s t, A s →ₗ[ℂ] W t :=
    fun s t => (LinearMap.proj t).comp (L.comp (LinearMap.single ℂ A s))
  refine ⟨M,?_⟩
  ext a t
  have ha : (∑ s, LinearMap.single ℂ A s (a s)) = a := by
    funext j
    simp [LinearMap.single_apply, Finset.sum_apply]
  change (∑ s, L (LinearMap.single ℂ A s (a s)) t) = L a t
  rw [← Finset.sum_apply, ← map_sum, ha]

theorem six_global_tangent_surjective
    {U : Type*} [AddCommGroup U] [Module ℂ U]
    {Q : Fin 6 → I → Type*}
    [∀ i t, AddCommGroup (Q i t)] [∀ i t, Module ℂ (Q i t)]
    (D : U →ₗ[ℂ] (∀ i : Fin 6, ∀ s t, A s →ₗ[ℂ] Q i t))
    (hs : Function.Surjective D) :
    Function.Surjective (fun u i =>
      assembleTangent (A := A) (W := Q i) (D u i)) := by
  intro L
  choose M hM using fun i => assembleTangent_surjective (A := A) (W := Q i) (L i)
  obtain ⟨u,hu⟩ := hs M
  exact ⟨u,by funext i; rw [hu,hM i]⟩

#print axioms assembleTangent_surjective
#print axioms six_global_tangent_surjective
end RectangularH3.ElevenCore

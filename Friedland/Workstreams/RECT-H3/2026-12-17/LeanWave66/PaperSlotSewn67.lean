import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace RectangularH3.Paper
section
variable {K U S V Q : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup S] [Module K S]
  [AddCommGroup V] [Module K V] [AddCommGroup Q] [Module K Q]

def sewnMap (F : U →ₗ[K] V) (C : S →ₗ[K] V) (ψ : S →ₗ[K] Q) :
    U × S →ₗ[K] V × Q :=
  ((F.comp (LinearMap.fst K U S)) + C.comp (LinearMap.snd K U S)).prod
    (ψ.comp (LinearMap.snd K U S))

theorem sewn_apply (F : U →ₗ[K] V) (C : S →ₗ[K] V) (ψ : S →ₗ[K] Q) (u : U) (s : S) :
    sewnMap F C ψ (u,s) = (F u + C s, ψ s) := rfl

theorem sewn_radial (F : U →ₗ[K] V) (C : S →ₗ[K] V) (ψ : S →ₗ[K] Q)
    {u : U} {s : S} (hF : F u = C s) (hψ : ψ s = 0) :
    (-u,s) ∈ LinearMap.ker (sewnMap F C ψ) := by
  rw [LinearMap.mem_ker,sewn_apply,map_neg,hF,neg_add_cancel,hψ]
  rfl

theorem sewn_decompose (F : U →ₗ[K] V) (C : S →ₗ[K] V) (ψ : S →ₗ[K] Q)
    (chooseCore : ∀ s : LinearMap.ker ψ, ∃ u : U, F u = C s)
    {p : U × S} (hp : p ∈ LinearMap.ker (sewnMap F C ψ)) :
    ∃ (z : LinearMap.ker F) (s : LinearMap.ker ψ) (u : U),
      F u = C s ∧ p = ((z : U),(0 : S)) + (-u,(s : S)) := by
  rcases p with ⟨p,s⟩
  rw [LinearMap.mem_ker,sewn_apply,Prod.ext_iff] at hp
  let ss : LinearMap.ker ψ := ⟨s, hp.2⟩
  obtain ⟨u,hu⟩ := chooseCore ss
  have hz : p+u ∈ LinearMap.ker F := by
    rw [LinearMap.mem_ker,map_add,hu]
    exact hp.1
  refine ⟨⟨p+u,hz⟩,ss,u,hu,?_⟩
  apply Prod.ext
  · change p=(p+u)+(-u)
    abel
  · change s=0+s
    exact (zero_add _).symm

end
#print axioms sewn_radial
#print axioms sewn_decompose
end RectangularH3.Paper

import ElevenRestrictedGraphFiber

namespace RectangularH3.ElevenCore

variable {A B : Type*} [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]

def planeGraph (L : A →ₗ[ℂ] B) : Submodule ℂ (A × B) :=
  (LinearMap.id.prod L).range

theorem planeGraph_of_frame
    (P : A →ₗ[ℂ] A) (N L : A →ₗ[ℂ] B)
    (hp : Function.Surjective P) (h : N = L.comp P) :
    (P.prod N).range = planeGraph L := by
  ext z
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨P a, by simp [h, LinearMap.comp_apply]⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨v,hv⟩ := hp a
    exact ⟨v, by simp [h, LinearMap.comp_apply,hv]⟩

theorem six_plane_graph_realization
    {V : Fin 6 → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (P : Fin 6 → A →ₗ[ℂ] A)
    (N L : ∀ i, A →ₗ[ℂ] V i)
    (hp : ∀ i, Function.Surjective (P i))
    (h : ∀ i, N i = (L i).comp (P i)) :
    ∀ i, ((P i).prod (N i)).range = planeGraph (L i) := by
  intro i
  exact planeGraph_of_frame (P i) (N i) (L i) (hp i) (h i)

theorem six_plane_generic_selection
    {U T : Type*} [TopologicalSpace T] [Zero T]
    (good : Set U) (incidence : U → Prop)
    (target : T → ∀ i, Submodule ℂ (A × B))
    (frame : U → Fin 6 → A →ₗ[ℂ] (A × B))
    (G : Set T) (hd : Dense G)
    (hr : {t : T | ∃ u ∈ good, incidence u ∧
      ∀ i : Fin 6, (frame u i).range = target t i} ∈ 𝓝 (0 : T)) :
    ∃ t ∈ G, ∃ u ∈ good, incidence u ∧
      ∀ i : Fin 6, (frame u i).range = target t i := by
  obtain ⟨t,ht,hG⟩ := graph_fiber_meets_dense _ G hr hd
  exact ⟨t,hG,ht⟩

#print axioms six_plane_graph_realization
#print axioms six_plane_generic_selection
end RectangularH3.ElevenCore

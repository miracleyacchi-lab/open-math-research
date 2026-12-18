import ElevenSixGraphFiber

namespace RectangularH3.ElevenCore

theorem six_graph_generic_selection
    {U J K T : Type*}
    [Fintype J] [DecidableEq J] [Fintype K]
    (f : U → Prop)
    (N : U → Fin 6 → Matrix K J ℂ)
    (P : U → Fin 6 → Matrix J J ℂ)
    (m : T → U → ℂ)
    (G : Set (Fin 6 → Matrix K J ℂ))
    (hg : Dense G)
    (hr : {L : Fin 6 → Matrix K J ℂ | ∃ u : U,
      f u ∧ (∀ j, m j u ≠ 0) ∧
      (∀ i, (P u i).det ≠ 0 ∧ N u i * (P u i)⁻¹ = L i)} ∈ 𝓝 0) :
    ∃ u : U, f u ∧ (∀ j, m j u ≠ 0) ∧
      (∀ i, (P u i).det ≠ 0) ∧
      (fun i => N u i * (P u i)⁻¹) ∈ G := by
  obtain ⟨L,hL,hG⟩ := graph_fiber_meets_dense _ G hr hg
  obtain ⟨u,hu,hm,hp⟩ := hL
  refine ⟨u,hu,hm,fun i => (hp i).1,?_⟩
  have he : (fun i => N u i * (P u i)⁻¹) = L :=
    funext fun i => (hp i).2
  rwa [he]

#print axioms six_graph_generic_selection
end RectangularH3.ElevenCore

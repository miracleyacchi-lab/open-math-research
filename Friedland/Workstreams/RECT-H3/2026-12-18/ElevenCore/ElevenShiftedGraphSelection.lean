import ElevenSixPlaneRealization

namespace RectangularH3.ElevenCore

open scoped Topology

theorem fourGraph_spanning_dense_shifted (d h : ℕ)
    (hd : 0 < d) (hh : h ≤ 3*d)
    (L₀ : Fin 6 → Fin h → Fin d → ℂ) :
    Dense {L : Fin 6 → Fin h → Fin d → ℂ |
      (⨆ i : Fin 4, planeGraph
        (((L₀ + L) ⟨i.val, by omega⟩).mulVecLin)) = ⊤} := by
  let G : Set (Fin 6 → Fin h → Fin d → ℂ) :=
    {L | (⨆ i : Fin 4, planeGraph
      ((L ⟨i.val, by omega⟩).mulVecLin)) = ⊤}
  let e : (Fin 6 → Fin h → Fin d → ℂ) ≃ₜ
      (Fin 6 → Fin h → Fin d → ℂ) := Homeomorph.addLeft L₀
  have he : Dense (e ⁻¹' G) :=
    e.dense_preimage.mpr (fourGraph_spanning_dense d h hd hh)
  exact he

theorem six_plane_selection_shifted
    {U : Type*} (d h : ℕ) (hd : 0 < d) (hh : h ≤ 3*d)
    (L₀ : Fin 6 → Fin h → Fin d → ℂ)
    (good : Set U) (incidence : U → Prop)
    (frame : U → Fin 6 → (Fin d → ℂ) →ₗ[ℂ]
      ((Fin d → ℂ) × (Fin h → ℂ)))
    (hr : {L : Fin 6 → Fin h → Fin d → ℂ |
      ∃ u ∈ good, incidence u ∧ ∀ i : Fin 6,
        (frame u i).range = planeGraph ((L₀ + L) i).mulVecLin} ∈
      𝓝 (0 : Fin 6 → Fin h → Fin d → ℂ)) :
    ∃ L : Fin 6 → Fin h → Fin d → ℂ, ∃ u ∈ good,
      incidence u ∧
      (∀ i : Fin 6, (frame u i).range =
        planeGraph ((L₀ + L) i).mulVecLin) ∧
      (⨆ i : Fin 4, (frame u ⟨i.val, by omega⟩).range) = ⊤ := by
  obtain ⟨L,hL,u,hu,hi,hf⟩ :=
    six_plane_generic_selection good incidence
      (fun L i => planeGraph ((L₀ + L) i).mulVecLin) frame _
      (fourGraph_spanning_dense_shifted d h hd hh L₀) hr
  refine ⟨L,u,hu,hi,hf,?_⟩
  have he : (⨆ i : Fin 4, (frame u ⟨i.val, by omega⟩).range) =
      (⨆ i : Fin 4, planeGraph
        (((L₀ + L) ⟨i.val, by omega⟩).mulVecLin)) := by
    congr 1
    funext i
    exact hf _
  exact he.trans hL

#print axioms six_plane_selection_shifted

end RectangularH3.ElevenCore

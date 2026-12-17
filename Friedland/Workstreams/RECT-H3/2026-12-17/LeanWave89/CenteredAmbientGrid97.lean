import CenteredMixed96

namespace RectangularH3.Centered.AmbientCharge
open Matrix
noncomputable section
variable {a b c r : ℕ} {K E : Fin a → ℕ}

/-- Close the actual ambient tangent target once the physical front
contains the receiving kernel and the same project's residual image
is all slots. No independent generic points or coordinates are chosen. -/
theorem grid_of_common_receiving
    (P : ∀ g, Matrix (Fin (K g)) (Fin b) ℂ)
    (Q : ∀ g, Matrix (Fin (E g)) (Fin c) ℂ)
    (x : Packet.ListOf r a) (y : Packet.ListOf r b) (z : Packet.ListOf r c)
    (f : Packet.ListOf r a) (s d : Fin r → ℂ) (V : Packet.ListOf r a)
    (front : LinearMap.ker (jointProj P Q) ≤ Packet.separated x y z f s V d)
    (residual : (Packet.separated x y z f s V d).map (jointProj P Q)=⊤) :
    GridSpan a b c r := by
  let S := Packet.separated x y z f s V d
  let π := jointProj P Q
  have full : S=⊤ := by
    apply top_unique
    intro t _
    have h : π t∈S.map π := by
      change jointProj P Q t ∈ (Packet.separated x y z f s V d).map (jointProj P Q)
      rw [residual]
      exact Submodule.mem_top
    obtain ⟨v,hv,eq⟩ := Submodule.mem_map.mp h
    have kernel : t-v∈LinearMap.ker π := by
      rw [LinearMap.mem_ker,map_sub,eq,sub_self]
    rw [←sub_add_cancel t v]
    exact S.add_mem (front kernel) hv
  obtain ⟨η,_,hη⟩ := Packet.exists_top full
  obtain ⟨θ,_,hθ⟩ := Packet.exists_top hη
  obtain ⟨δ,_,hδ⟩ := Packet.exists_top hθ
  exact grid_of_complex (Packet.complex_of_top _ y z hδ)

#print axioms grid_of_common_receiving
end
end RectangularH3.Centered.AmbientCharge

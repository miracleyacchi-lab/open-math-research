import PacketLayered

/-! A single arithmetic gate for all verified layered-packet transfers. -/
namespace RectangularH3.Packet
open scoped BigOperators

def HasLayerCover (a b c : ℕ) : Prop :=
  let r := expected a b c
  ∃ M Q : Fin a → ℕ, (∑ i,M i)=r ∧
    ∀ i, LayerCut b c r (M (finRotate a (finRotate a i))) (M (finRotate a i)) (M i) (Q i)

theorem grid_of_layer_cover {a b c : ℕ} (h : Strict a b c) (hc : HasLayerCover a b c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨M,Q,hr,hw⟩ := hc
  exact layered_primary M Q (by have := h.first; omega) hr (by have := h.ordered₂; omega) hw

#print axioms grid_of_layer_cover
end RectangularH3.Packet

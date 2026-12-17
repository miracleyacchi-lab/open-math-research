import CenteredGlobalFront101

namespace RectangularH3.Centered.AmbientCharge
open Matrix
noncomputable section
variable {a b c r : ℕ}

/-- Only the actual receiving rank remains: every kernel slice is supplied by
the same centered configuration without assumptions about rows at other points. -/
theorem grid_of_centered_owners
    (x : Packet.ListOf r a) (y : Packet.ListOf r b) (z : Packet.ListOf r c)
    (s t : Fin a → ℕ)
    (L : ∀ g, Fin (s g) → Fin r) (N : ∀ g, Fin (t g) → Fin r)
    (hL : ∀ g i, x (L g i) = Pi.single g 1) (hN : ∀ g i, x (N g i) = Pi.single g 1)
    (F : ∀ g, Matrix (Fin b) (Fin (b-s g)) ℂ)
    (G : ∀ g, Matrix (Fin c) (Fin (c-t g)) ℂ)
    (hf : ∀ g, Packet.QuotientSplit (labelRows y (L g)) (F g))
    (hg : ∀ g, Packet.QuotientSplit (labelRows z (N g)) (G g))
    (f : Packet.ListOf r a) (q d : Fin r → ℂ) (V : Packet.ListOf r a)
    (residual : (Packet.separated x y z f q V d).map
      (jointProj (fun g => (F g)ᵀ) (fun g => (G g)ᵀ))=⊤) :
    GridSpan a b c r :=
  grid_of_common_receiving _ _ x y z f q d V
    ((global_front x y z s t L N hL hN F G hf hg).trans
      (ordinary_le_separated x y z f q d V)) residual

#print axioms grid_of_centered_owners
end
end RectangularH3.Centered.AmbientCharge

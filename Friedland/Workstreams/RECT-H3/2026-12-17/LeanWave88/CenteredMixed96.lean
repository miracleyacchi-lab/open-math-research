import CenteredOrdinary94
import CenteredBasis85

namespace RectangularH3.Centered.AmbientCharge
open Matrix
noncomputable section
variable {a b c r : ℕ} {K E : Fin a → ℕ}

theorem ordinary_le_separated
    (x : Packet.ListOf r a) (y : Packet.ListOf r b) (z : Packet.ListOf r c)
    (f : Packet.ListOf r a) (s d : Fin r → ℂ) (V : Packet.ListOf r a) :
    Packet.tangentRows x y z ≤ Packet.separated x y z f s V d := by
  intro p hp
  apply Packet.constant_mem
  intro η _
  apply Packet.constant_mem
  intro θ _
  exact Packet.base_le_radial x y z _ hp

/-- The checked ordinary arm rows and supplied genuine charged rows
are combined in one and the same receiving space. A verified
coordinate certificate, rather than row counts, fills each block. -/
theorem mixed_receiver_certificate
    (P : ∀ g, Matrix (Fin (K g)) (Fin b) ℂ)
    (Q : ∀ g, Matrix (Fin (E g)) (Fin c) ℂ)
    (x : Packet.ListOf r a) (y : Packet.ListOf r b) (z : Packet.ListOf r c)
    (f : Packet.ListOf r a) (s d : Fin r → ℂ) (V : Packet.ListOf r a)
    (N M : Fin a → ℕ) (lab : ∀ g, Fin (N g) → Fin r)
    (charged : ∀ g, Fin (M g) → Slots K E → ℂ)
    (hcharge : ∀ g j, charged g j ∈
      (Packet.separated x y z f s V d).map (jointProj P Q) ⊓ blockSupported g) :
    let ordinary (g : Fin a) (j : Fin (N g)) (i : Slots K E) :=
      if i.1 = g then (P i.1).mulVec (y (lab g j)) i.2.1 *
        (Q i.1).mulVec (z (lab g j)) i.2.2 else 0
    ∀ (coeff : ∀ g, Receiver (K:=K) (E:=E) g → (Fin (N g) ⊕ Fin (M g)) → ℂ),
    (∀ g p q, (∑ j, coeff g p j * (Sum.elim (ordinary g) (charged g) j) ⟨g,q⟩) =
      if p=q then 1 else 0) →
    (Packet.separated x y z f s V d).map (jointProj P Q)=⊤ := by
  dsimp only
  intro coeff pivot
  classical
  let S := (Packet.separated x y z f s V d).map (jointProj P Q)
  change S=⊤
  apply top_of_supported_receiver_maps S
  intro g
  apply receiver_top_of_basis_certificate S g _ _ (coeff g) (pivot g)
  intro j
  cases j with
  | inl j =>
    constructor
    · exact Submodule.map_mono (ordinary_le_separated x y z f s d V)
        (ordinary_receiver_row P Q x y z g (lab g j))
    · intro i hi
      simp only [Sum.elim_inl, if_neg hi]
  | inr j => exact hcharge g j

#print axioms mixed_receiver_certificate
end
end RectangularH3.Centered.AmbientCharge

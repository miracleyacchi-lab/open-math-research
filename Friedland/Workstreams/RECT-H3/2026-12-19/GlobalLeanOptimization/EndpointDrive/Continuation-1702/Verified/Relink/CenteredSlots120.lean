import CenteredSlotsLocal1702

namespace RectangularH3.Centered
open Packet Matrix MvPolynomial
noncomputable section
variable {a b c r m n : ℕ} {L : Motion a r} {g : Fin a}

theorem grid_of_local_slots (L : Motion a r) (R : ∀ g, Receiver L b c g)
    (s : ∀ g, SlotSeed (R g)) : GridSpan a b c r :=
  grid_of_local_charges L R (fun g => (s g).local_seed)

#print axioms SlotSeed.local_seed
#print axioms grid_of_local_slots
end
end RectangularH3.Centered

import CenteredProjectionMatrix78
import PacketRows

namespace RectangularH3.Centered.AmbientCharge
open Matrix
noncomputable section
variable {a b c r : ℕ} {K E : Fin a → ℕ}

/-- An exterior ordinary label contributes its actual first-axis arm
to the selected receiving block. Its off-block components vanish
exactly, without an open-position or kernel assumption. -/
theorem ordinary_receiver_row
    (P : ∀ g, Matrix (Fin (K g)) (Fin b) ℂ)
    (Q : ∀ g, Matrix (Fin (E g)) (Fin c) ℂ)
    (x : Packet.ListOf r a) (y : Packet.ListOf r b) (z : Packet.ListOf r c)
    (g : Fin a) (j : Fin r) :
    (fun i : Slots K E =>
      if i.1 = g then (P i.1).mulVec (y j) i.2.1 *
        (Q i.1).mulVec (z j) i.2.2 else 0) ∈
      (Packet.tangentRows x y z).map (jointProj P Q) := by
  classical
  let X : Fin a → ℂ := Pi.single g 1
  refine Submodule.mem_map.mpr ⟨Packet.box X (y j) (z j),Packet.first_mem x y z j X,?_⟩
  funext i
  change jointProj P Q (fun p => X p.1 * (y j p.2.1 * z j p.2.2)) i = _
  calc
    _ = X i.1 * ((P i.1).mulVec (y j) i.2.1 *
      (Q i.1).mulVec (z j) i.2.2) := proj_box P Q X (y j) (z j) i
    _ = _ := ?_
  dsimp only [X]
  by_cases h : i.1 = g
  · simp [h]
  · simp [h]

#print axioms ordinary_receiver_row
end
end RectangularH3.Centered.AmbientCharge

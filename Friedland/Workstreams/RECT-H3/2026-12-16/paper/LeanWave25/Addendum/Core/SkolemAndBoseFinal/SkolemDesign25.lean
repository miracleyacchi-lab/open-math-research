import SkolemLaw25
import SteinerProduct23
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

namespace RectangularH3.ShortPencil.Steiner.Skolem
noncomputable section

/-- Every positive n gives an actual head on 6n+1 labels. -/
def law (n : ℕ) [NeZero n] : SteinerLaw (Point n) where
  op := op
  idem := op_idem
  comm := op_comm
  inv := op_inv

theorem point_card (n : ℕ) : Fintype.card (Point n) = 3*(2*n)+1 := by
  simp [Point,Color,Layer]
  omega

def finLaw (n : ℕ) [NeZero n] : SteinerLaw (Fin (3*(2*n)+1)) :=
  (law n).reindex (Fintype.equivFinOfCardEq (point_card n))

theorem design {n : ℕ} (hn : 0<n) :
    ∃ m, Nonempty (Design (3*(2*n)+1) m) := by
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  exact ⟨_,⟨designOfLaw _ (finLaw n)⟩⟩

#print axioms design
end
end RectangularH3.ShortPencil.Steiner.Skolem

import SplitActual153

namespace RectangularH3.SmallWide.Split161
open RectangularH3.Packet RectangularH3.SmallWide.Split153 Filter Topology
noncomputable section
variable {a b c r : ℕ}

/-- Ordinary first-factor tangent rows already survive all limits.
Their membership does not depend on any incoming-head rank condition. -/
theorem ordinary_split_row
    (x f : ListOf r a) (y : ListOf r b) (z : ListOf r c)
    (center : Fin r → ℂ) (slope : ℂ → ℂ → Fin r → ℂ)
    (velocity : ℂ → ℂ → ListOf r a)
    (i : Fin r) (u : Coords a) :
    box u (y i) (z i) ∈ splitActual x y z f center slope velocity := by
  let s : Fin r → ℂ := 0
  let p : Plan Empty x f s :=
    ⟨Empty.elim,Empty.elim,(fun j => j.elim),(fun j => j.elim),(fun j => j.elim)⟩
  apply front_splitActual x y z f center slope velocity s p
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ j => j.elim
  · exact (show tangentRows x y z ≤ front x y z f s p from le_sup_left)
      (first_mem x y z i u)

#print axioms ordinary_split_row
end
end RectangularH3.SmallWide.Split161

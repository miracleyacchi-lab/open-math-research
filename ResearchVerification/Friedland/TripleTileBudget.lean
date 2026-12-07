import Mathlib

namespace ResearchVerification

/-- Residual cell count for a three-dimensional marked group. -/
theorem triple_tile_residual_identity (t u v : ℤ) :
    t*(t-1)+2*t*u+2*t*v+3*u*v =
      3*(t+u)*(t+v)-t*((t+u)+(t+v)+1) := by
  ring

/-- Every marked count at least three has a single last block of size 3, 4 or 5. -/
theorem triple_tile_mark_partition (t : ℕ) (ht : 3 ≤ t) :
    ∃ q w : ℕ, (3 ≤ w ∧ w ≤ 5) ∧ t = 3*q+w := by
  refine ⟨(t-3)/3, 3+(t-3)%3, ?_, ?_⟩
  · constructor <;> omega
  · omega

end ResearchVerification

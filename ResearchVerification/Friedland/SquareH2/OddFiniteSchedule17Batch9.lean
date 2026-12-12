import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule17

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w1905 : Array (Array ℕ) := #[#[2846,0,0,0,0,0,1,5,10],
  #[1617,0,0,0,56,0,5,4,6],
  #[850,2,0,261,0,0,4,4,6],
  #[1449,0,0,112,0,0,4,4,6],
  #[778,0,0,280,0,0,4,4,6],
  #[1372,1,1,130,0,0,4,4,6],
  #[701,1,1,298,0,0,4,4,6],
  #[1298,2,0,149,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_1905 : Valid 8 1905 (by decide) w1905 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule17

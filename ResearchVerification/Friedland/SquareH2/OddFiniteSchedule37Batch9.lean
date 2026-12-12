import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule37

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w73 : Array (Array ℕ) := #[#[88,0,0,0,0,0,1,5,10],
  #[46,0,1,0,2,0,5,5,8],
  #[49,1,1,0,1,0,5,3,4],
  #[51,2,1,0,0,0,3,6,10],
  #[28,0,1,0,2,3,6,6,10],
  #[31,1,1,0,1,3,6,6,10],
  #[37,0,0,0,2,2,6,6,10],
  #[40,1,0,0,1,2,6,6,10],
  #[43,2,0,0,0,2,6,5,8],
  #[46,0,1,0,2,0,5,5,8],
  #[49,1,1,0,1,0,5,3,4],
  #[51,2,1,0,0,0,3,6,10],
  #[28,0,1,0,2,3,6,6,10],
  #[31,1,1,0,1,3,6,6,10],
  #[37,0,0,0,2,2,6,6,10],
  #[40,1,0,0,1,2,6,6,10],
  #[43,2,0,0,0,2,6,5,8],
  #[47,0,1,0,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_73 : Valid 18 73 (by decide) w73 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule37

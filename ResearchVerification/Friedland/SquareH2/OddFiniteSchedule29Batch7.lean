import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule29

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w57 : Array (Array ℕ) := #[#[69,0,0,0,0,0,1,4,8],
  #[42,0,0,1,0,0,4,5,8],
  #[41,0,0,0,1,0,5,5,8],
  #[36,1,1,0,1,0,5,6,10],
  #[37,0,1,0,0,1,6,6,10],
  #[34,1,0,1,0,1,6,6,10],
  #[33,1,0,0,1,1,6,6,10],
  #[34,0,0,0,0,2,6,6,10],
  #[29,1,1,0,0,2,6,5,8],
  #[24,0,0,3,2,0,5,5,8],
  #[23,0,0,2,3,0,5,5,8],
  #[22,0,0,1,4,0,5,5,8],
  #[21,0,0,0,5,0,5,5,8],
  #[18,1,1,0,5,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_57 : Valid 14 57 (by decide) w57 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule29

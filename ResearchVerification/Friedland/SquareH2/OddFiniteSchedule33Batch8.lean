import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule33

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w65 : Array (Array ℕ) := #[#[78,0,0,0,0,0,1,6,12],
  #[31,2,0,0,0,3,6,5,8],
  #[42,1,1,0,1,0,5,6,10],
  #[35,0,0,0,0,3,6,4,6],
  #[44,0,0,2,0,0,4,6,10],
  #[33,0,1,0,1,2,6,5,8],
  #[47,0,0,0,1,0,5,6,10],
  #[34,1,0,0,1,2,6,4,6],
  #[44,2,0,1,0,0,4,6,10],
  #[34,0,1,1,0,2,6,4,6],
  #[48,0,0,1,0,0,4,6,10],
  #[35,1,0,1,0,2,6,3,4],
  #[47,1,1,0,0,0,3,6,10],
  #[37,0,0,0,2,1,6,2,2],
  #[48,2,0,0,0,0,2,6,10],
  #[38,0,1,0,0,2,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_65 : Valid 16 65 (by decide) w65 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule33

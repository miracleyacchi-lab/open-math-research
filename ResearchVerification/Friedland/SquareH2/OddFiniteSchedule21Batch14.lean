import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule21

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w3781 : Array (Array ℕ) := #[#[5657,0,0,0,0,0,1,6,12],
  #[3339,0,0,0,0,72,6,5,8],
  #[2242,0,0,0,306,0,5,5,8],
  #[3141,0,0,0,126,0,5,5,8],
  #[2152,0,0,0,324,0,5,5,8],
  #[3051,0,0,0,144,0,5,5,8],
  #[2062,0,0,0,342,0,5,5,8],
  #[2961,0,0,0,162,0,5,5,8],
  #[1972,0,0,0,360,0,5,5,8],
  #[2872,0,0,0,180,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_3781 : Valid 10 3781 (by decide) w3781 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule21

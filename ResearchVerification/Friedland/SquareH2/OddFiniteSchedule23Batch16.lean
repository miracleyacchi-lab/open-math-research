import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule23

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w1680 : Array (Array ℕ) := #[#[2504,0,0,0,0,0,1,6,12],
  #[1431,1,1,0,1,38,6,6,10],
  #[1055,0,1,0,0,102,6,6,10],
  #[1345,0,1,0,2,52,6,6,10],
  #[1637,0,1,0,1,4,6,6,10],
  #[1258,2,0,0,0,68,6,6,10],
  #[1549,1,0,1,0,19,6,6,10],
  #[1171,1,0,0,1,82,6,6,10],
  #[1463,1,0,0,0,34,6,6,10],
  #[1084,0,0,0,2,96,6,6,10],
  #[1377,0,0,0,1,48,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_1680 : Valid 11 1680 (by decide) w1680 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w5061 : Array (Array ℕ) := #[#[7575,0,0,0,0,0,1,6,12],
  #[3467,0,0,0,0,264,6,6,10],
  #[4433,0,0,0,1,102,6,6,10],
  #[3378,0,0,0,1,278,6,6,10],
  #[4344,0,0,0,2,116,6,6,10],
  #[3289,0,0,0,2,292,6,6,10],
  #[4258,0,0,0,0,132,6,6,10],
  #[3203,0,0,0,0,308,6,6,10],
  #[4169,0,0,0,1,146,6,6,10],
  #[3114,0,0,0,1,322,6,6,10],
  #[4081,0,0,0,2,160,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_5061 : Valid 11 5061 (by decide) w5061 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule23

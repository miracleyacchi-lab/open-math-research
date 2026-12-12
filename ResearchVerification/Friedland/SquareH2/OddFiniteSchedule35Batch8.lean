import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule35

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w67 : Array (Array ℕ) := #[#[80,0,0,0,0,0,1,6,12],
  #[34,0,0,2,0,2,6,6,10],
  #[41,1,0,0,1,1,6,5,8],
  #[48,0,0,0,1,0,5,6,10],
  #[30,0,0,0,0,4,6,6,10],
  #[32,1,1,0,1,2,6,6,10],
  #[40,0,1,0,1,1,6,4,6],
  #[45,0,0,2,0,0,4,6,10],
  #[26,2,0,0,0,4,6,6,10],
  #[34,1,0,0,0,3,6,6,10],
  #[42,0,0,0,0,2,6,5,8],
  #[43,1,1,0,1,0,5,6,10],
  #[25,1,1,0,0,4,6,6,10],
  #[33,0,1,0,0,3,6,6,10],
  #[38,2,0,0,0,2,6,6,10],
  #[46,1,0,0,0,1,6,1,1],
  #[54,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_67 : Valid 17 67 (by decide) w67 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w68 : Array (Array ℕ) := #[#[82,0,0,0,0,0,1,3,6],
  #[47,2,1,0,0,0,3,6,10],
  #[30,0,1,0,2,2,6,6,10],
  #[38,1,1,0,0,2,6,6,10],
  #[48,0,0,0,0,1,6,6,10],
  #[28,0,1,0,0,4,6,6,10],
  #[33,1,1,0,1,2,6,6,10],
  #[44,0,0,0,1,1,6,4,6],
  #[50,0,0,1,0,0,4,6,10],
  #[30,0,1,1,0,3,6,6,10],
  #[39,0,0,0,2,1,6,6,10],
  #[46,1,0,0,0,1,6,6,10],
  #[26,1,1,0,0,4,6,6,10],
  #[37,0,0,0,0,3,6,6,10],
  #[42,1,0,0,1,1,6,4,6],
  #[48,1,0,1,0,0,4,6,10],
  #[33,0,0,0,1,3,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_68 : Valid 17 68 (by decide) w68 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w69 : Array (Array ℕ) := #[#[83,0,0,0,0,0,1,6,12],
  #[40,0,0,0,2,1,6,5,8],
  #[47,0,1,0,1,0,5,6,10],
  #[28,1,1,0,1,3,6,6,10],
  #[38,1,0,1,0,2,6,6,10],
  #[49,0,0,0,0,1,6,6,10],
  #[30,1,0,0,0,4,6,6,10],
  #[37,0,1,1,0,2,6,6,10],
  #[45,2,0,0,0,1,6,6,10],
  #[29,0,1,0,0,4,6,6,10],
  #[37,1,0,0,1,2,6,6,10],
  #[44,1,1,0,0,1,6,6,10],
  #[28,0,0,0,2,3,6,6,10],
  #[36,0,1,0,1,2,6,6,10],
  #[45,0,0,1,0,1,6,6,10],
  #[26,1,0,1,0,4,6,6,10],
  #[39,0,0,0,0,3,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_69 : Valid 17 69 (by decide) w69 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule35

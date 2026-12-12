import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule31

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w59 : Array (Array ℕ) := #[#[71,0,0,0,0,0,1,2,4],
  #[45,1,0,0,0,0,2,6,10],
  #[37,0,0,1,0,1,6,6,10],
  #[29,1,0,0,1,2,6,3,4],
  #[44,0,1,0,0,0,3,5,8],
  #[34,0,1,0,2,0,5,6,10],
  #[28,0,1,0,1,2,6,3,4],
  #[40,2,1,0,0,0,3,6,10],
  #[36,0,0,0,1,1,6,6,10],
  #[30,0,0,0,0,3,6,4,6],
  #[41,1,0,1,0,0,4,6,10],
  #[33,0,0,2,0,1,6,6,10],
  #[26,2,0,0,0,3,6,4,6],
  #[40,0,1,1,0,0,4,6,10],
  #[33,1,1,0,1,1,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_59 : Valid 15 59 (by decide) w59 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w60 : Array (Array ℕ) := #[#[72,0,0,0,0,0,1,6,12],
  #[32,1,1,0,1,1,6,6,10],
  #[28,0,1,0,0,3,6,4,6],
  #[40,2,0,1,0,0,4,6,10],
  #[34,0,0,2,0,1,6,6,10],
  #[29,1,0,0,0,3,6,4,6],
  #[44,0,0,1,0,0,4,6,10],
  #[37,0,0,0,1,1,6,6,10],
  #[27,1,1,0,1,2,6,3,4],
  #[43,1,1,0,0,0,3,5,8],
  #[35,0,1,0,2,0,5,6,10],
  #[29,0,0,2,0,2,6,2,2],
  #[44,2,0,0,0,0,2,6,10],
  #[38,0,0,1,0,1,6,6,10],
  #[32,0,0,0,1,2,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_60 : Valid 15 60 (by decide) w60 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w61 : Array (Array ℕ) := #[#[73,0,0,0,0,0,1,6,12],
  #[25,1,0,0,1,3,6,5,8],
  #[41,0,1,0,1,0,5,6,10],
  #[37,0,0,0,0,2,6,6,10],
  #[28,2,0,0,0,3,6,3,4],
  #[44,1,1,0,0,0,3,6,10],
  #[39,0,0,1,0,1,6,6,10],
  #[30,0,1,0,2,1,6,6,10],
  #[27,0,0,0,1,3,6,4,6],
  #[41,0,0,2,0,0,4,6,10],
  #[33,1,1,0,1,1,6,6,10],
  #[30,1,0,0,0,3,6,3,4],
  #[46,0,1,0,0,0,3,5,8],
  #[39,0,0,0,2,0,5,6,10],
  #[32,1,0,1,0,2,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_61 : Valid 15 61 (by decide) w61 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule31

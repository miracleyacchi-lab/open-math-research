import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule37

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w69 : Array (Array ℕ) := #[#[82,0,0,0,0,0,1,6,12],
  #[37,1,0,1,0,2,6,6,10],
  #[36,0,1,1,0,2,6,6,10],
  #[36,1,0,0,1,2,6,6,10],
  #[35,0,1,0,1,2,6,6,10],
  #[37,0,0,0,0,3,6,6,10],
  #[33,2,0,0,0,3,6,6,10],
  #[32,1,1,0,0,3,6,6,10],
  #[33,0,0,1,0,3,6,6,10],
  #[30,0,1,0,2,2,6,6,10],
  #[32,0,0,0,1,3,6,6,10],
  #[29,0,0,2,0,3,6,6,10],
  #[27,1,1,0,1,3,6,6,10],
  #[29,1,0,0,0,4,6,6,10],
  #[28,0,1,0,0,4,6,6,10],
  #[27,0,0,0,2,3,6,6,10],
  #[26,1,0,1,0,4,6,2,2],
  #[54,1,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_69 : Valid 18 69 (by decide) w69 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w70 : Array (Array ℕ) := #[#[84,0,0,0,0,0,1,1,2],
  #[56,0,0,0,0,0,1,1,1],
  #[56,0,0,0,0,0,1,1,1],
  #[56,0,0,0,0,0,1,1,1],
  #[56,0,0,0,0,0,1,1,1],
  #[56,0,0,0,0,0,1,1,1],
  #[56,0,0,0,0,0,1,1,1],
  #[56,0,0,0,0,0,1,1,1],
  #[56,0,0,0,0,0,1,1,1],
  #[56,0,0,0,0,0,1,1,1],
  #[56,0,0,0,0,0,1,1,1],
  #[56,0,0,0,0,0,1,1,1],
  #[56,0,0,0,0,0,1,1,1],
  #[56,0,0,0,0,0,1,1,1],
  #[56,0,0,0,0,0,1,1,1],
  #[56,0,0,0,0,0,1,1,1],
  #[56,0,0,0,0,0,1,1,1],
  #[56,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_70 : Valid 18 70 (by decide) w70 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w71 : Array (Array ℕ) := #[#[85,0,0,0,0,0,1,6,12],
  #[43,1,0,0,0,2,6,6,10],
  #[43,0,1,0,1,1,6,6,10],
  #[46,0,0,0,1,1,6,6,10],
  #[45,1,0,1,0,1,6,6,10],
  #[46,1,1,0,0,1,6,6,10],
  #[49,1,0,0,0,1,6,5,8],
  #[49,0,1,0,1,0,5,5,8],
  #[52,0,0,0,1,0,5,4,6],
  #[51,1,0,1,0,0,4,3,4],
  #[52,1,1,0,0,0,3,2,2],
  #[54,1,0,0,0,0,2,6,10],
  #[26,0,1,0,2,3,6,6,10],
  #[29,0,0,0,2,3,6,6,10],
  #[29,2,0,0,0,4,6,6,10],
  #[29,1,1,0,1,3,6,6,10],
  #[32,1,0,0,1,3,6,6,10],
  #[33,0,1,0,2,2,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_71 : Valid 18 71 (by decide) w71 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w72 : Array (Array ℕ) := #[#[86,0,0,0,0,0,1,6,12],
  #[30,2,0,0,0,4,6,6,10],
  #[33,1,0,0,1,3,6,6,10],
  #[36,0,0,0,2,2,6,6,10],
  #[36,1,1,0,1,2,6,6,10],
  #[39,0,1,0,2,1,6,6,10],
  #[42,2,0,0,0,2,6,6,10],
  #[45,1,0,0,1,1,6,5,8],
  #[48,0,0,0,2,0,5,5,8],
  #[48,1,1,0,1,0,5,4,6],
  #[50,2,0,1,0,0,4,2,2],
  #[53,2,0,0,0,0,2,6,10],
  #[28,1,0,1,0,4,6,6,10],
  #[32,1,0,0,0,4,6,6,10],
  #[35,0,0,0,1,3,6,6,10],
  #[35,1,1,0,0,3,6,6,10],
  #[38,0,1,0,1,2,6,6,10],
  #[41,1,0,1,0,2,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_72 : Valid 18 72 (by decide) w72 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule37

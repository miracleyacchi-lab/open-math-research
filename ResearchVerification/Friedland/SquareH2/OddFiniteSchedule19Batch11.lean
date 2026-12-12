import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule19

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w384 : Array (Array ℕ) := #[#[563,0,0,0,0,0,1,5,10],
  #[273,0,0,2,19,0,5,5,8],
  #[333,1,0,0,8,0,5,4,6],
  #[146,1,0,57,0,0,4,4,6],
  #[228,0,0,37,0,0,4,5,8],
  #[323,1,0,0,10,0,5,4,6],
  #[133,0,1,60,0,0,4,4,6],
  #[212,2,0,40,0,0,4,5,8],
  #[314,1,0,0,12,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_384 : Valid 9 384 (by decide) w384 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w541 : Array (Array ℕ) := #[#[798,0,0,0,0,0,1,5,10],
  #[275,0,0,2,50,0,5,5,8],
  #[375,0,1,0,31,0,5,5,8],
  #[472,1,1,0,11,0,5,4,6],
  #[226,2,1,75,0,0,4,5,8],
  #[404,0,0,1,25,0,5,5,8],
  #[501,1,0,1,5,0,5,4,6],
  #[265,2,0,66,0,0,4,5,8],
  #[431,0,1,1,19,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_541 : Valid 9 541 (by decide) w541 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w908 : Array (Array ℕ) := #[#[1349,0,0,0,0,0,1,5,10],
  #[729,1,1,0,33,0,5,4,6],
  #[326,1,0,143,0,0,4,5,8],
  #[659,1,0,1,47,0,5,5,8],
  #[848,0,1,2,8,0,5,5,8],
  #[590,0,0,0,62,0,5,5,8],
  #[777,0,0,3,22,0,5,4,6],
  #[390,1,0,127,0,0,4,5,8],
  #[708,1,0,0,38,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_908 : Valid 9 908 (by decide) w908 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w2737 : Array (Array ℕ) := #[#[4092,0,0,0,0,0,1,5,10],
  #[1649,0,0,0,216,0,5,5,8],
  #[2293,1,1,0,86,0,5,5,8],
  #[1574,1,1,0,230,0,5,5,8],
  #[2221,0,0,3,99,0,5,5,8],
  #[1502,0,0,3,243,0,5,5,8],
  #[2150,0,0,2,114,0,5,4,6],
  #[1001,0,0,432,0,0,4,5,8],
  #[2080,0,0,1,129,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_2737 : Valid 9 2737 (by decide) w2737 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule19

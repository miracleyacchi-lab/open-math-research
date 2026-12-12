import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule23

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w452 : Array (Array ℕ) := #[#[662,0,0,0,0,0,1,6,12],
  #[329,1,1,0,0,18,6,6,10],
  #[378,0,0,1,0,10,6,6,10],
  #[422,0,1,0,2,1,6,5,8],
  #[255,1,0,0,37,0,5,5,8],
  #[314,0,1,0,25,0,5,6,10],
  #[388,0,0,0,0,9,6,6,10],
  #[431,2,0,0,0,1,6,5,8],
  #[267,0,0,0,35,0,5,5,8],
  #[324,0,0,2,22,0,5,6,10],
  #[393,0,1,1,0,7,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_452 : Valid 11 452 (by decide) w452 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w553 : Array (Array ℕ) := #[#[814,0,0,0,0,0,1,6,12],
  #[529,0,1,1,0,1,6,5,8],
  #[336,0,0,3,39,0,5,6,10],
  #[447,0,0,0,0,16,6,6,10],
  #[510,0,0,2,0,4,6,5,8],
  #[314,0,0,1,45,0,5,6,10],
  #[426,0,1,0,0,19,6,6,10],
  #[494,0,0,0,0,8,6,5,8],
  #[288,1,1,0,50,0,5,6,10],
  #[407,0,0,1,0,22,6,6,10],
  #[474,0,1,0,0,11,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_553 : Valid 11 553 (by decide) w553 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w714 : Array (Array ℕ) := #[#[1055,0,0,0,0,0,1,6,12],
  #[565,1,0,0,1,22,6,6,10],
  #[664,0,1,0,0,6,6,5,8],
  #[422,0,0,3,54,0,5,6,10],
  #[579,0,0,0,1,20,6,6,10],
  #[675,2,0,0,0,4,6,6,10],
  #[490,2,0,0,0,35,6,6,10],
  #[589,0,1,1,0,18,6,6,10],
  #[689,1,0,0,0,2,6,6,10],
  #[504,1,0,0,0,33,6,6,10],
  #[601,0,1,0,2,15,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_714 : Valid 11 714 (by decide) w714 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w1005 : Array (Array ℕ) := #[#[1491,0,0,0,0,0,1,6,12],
  #[625,2,0,0,0,61,6,6,10],
  #[781,1,1,0,1,34,6,6,10],
  #[939,1,0,0,1,8,6,6,10],
  #[695,1,0,1,0,49,6,6,10],
  #[851,1,1,0,0,23,6,5,8],
  #[515,0,0,0,96,0,5,6,10],
  #[765,0,0,2,0,37,6,6,10],
  #[921,0,1,1,0,11,6,6,10],
  #[679,0,0,0,2,51,6,6,10],
  #[835,2,0,0,0,26,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_1005 : Valid 11 1005 (by decide) w1005 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule23

import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule21

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w215 : Array (Array ℕ) := #[#[308,0,0,0,0,0,1,6,12],
  #[131,0,1,0,0,12,6,5,8],
  #[123,0,0,2,15,0,5,5,8],
  #[134,1,0,0,14,0,5,5,8],
  #[146,0,0,0,12,0,5,5,8],
  #[154,0,1,1,9,0,5,5,8],
  #[164,0,0,3,6,0,5,5,8],
  #[175,1,0,1,5,0,5,5,8],
  #[187,0,0,1,3,0,5,4,6],
  #[195,0,1,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_215 : Valid 10 215 (by decide) w215 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w244 : Array (Array ℕ) := #[#[352,0,0,0,0,0,1,6,12],
  #[204,0,1,1,0,4,6,5,8],
  #[214,1,1,0,3,0,5,5,8],
  #[112,0,0,2,23,0,5,5,8],
  #[129,1,0,1,20,0,5,5,8],
  #[147,0,0,2,16,0,5,5,8],
  #[164,1,0,1,13,0,5,5,8],
  #[182,0,0,2,9,0,5,5,8],
  #[199,1,0,1,6,0,5,5,8],
  #[217,0,0,2,2,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_244 : Valid 10 244 (by decide) w244 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w283 : Array (Array ℕ) := #[#[410,0,0,0,0,0,1,6,12],
  #[192,0,0,1,0,13,6,5,8],
  #[198,1,0,1,14,0,5,5,8],
  #[226,0,1,0,9,0,5,5,8],
  #[251,0,1,1,3,0,5,5,8],
  #[138,1,0,1,26,0,5,5,8],
  #[166,0,1,0,21,0,5,5,8],
  #[192,0,1,1,15,0,5,5,8],
  #[218,0,1,2,9,0,5,5,8],
  #[247,1,0,0,5,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_283 : Valid 10 283 (by decide) w283 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w336 : Array (Array ℕ) := #[#[490,0,0,0,0,0,1,6,12],
  #[305,0,1,0,0,3,6,5,8],
  #[174,0,1,0,30,0,5,5,8],
  #[214,0,1,0,22,0,5,5,8],
  #[254,0,1,0,14,0,5,5,8],
  #[293,0,1,0,6,0,5,5,8],
  #[165,0,0,3,30,0,5,5,8],
  #[205,0,0,3,22,0,5,5,8],
  #[245,0,0,3,14,0,5,5,8],
  #[285,0,0,3,6,0,5,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_336 : Valid 10 336 (by decide) w336 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule21

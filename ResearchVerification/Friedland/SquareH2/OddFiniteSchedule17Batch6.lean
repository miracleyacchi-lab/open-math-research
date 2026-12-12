import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule17

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w69 : Array (Array ℕ) := #[#[93,0,0,0,0,0,1,4,8],
  #[46,0,0,4,0,0,4,4,6],
  #[33,1,1,6,0,0,4,3,4],
  #[5,2,18,0,0,0,3,3,4],
  #[57,1,1,0,0,0,3,4,6],
  #[46,2,0,3,0,0,4,4,6],
  #[38,0,0,6,0,0,4,4,6],
  #[26,1,1,8,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_69 : Valid 8 69 (by decide) w69 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w76 : Array (Array ℕ) := #[#[103,0,0,0,0,0,1,3,6],
  #[12,0,19,0,0,0,3,4,6],
  #[22,0,0,12,0,0,4,2,2],
  #[49,10,0,0,0,0,2,2,2],
  #[23,23,0,0,0,0,2,3,4],
  #[33,0,12,0,0,0,3,3,4],
  #[19,1,16,0,0,0,3,3,4],
  #[6,2,20,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_76 : Valid 8 76 (by decide) w76 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w85 : Array (Array ℕ) := #[#[117,0,0,0,0,0,1,4,8],
  #[66,2,0,2,0,0,4,4,6],
  #[59,2,1,3,0,0,4,4,6],
  #[54,2,0,5,0,0,4,4,6],
  #[47,2,1,6,0,0,4,4,6],
  #[42,2,0,8,0,0,4,4,6],
  #[35,2,1,9,0,0,4,4,6],
  #[31,2,0,11,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_85 : Valid 8 85 (by decide) w85 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w94 : Array (Array ℕ) := #[#[130,0,0,0,0,0,1,4,8],
  #[51,0,0,9,0,0,4,4,6],
  #[44,2,1,9,0,0,4,4,6],
  #[42,1,1,10,0,0,4,4,6],
  #[40,0,1,11,0,0,4,4,6],
  #[35,2,0,12,0,0,4,4,6],
  #[33,1,0,13,0,0,4,4,6],
  #[32,0,0,14,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_94 : Valid 8 94 (by decide) w94 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule17

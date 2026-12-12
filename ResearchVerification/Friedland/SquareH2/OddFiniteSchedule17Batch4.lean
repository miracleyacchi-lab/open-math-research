import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule17

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w41 : Array (Array ℕ) := #[#[51,0,0,0,0,0,1,4,8],
  #[8,0,1,6,0,0,4,3,4],
  #[9,1,8,0,0,0,3,2,2],
  #[13,11,0,0,0,0,2,1,1],
  #[34,0,0,0,0,0,1,3,4],
  #[7,2,8,0,0,0,3,2,2],
  #[11,12,0,0,0,0,2,1,1],
  #[35,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_41 : Valid 8 41 (by decide) w41 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w42 : Array (Array ℕ) := #[#[53,0,0,0,0,0,1,3,6],
  #[16,1,6,0,0,0,3,2,2],
  #[27,4,0,0,0,0,2,3,4],
  #[6,0,10,0,0,0,3,2,2],
  #[6,15,0,0,0,0,2,1,1],
  #[35,0,0,0,0,0,1,3,4],
  #[8,2,8,0,0,0,3,2,2],
  #[14,11,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_42 : Valid 8 42 (by decide) w42 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w45 : Array (Array ℕ) := #[#[57,0,0,0,0,0,1,4,8],
  #[11,2,0,6,0,0,4,2,2],
  #[1,19,0,0,0,0,2,1,1],
  #[38,0,0,0,0,0,1,3,4],
  #[13,1,8,0,0,0,3,2,2],
  #[26,6,0,0,0,0,2,3,4],
  #[7,1,10,0,0,0,3,2,2],
  #[15,12,0,0,0,0,2,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_45 : Valid 8 45 (by decide) w45 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w48 : Array (Array ℕ) := #[#[62,0,0,0,0,0,1,4,8],
  #[31,1,0,2,0,0,4,3,4],
  #[4,1,12,0,0,0,3,4,6],
  #[29,2,0,2,0,0,4,3,4],
  #[2,2,12,0,0,0,3,4,6],
  #[30,0,1,2,0,0,4,3,4],
  #[3,0,13,0,0,0,3,4,6],
  #[29,1,1,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_48 : Valid 8 48 (by decide) w48 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule17

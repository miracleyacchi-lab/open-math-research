import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule19

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w19 : Array (Array ℕ) := #[#[19,0,0,0,0,0,1,3,6],
  #[2,0,4,0,0,0,3,1,1],
  #[13,0,0,0,0,0,1,2,2],
  #[9,2,0,0,0,0,2,2,2],
  #[5,4,0,0,0,0,2,2,2],
  #[1,6,0,0,0,0,2,3,4],
  #[3,2,2,0,0,0,3,3,4],
  #[2,1,3,0,0,0,3,3,4],
  #[2,0,4,0,0,0,3,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_19 : Valid 9 19 (by decide) w19 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w20 : Array (Array ℕ) := #[#[21,0,0,0,0,0,1,1,2],
  #[14,0,0,0,0,0,1,1,1],
  #[14,0,0,0,0,0,1,1,1],
  #[14,0,0,0,0,0,1,1,1],
  #[14,0,0,0,0,0,1,1,1],
  #[14,0,0,0,0,0,1,1,1],
  #[14,0,0,0,0,0,1,1,1],
  #[14,0,0,0,0,0,1,1,1],
  #[15,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_20 : Valid 9 20 (by decide) w20 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w21 : Array (Array ℕ) := #[#[22,0,0,0,0,0,1,2,4],
  #[1,7,0,0,0,0,2,2,2],
  #[5,5,0,0,0,0,2,2,2],
  #[9,3,0,0,0,0,2,2,2],
  #[13,1,0,0,0,0,2,1,1],
  #[15,0,0,0,0,0,1,1,1],
  #[15,0,0,0,0,0,1,1,1],
  #[15,0,0,0,0,0,1,1,1],
  #[16,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_21 : Valid 9 21 (by decide) w21 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w22 : Array (Array ℕ) := #[#[23,0,0,0,0,0,1,4,8],
  #[1,2,1,2,0,0,4,3,4],
  #[0,2,4,0,0,0,3,3,4],
  #[3,2,3,0,0,0,3,2,2],
  #[0,8,0,0,0,0,2,2,2],
  #[6,5,0,0,0,0,2,2,2],
  #[12,2,0,0,0,0,2,1,1],
  #[16,0,0,0,0,0,1,1,1],
  #[16,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_22 : Valid 9 22 (by decide) w22 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule19

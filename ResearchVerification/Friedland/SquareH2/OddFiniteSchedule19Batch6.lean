import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule19

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w50 : Array (Array ℕ) := #[#[64,0,0,0,0,0,1,3,6],
  #[35,2,1,0,0,0,3,4,6],
  #[12,2,1,6,0,0,4,4,6],
  #[22,1,1,4,0,0,4,4,6],
  #[32,0,1,2,0,0,4,2,2],
  #[38,2,0,0,0,0,2,4,6],
  #[15,2,0,6,0,0,4,4,6],
  #[25,1,0,4,0,0,4,4,6],
  #[35,0,0,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_50 : Valid 9 50 (by decide) w50 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w53 : Array (Array ℕ) := #[#[68,0,0,0,0,0,1,5,10],
  #[30,1,0,1,2,0,5,4,6],
  #[36,1,1,1,0,0,4,4,6],
  #[15,0,1,7,0,0,4,4,6],
  #[25,1,1,4,0,0,4,4,6],
  #[34,2,1,1,0,0,4,4,6],
  #[13,1,1,7,0,0,4,4,6],
  #[23,2,1,4,0,0,4,4,6],
  #[38,0,0,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_53 : Valid 9 53 (by decide) w53 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w56 : Array (Array ℕ) := #[#[72,0,0,0,0,0,1,5,10],
  #[22,1,0,0,5,0,5,4,6],
  #[29,0,0,5,0,0,4,4,6],
  #[41,0,1,1,0,0,4,4,6],
  #[19,1,0,7,0,0,4,4,6],
  #[32,1,1,3,0,0,4,2,2],
  #[46,1,0,0,0,0,2,4,6],
  #[22,2,1,5,0,0,4,4,6],
  #[37,2,0,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_56 : Valid 9 56 (by decide) w56 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w59 : Array (Array ℕ) := #[#[77,0,0,0,0,0,1,5,10],
  #[39,1,0,0,2,0,5,4,6],
  #[16,0,0,9,0,0,4,4,6],
  #[29,2,1,4,0,0,4,3,4],
  #[46,1,1,0,0,0,3,4,6],
  #[26,1,0,6,0,0,4,4,6],
  #[43,0,0,2,0,0,4,4,6],
  #[21,0,1,7,0,0,4,4,6],
  #[36,2,0,3,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_59 : Valid 9 59 (by decide) w59 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule19

import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule17

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w105 : Array (Array ℕ) := #[#[147,0,0,0,0,0,1,1,2],
  #[98,0,0,0,0,0,1,1,1],
  #[98,0,0,0,0,0,1,1,1],
  #[98,0,0,0,0,0,1,1,1],
  #[98,0,0,0,0,0,1,1,1],
  #[98,0,0,0,0,0,1,1,1],
  #[98,0,0,0,0,0,1,1,1],
  #[98,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_105 : Valid 8 105 (by decide) w105 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w120 : Array (Array ℕ) := #[#[169,0,0,0,0,0,1,4,8],
  #[79,1,0,8,0,0,4,4,6],
  #[85,0,0,7,0,0,4,4,6],
  #[86,2,1,5,0,0,4,4,6],
  #[92,1,1,4,0,0,4,4,6],
  #[98,0,1,3,0,0,4,4,6],
  #[101,2,0,2,0,0,4,4,6],
  #[107,1,0,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_120 : Valid 8 120 (by decide) w120 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w141 : Array (Array ℕ) := #[#[200,0,0,0,0,0,1,4,8],
  #[56,1,0,19,0,0,4,4,6],
  #[66,2,0,16,0,0,4,4,6],
  #[79,0,1,13,0,0,4,4,6],
  #[89,1,1,10,0,0,4,4,6],
  #[99,2,1,7,0,0,4,4,6],
  #[114,0,0,5,0,0,4,4,6],
  #[124,1,0,2,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_141 : Valid 8 141 (by decide) w141 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w168 : Array (Array ℕ) := #[#[241,0,0,0,0,0,1,4,8],
  #[134,0,1,6,0,0,4,4,6],
  #[153,0,1,1,0,0,4,4,6],
  #[61,2,0,24,0,0,4,4,6],
  #[81,2,0,19,0,0,4,4,6],
  #[101,2,0,14,0,0,4,4,6],
  #[121,2,0,9,0,0,4,4,6],
  #[141,2,0,4,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_168 : Valid 8 168 (by decide) w168 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule17

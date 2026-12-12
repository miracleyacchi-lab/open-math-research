import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule19

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w112 : Array (Array ℕ) := #[#[156,0,0,0,0,0,1,5,10],
  #[93,1,0,1,1,0,5,4,6],
  #[83,1,1,4,0,0,4,4,6],
  #[77,0,1,6,0,0,4,4,6],
  #[68,2,0,8,0,0,4,4,6],
  #[62,1,0,10,0,0,4,4,6],
  #[56,0,0,12,0,0,4,4,6],
  #[45,2,1,13,0,0,4,4,6],
  #[40,1,1,15,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_112 : Valid 9 112 (by decide) w112 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w123 : Array (Array ℕ) := #[#[172,0,0,0,0,0,1,5,10],
  #[80,0,0,0,7,0,5,4,6],
  #[62,1,1,12,0,0,4,4,6],
  #[58,1,1,13,0,0,4,4,6],
  #[54,1,1,14,0,0,4,4,6],
  #[50,1,1,15,0,0,4,4,6],
  #[46,1,1,16,0,0,4,4,6],
  #[42,1,1,17,0,0,4,4,6],
  #[39,1,1,18,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_123 : Valid 9 123 (by decide) w123 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w136 : Array (Array ℕ) := #[#[192,0,0,0,0,0,1,1,2],
  #[128,0,0,0,0,0,1,1,1],
  #[128,0,0,0,0,0,1,1,1],
  #[128,0,0,0,0,0,1,1,1],
  #[128,0,0,0,0,0,1,1,1],
  #[128,0,0,0,0,0,1,1,1],
  #[128,0,0,0,0,0,1,1,1],
  #[128,0,0,0,0,0,1,1,1],
  #[128,0,0,0,0,0,1,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_136 : Valid 9 136 (by decide) w136 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w153 : Array (Array ℕ) := #[#[217,0,0,0,0,0,1,5,10],
  #[110,1,1,0,6,0,5,4,6],
  #[105,2,0,9,0,0,4,4,6],
  #[113,0,0,8,0,0,4,4,6],
  #[116,1,1,6,0,0,4,4,6],
  #[121,2,0,5,0,0,4,4,6],
  #[129,0,0,4,0,0,4,4,6],
  #[132,1,1,2,0,0,4,4,6],
  #[137,2,0,1,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_153 : Valid 9 153 (by decide) w153 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule19

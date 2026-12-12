import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w934 : Array (Array ℕ) := #[#[1383,0,0,0,0,0,1,6,12],
  #[562,1,0,0,1,59,6,6,10],
  #[697,0,0,0,2,36,6,6,10],
  #[828,1,1,0,1,14,6,6,10],
  #[592,1,0,0,1,54,6,6,10],
  #[727,0,0,0,2,31,6,6,10],
  #[858,1,1,0,1,9,6,6,10],
  #[622,1,0,0,1,49,6,6,10],
  #[757,0,0,0,2,26,6,6,10],
  #[888,1,1,0,1,4,6,6,10],
  #[652,1,0,0,1,44,6,6,10],
  #[787,0,0,0,2,21,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_934 : Valid 12 934 (by decide) w934 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w1311 : Array (Array ℕ) := #[#[1949,0,0,0,0,0,1,6,12],
  #[1086,1,1,0,1,34,6,1,1],
  #[1299,0,0,0,0,0,1,6,10],
  #[984,0,0,1,0,52,6,6,10],
  #[1191,1,0,1,0,17,6,6,10],
  #[878,0,1,0,1,69,6,6,10],
  #[1086,1,1,0,1,34,6,1,1],
  #[1299,0,0,0,0,0,1,6,10],
  #[984,0,0,1,0,52,6,6,10],
  #[1191,1,0,1,0,17,6,6,10],
  #[878,0,1,0,1,69,6,6,10],
  #[1086,1,1,0,1,34,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_1311 : Valid 12 1311 (by decide) w1311 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w2194 : Array (Array ℕ) := #[#[3273,0,0,0,0,0,1,6,12],
  #[1443,0,0,2,0,122,6,6,10],
  #[1828,1,0,1,0,58,6,6,10],
  #[1339,0,0,0,2,139,6,6,10],
  #[1727,0,0,0,0,76,6,6,10],
  #[2111,0,0,0,1,11,6,6,10],
  #[1618,0,1,0,2,92,6,6,10],
  #[2005,0,1,0,0,29,6,6,10],
  #[1515,1,0,0,0,111,6,6,10],
  #[1899,1,0,0,1,46,6,6,10],
  #[1408,0,1,1,0,128,6,6,10],
  #[1794,1,1,0,0,64,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_2194 : Valid 12 2194 (by decide) w2194 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w6601 : Array (Array ℕ) := #[#[9884,0,0,0,0,0,1,6,12],
  #[5848,0,1,0,0,123,6,6,10],
  #[4478,0,0,0,0,352,6,6,10],
  #[5741,0,0,2,0,140,6,6,10],
  #[4369,0,1,1,0,369,6,6,10],
  #[5637,0,0,1,0,158,6,6,10],
  #[4265,0,1,0,0,387,6,6,10],
  #[5533,0,0,0,0,176,6,6,10],
  #[4158,0,0,2,0,404,6,6,10],
  #[5424,0,1,1,0,193,6,6,10],
  #[4054,0,0,1,0,422,6,6,10],
  #[5321,0,1,0,0,211,6,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_6601 : Valid 12 6601 (by decide) w6601 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule25

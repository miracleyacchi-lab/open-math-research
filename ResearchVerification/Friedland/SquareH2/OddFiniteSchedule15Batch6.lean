import ResearchVerification.Friedland.SquareH2.OddCountSchedule

/-! Exact arithmetic certificates from the retained odd-axis proof.
These are Valid schedules, not unconditional tensor theorems. -/
namespace ResearchVerification.Friedland.SquareH2.OddFiniteSchedule15

open OddCountSchedule SquareWidthAnchors
open scoped BigOperators Nat

def w176 : Array (Array ℕ) := #[#[254,0,0,0,0,0,1,3,6],
  #[65,0,35,0,0,0,3,3,4],
  #[111,1,19,0,0,0,3,4,6],
  #[158,2,1,1,0,0,4,3,4],
  #[30,1,46,0,0,0,3,3,4],
  #[76,2,30,0,0,0,3,4,6],
  #[139,0,1,7,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_176 : Valid 7 176 (by decide) w176 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w247 : Array (Array ℕ) := #[#[361,0,0,0,0,0,1,1,2],
  #[240,0,0,0,0,0,1,3,4],
  #[75,2,54,0,0,0,3,4,6],
  #[184,1,1,13,0,0,4,1,1],
  #[240,0,0,0,0,0,1,3,4],
  #[75,2,54,0,0,0,3,4,6],
  #[184,1,1,13,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_247 : Valid 7 247 (by decide) w247 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w416 : Array (Array ℕ) := #[#[614,0,0,0,0,0,1,4,8],
  #[297,1,1,27,0,0,4,1,1],
  #[409,0,0,0,0,0,1,3,4],
  #[161,0,83,0,0,0,3,4,6],
  #[350,2,1,13,0,0,4,3,4],
  #[76,2,110,0,0,0,3,4,6],
  #[297,1,1,27,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_416 : Valid 7 416 (by decide) w416 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

def w1261 : Array (Array ℕ) := #[#[1881,0,0,0,0,0,1,3,6],
  #[247,0,336,0,0,0,3,4,6],
  #[974,0,0,70,0,0,4,3,4],
  #[163,0,364,0,0,0,3,4,6],
  #[918,0,0,84,0,0,4,3,4],
  #[79,0,392,0,0,0,3,4,6],
  #[863,0,0,98,0,0,4,1,1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_1261 : Valid 7 1261 (by decide) w1261 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  fin_cases i <;> first | (exact ((Nat.lt_irrefl 0) hi).elim) | decide +kernel

end ResearchVerification.Friedland.SquareH2.OddFiniteSchedule15

import SecondTerminalCheck145
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.Second
open Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
def last181Numeric : Array (Array Nat) := #[#[202,58,345,722,698,726,778,995,201,155,247],#[831,282,9,143,139,344,656,577,95,116,224],#[880,1004,345,887,341,10,0,921,844,692,602],#[495,172,538,405,665,517,643,383,766,469,619],#[786,845,836,344,563,413,539,498,241,298,631],#[467,850,152,840,528,537,208,995,185,702,952],#[912,520,480,434,545,736,908,449,614,771,596],#[415,626,728,474,479,279,399,659,402,815,228],#[950,838,350,562,383,648,440,468,279,735,732],#[309,661,721,557,416,100,259,780,228,953,504],#[874,644,137,2,37,293,921,571,364,985,184]]
def last181Inverses : Array Nat := #[5,41,266,251,206,822,928,661,577,523,442]
def last181Packed : PackedMat 11 11 (ZMod 1009) :=
  Vector.ofFn fun i => Vector.ofFn fun j => (((last181Numeric[i.val]!)[j.val]! : ℕ) : ZMod 1009)
def last181Steps : List (Fin 11 × Fin 11 × ZMod 1009) :=
  (List.finRange 11).map (fun i => (i, i, ((last181Inverses[i.val]! : ℕ) : ZMod 1009)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem last181_literal_minor_kernel_zero :
    ∀ v : Fin 11 → ZMod 1009, (packedView last181Packed).mulVec v = 0 → v = 0 := by
  apply packed_kernel_of_bool145 last181Packed last181Steps (row := id)
  · intro op hop
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hop
    have nz : ∀ i : Fin 11, (((last181Inverses[i.val]! : ℕ) : ZMod 1009)) ≠ 0 := by decide
    exact nz i
  · decide +kernel
#print axioms last181_literal_minor_kernel_zero
end RectangularH3.Second

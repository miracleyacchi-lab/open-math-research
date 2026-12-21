import G29Small01PadeConsumption0925
import G29Small01LeftPolyPrefix296

namespace RectangularH3.Krylov.Small01LeftPolyTapes
open Polynomial RectangularH3.External.G29.Small01.Bank0 TemporalCompact01L
noncomputable section
set_option maxRecDepth 12000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

/-- The consumer of the accepted Padé/Bézout polynomial interpretation and
the prefix through 296. The only unfilled input is the physical Krylov tail;
it is neither computed by exponentiation here nor assumed to be verified. -/
theorem exact_left_det_ne_zero_of_tail_0925
    (tail : ∀ i : ℕ, 296 ≤ i → i < 2082 →
      (digit (2^40) packedmoments i : ZMod 1009) =
        moments exactScaled actualObserver actualInitial i) :
    exactScaled.det ≠ 0 := by
  refine det_ne_zero_of_checked_moments exactScaled actualObserver actualInitial
    (fun i => (digit (2^40) packedmoments i : ZMod 1009))
    (FieldTape packedP 1041) (FieldTape packedQ 1042)
    (FieldTape packedU 1040) (FieldTape packedV 1041) ?_
    left_poly_degrees_0925.1 left_poly_degrees_0925.2 ?_ left_bezout_modular_0925
  · intro i hi
    by_cases h : i < 296
    · exact packed_prefix296_physical i h
    · exact tail i (by omega) hi
  · exact (congrArg (fun S : (ZMod 1009)[X] =>
        (Polynomial.X : (ZMod 1009)[X])^2082 ∣ FieldTape packedQ 1042 * S - FieldTape packedP 1041)
      (fieldTape_eq_trunc packedmoments 2082)).mp left_pade_modular_0925

#print axioms exact_left_det_ne_zero_of_tail_0925
end
end RectangularH3.Krylov.Small01LeftPolyTapes

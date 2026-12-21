import G29KrylovBezout
import G29KrylovTemporalDigits
import G29Small01LeftPolyTapes
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.Krylov.Small01LeftPolyTapes
open Polynomial
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

abbrev NatTape (w m : ℕ) : ℕ[X] := tracePoly (digit (2^40) w) m
abbrev FieldTape (w m : ℕ) : (ZMod 1009)[X] :=
  (NatTape w m).map (Nat.castRingHom (ZMod 1009))

theorem natTape_coeff (w m i : ℕ) :
    (NatTape w m).coeff i = if i < m then digit (2^40) w i else 0 := by
  by_cases hi : i < m
  · simpa only [if_pos hi] using (coeff_tracePoly (digit (2^40) w) hi)
  · simp [NatTape, tracePoly, coeff_monomial, eq_comm, hi]

theorem fieldTape_coeff (w m i : ℕ) :
    (FieldTape w m).coeff i = if i < m then (digit (2^40) w i : ZMod 1009) else 0 := by
  rw [coeff_map,natTape_coeff]
  split <;> simp

theorem fieldTape_eq_trunc (w m : ℕ) :
    FieldTape w m = trunc (fun i => (digit (2^40) w i : ZMod 1009)) m := by
  ext i
  rw [fieldTape_coeff,trunc_coeff]

theorem left_poly_degrees_0925 :
    (FieldTape packedQ 1042).natDegree = 1041 ∧ (FieldTape packedP 1041).natDegree < 1041 := by
  refine ⟨?_,?_⟩
  · apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      rw [fieldTape_coeff,if_neg (by omega)]
    · rw [fieldTape_coeff,if_pos (by decide : 1041 < 1042)]
      decide +kernel
  · rw [fieldTape_eq_trunc]
    exact trunc_natDegree_lt _ (by decide)

#print axioms fieldTape_eq_trunc
#print axioms left_poly_degrees_0925
end
end RectangularH3.Krylov.Small01LeftPolyTapes

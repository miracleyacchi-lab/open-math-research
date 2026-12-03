import Mathlib

-- Candidate exact rational certificates; not a formalization of the forest proof.
namespace Erdős1052LeafPathArithmetic

theorem pure_leaf_envelope_lt_target :
    (89335319756800 : ℚ) / 44968830912243 <
      2 / ((1 + 1 / (2 : ℚ)^8) * (1 + 1 / (5 : ℚ)^41)) := by
  norm_num

theorem odd_e_one_low_mixed_leaf_lt_target :
    (2286984185774080000000 : ℚ) / 1174191306333178544271 <
      2 / ((1 + 1 / (2 : ℚ)^6) * (1 + 1 / (5 : ℚ)^41)) := by
  norm_num

theorem high_binary_one_extra_low_mixed_leaf_lt_target :
    (90280621800147858227200000000 : ℚ) / 45338212403742376004915554407 <
      2 / ((1 + 1 / (2 : ℚ)^8) * (1 + 1 / (5 : ℚ)^41)) := by
  norm_num

#print axioms pure_leaf_envelope_lt_target
#print axioms odd_e_one_low_mixed_leaf_lt_target
#print axioms high_binary_one_extra_low_mixed_leaf_lt_target
end Erdős1052LeafPathArithmetic

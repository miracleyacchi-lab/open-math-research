import Mathlib

namespace Erdos1052PurePrefixArithmetic

-- Candidate arithmetic lemmas only. Not compiled in this run.
theorem no_mixed_gap :
    (1180591620717411303424 : ℚ) / 600933325557896522919 + 50587 / 32000000 <
      2 / ((1 + 1 / (2 : ℚ)^6) * (1 + 1 / (5 : ℚ)^41)) := by
  norm_num

theorem large_anchor_gap :
    (1180591620717411303424 : ℚ) / 600933325557896522919 * (128 / 126) + 50587 / 32000000 <
      2 / ((1 + 1 / (2 : ℚ)^17) * (1 + 1 / (5 : ℚ)^41)) := by
  norm_num

theorem high_certificate_gap :
    (3169176467503500963009207529063818373783 : ℚ) / 1584607690585620359812183922944000000000 <
      2 / ((1 + 1 / (2 : ℚ)^17) * (1 + 1 / (5 : ℚ)^41)) := by
  norm_num

#print axioms no_mixed_gap
#print axioms large_anchor_gap
#print axioms high_certificate_gap

end Erdos1052PurePrefixArithmetic

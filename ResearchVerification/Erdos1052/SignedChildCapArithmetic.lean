import Mathlib

namespace ResearchVerification.Erdos1052

theorem signedChildCap_equation (Q p J b w : ℕ)
    (hQ : Q = 5^b * p) (hp : p + 1 = 2 * 5^w * J) :
    Q + 5^b = 2 * J * 5^(b+w) := by
  calc
    Q + 5^b = 5^b * (p+1) := by rw [hQ]; ring
    _ = 2 * J * 5^(b+w) := by rw [hp, pow_add]; ring

theorem signedChildCap_odd_five_bound :
    (211681280 : ℚ) / 136550757 <
      (1024 : ℚ) / 625 * (5^41 / (5^41+1)) := by
  norm_num

theorem signedChildCap_four_five_bound :
    (61440 : ℚ) / 37873 <
      (1024 : ℚ) / 625 * (5^41 / (5^41+1)) := by
  norm_num

end ResearchVerification.Erdos1052

#print axioms ResearchVerification.Erdos1052.signedChildCap_equation
#print axioms ResearchVerification.Erdos1052.signedChildCap_odd_five_bound
#print axioms ResearchVerification.Erdos1052.signedChildCap_four_five_bound

import Mathlib

/- Arithmetic consequence only. Not the forest or formal H2 proof. -/
namespace Erdos1052ResidueRankDraft

theorem eight_supplier_budget (c e w1 w2 w3 w4 w5 w6 w7 w8 : ℕ)
    (hc : c ≤ 2) (h1 : w1 ≤ 1) (h2 : w2 ≤ 2)
    (h3 : w3 ≤ 3) (h4 : w4 ≤ 3) (h5 : w5 ≤ 4)
    (h6 : w6 ≤ 4) (h7 : w7 ≤ 4) (h8 : w8 ≤ 4)
    (he : e = c+w1+w2+w3+w4+w5+w6+w7+w8) : e ≤ 27 := by
  omega

theorem eight_supplier_large_exponent (c e w1 w2 w3 w4 w5 w6 w7 w8 : ℕ)
    (hc : c ≤ 2) (h1 : w1 ≤ 1) (h2 : w2 ≤ 2)
    (h3 : w3 ≤ 3) (h4 : w4 ≤ 3) (h5 : w5 ≤ 4)
    (h6 : w6 ≤ 4) (h7 : w7 ≤ 4) (h8 : w8 ≤ 4)
    (he : 41 ≤ e) : e ≠ c+w1+w2+w3+w4+w5+w6+w7+w8 := by
  omega

#print axioms eight_supplier_budget
#print axioms eight_supplier_large_exponent
end Erdos1052ResidueRankDraft

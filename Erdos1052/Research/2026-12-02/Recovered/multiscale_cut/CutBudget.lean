import Mathlib

namespace Erdos1052MultiscaleCut

-- Arithmetic candidate only, not the exact forest construction or Matveev.
theorem half_cut_budget (m H Y ell : ℕ)
    (hH : H ≤ ell) (hell : 2 * ell ≤ m)
    (hgap : 4 * m ≤ 4 * Y + 4 * H + m) : m ≤ 4 * Y := by
  omega

theorem positive_integer_numerator_gap (u v : ℕ) (h : v < u) :
    v + 1 ≤ u := by
  omega

#print axioms half_cut_budget
#print axioms positive_integer_numerator_gap
end Erdos1052MultiscaleCut

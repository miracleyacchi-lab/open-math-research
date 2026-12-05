import Mathlib

namespace ResearchVerification
namespace Friedland

/-- Exact dimension budget in the zero pair-kernel transition band. -/
theorem sharedCross_bandZero (h u eta : ℕ) :
    min ((2 * h + u) * eta) (h * (2 * eta + 2)) =
      2 * h * eta + min (u * eta) (2 * h) := by
  have hl : (2 * h + u) * eta = 2 * h * eta + u * eta := by ring
  have hr : h * (2 * eta + 2) = 2 * h * eta + 2 * h := by ring
  rw [hl, hr]
  omega

/-- Exact dimension budget in the one-dimensional pair-kernel transition band. -/
theorem sharedCross_bandOne (h u eta : ℕ) (he : 1 ≤ eta) :
    min ((2 * h + u) * eta) (h * (2 * eta + 1)) =
      h * (2 * eta - 1) + h + min (u * eta) h := by
  have hl : (2 * h + u) * eta = 2 * h * eta + u * eta := by ring
  have hr : h * (2 * eta + 1) = 2 * h * eta + h := by ring
  have hb : h * (2 * eta - 1) + h = 2 * h * eta := by
    calc
      h * (2 * eta - 1) + h = h * ((2 * eta - 1) + 1) := by ring
      _ = h * (2 * eta) := by congr 1 <;> omega
      _ = 2 * h * eta := by ring
  rw [hl, hr, hb]
  omega

/-- Number of free pair-line slots after pure and mixed extra rows. -/
theorem sharedCross_slots (h L v E : ℕ) (hE : E ≤ h)
    (hv : 2 * E = L + v) (hL : L ≤ h) :
    2 * (h - E) + v = 2 * h - L ∧ h ≤ 2 * (h - E) + v := by
  omega

end Friedland
end ResearchVerification

#print axioms ResearchVerification.Friedland.sharedCross_bandZero
#print axioms ResearchVerification.Friedland.sharedCross_bandOne
#print axioms ResearchVerification.Friedland.sharedCross_slots

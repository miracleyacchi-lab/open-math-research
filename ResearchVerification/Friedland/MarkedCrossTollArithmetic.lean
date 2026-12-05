import Mathlib

namespace ResearchVerification
namespace Friedland

/-- Endpoint degree accounting for an internal/external split of edges. -/
theorem markedCross_internal_external (u D i j L : ℤ)
    (hcap : 2 * i + j ≤ u * D) (hext : j ≤ L) :
    2 * (i + j) ≤ u * D + L := by omega

/-- The support compression bound, with twice the edge count to avoid division. -/
theorem markedCross_compression_budget (n D H E delta : ℤ)
    (hn : 2 ≤ n) (hD : 0 ≤ D) (hH : H ≤ D + 1)
    (hE : 2 * E ≤ H * D) (hdelta : delta ≤ (n - 2) * E) :
    2 * delta ≤ (n - 2) * (D * (D + 1)) := by
  have h1 : H * D ≤ (D + 1) * D := mul_le_mul_of_nonneg_right hH hD
  have h2 : 2 * E ≤ (D + 1) * D := hE.trans h1
  have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hn)
  nlinarith

end Friedland
end ResearchVerification

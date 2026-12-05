import Mathlib

namespace ResearchVerification
namespace Friedland

/-- Divisibility of two coranks implies divisibility of the rank gain. -/
theorem mixedArm_dvd_gain (h x y : ℤ) (hx : h ∣ x) (hy : h ∣ y) :
    h ∣ x - y := dvd_sub hx hy

/-- The kernel dimension identity after quotienting by one extra pure arm. -/
theorem mixedArm_kernel_identity (m d n e l : ℤ) :
    (m - 1) * (d - n) - (((m - 1) * d - e) + l - m * n) =
      e + n - l := by ring

/-- The joint arm bound expressed in terms of lost arm dimensions. -/
theorem mixedArm_sum_budget (a b c mu la lb lc : ℤ)
    (h : (a - la) + (b - lb) + (c - lc) ≤ mu) :
    a + b + c - mu ≤ la + lb + lc := by omega

end Friedland
end ResearchVerification

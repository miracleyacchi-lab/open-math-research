import Mathlib

/-! Arithmetic candidates only. No kernel verification has been performed.
These are not a Lean formalization of the whole root-core/packet theorem. -/
namespace Erdos1052RootCorePacketCap

theorem coupled_core_cap_arithmetic (a h : ℝ) (ha : 14 ≤ a)
    (hh : a < h + 7) : a / 2 < h := by
  linarith

theorem packet_budget_arithmetic (q c x : ℝ)
    (hq : 6 * (5 * x + 1) ≤ q)
    (h : (2 / 3 : ℝ) * q - 1 < c + 5 * x) : q / 2 < c := by
  linarith

theorem polynomial_core_checks :
    317^32 * 2^210 ≤ (5:ℕ)^205 ∧
    318^32 < (2:ℕ)^311 ∧
    319^32 < 2 * (318:ℕ)^32 ∧
    193^21 * 2^126 ≤ (5:ℕ)^123 ∧
    194^21 < (2:ℕ)^191 ∧
    195^21 < 2 * (194:ℕ)^21 := by
  norm_num

end Erdos1052RootCorePacketCap

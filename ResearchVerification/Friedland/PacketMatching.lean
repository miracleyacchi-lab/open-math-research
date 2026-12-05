import Mathlib

open scoped BigOperators

namespace ResearchVerification.Friedland

/-- The independent coordinate hyperplanes and one mixed hyperplane
    used in the literal common-anchor packet. -/
theorem packetHyperplaneZero {k : ℕ} (i : Fin k) (α x : Fin k → ℂ)
    (hi : α i ≠ 0) (hz : ∀ j, j ≠ i → x j = 0)
    (h : ∑ j, α j * x j = 0) : x = 0 := by
  classical
  have hsum : (∑ j, α j * x j) = α i * x i := by
    apply Finset.sum_eq_single i
    · intro j _ hji
      rw [hz j hji, mul_zero]
    · simp
  rw [hsum] at h
  have hxi : x i = 0 := (mul_eq_zero.mp h).resolve_left hi
  funext j
  change x j = 0
  by_cases hj : j = i
  · subst j
    exact hxi
  · exact hz j hj

/-- One packet subtracts k-1 common probes and one extra selected component. -/
theorem packetDimensionSubtraction (d0 N k E e : ℤ) :
    d0 - (k - 1) * E - e - (N - (k - 1) * E) = d0 - N - e := by
  ring

theorem packetClippedSubtraction (x e : ℤ) (he : 0 ≤ e)
    (h : e ≤ max 0 x) : max 0 (x - e) = max 0 x - e := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_right hx] at h ⊢
    rw [max_eq_right (sub_nonneg.mpr h)]
  · have hn : x ≤ 0 := by omega
    rw [max_eq_left hn] at h ⊢
    have hs : x - e ≤ 0 := by omega
    rw [max_eq_left hs]
    omega

def packetPrimary (a b r t : ℤ) : ℤ :=
  (a - t) * (b - t) - (r - t)

/-- Repeated clusters with arbitrary multiplicities of two adjacent sizes. -/
theorem packetMixedClusterBudget (a b c r m p q n : ℤ)
    (hc : c = (p + q) * n) (hr : r = (p * m + q * (m + 1)) * n) :
    n * (p * packetPrimary a b r m + q * packetPrimary a b r (m + 1)) +
        (r * (a + b + c - 2) - a * b * c) =
      n * (p * m * (m - 1) + q * m * (m + 1)) := by
  rw [hc, hr]
  unfold packetPrimary
  ring

/-- Scaled perfect-rank identity, before the exact divisibility step. -/
theorem packetRatioPerfect (k T j : ℤ) :
    let a := 2 * T
    let b := a + j
    let c := (2 * k - 1) * b - a + 2
    k * a * b = T * (a + b + c - 2) := by
  dsimp
  ring

end ResearchVerification.Friedland

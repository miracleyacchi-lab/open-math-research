import CyclicEtaCleared2258
import Mathlib.Tactic.Ring

namespace RectangularH3.G29OneTarget

open MvPolynomial
open scoped BigOperators

variable {σ J G R : Type*} [Fintype J] [DecidableEq J] [DecidableEq G] [DecidableEq R]

/-- All the same-donor labels are in this sum, but only the evaluation
point's group and that group's one prescribed receiver survive η=0. -/
theorem one_receiver_packet_at_zero2258
    (A : J → G) (center : G → ℂ) (speed : J → ℂ) (dest : G → R)
    (η : σ) (t : σ → ℂ) (hzero : t η = 0) (u : J) (g : R) (w Y : J → ℂ) :
    (∑ j, w j * eval t (etaNumerator2258 A center speed
      (fun G => if dest G = g then 1 else 0) η u j) * Y j) =
      if dest (A u) = g then
        eval t (etaProduct2258 A center speed η u) *
          (∑ j, if j ≠ u ∧ A j = A u then w j * Y j else 0)
      else 0 := by
  simp_rw [eta_numerator_at_zero2258 A center speed _ η t u _ hzero]
  by_cases hh : dest (A u) = g
  · rw [if_pos hh, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = u
    · simp [hj]
    by_cases hg : A j = A u
    · simp [hj, hg, hh, mul_comm, mul_left_comm, mul_assoc]
    · simp [hj, hg]
  · rw [if_neg hh]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j = u
    · simp [hj]
    by_cases hg : A j = A u
    · simp [hj, hg, hh]
    · simp [hj, hg]

#print axioms one_receiver_packet_at_zero2258

end RectangularH3.G29OneTarget

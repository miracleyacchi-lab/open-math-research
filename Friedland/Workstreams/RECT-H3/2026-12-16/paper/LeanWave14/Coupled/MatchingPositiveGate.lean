import MatchingPrimalAssembly
import MatchingPositiveBudget
import MatchingZeroExcess

namespace RectangularH3.Boundary.Matching
open MvPolynomial
open RectangularH3.MatchingCaseThree

variable {a b c r t n d e : ℕ}

structure PositiveDonorBudget (a b c r t n d e : ℕ) : Prop where
  mark : a*t≤r
  nonempty : 0<t
  q_bound : n+1<a
  room_middle : b=t+d+1
  room_right : t+(n+1)*t≤c
  excess : t+e=(n+1)*d+1
  pos : 0<e
  upper : e<d
  global : b*c≤r+t*L b c

/-- Only the single-receiver augmented rank construction remains;
the off-matching rank and bounded-grid transfer are proved. -/
theorem grid_of_positive_donor_budget
    (h : PositiveDonorBudget a b c r t n d e)
    (hlocal : ∀ (Q : Fin a × Fin t ↪ Fin r) (g : Fin a), ∃ p : PairVar b c r → ℂ,
      Function.Surjective
        ((primalMatrix (cyclicLayout h.q_bound) Q
          (Fin.succAboveEmb (0 : Fin (n+1))) 0 g).map (eval p)).mulVec) :
    GridSpan a b c r := by
  classical
  obtain ⟨Q⟩ : Nonempty ((Fin a × Fin t) ↪ Fin r) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h.mark)
  have ht : n*d+1≤t := by
    have H := h.excess
    rw [Nat.add_mul,Nat.one_mul] at H
    have := h.upper
    omega
  apply swap_first
  apply swap_last
  exact grid_of_primal_charts (cyclicLayout h.q_bound) Q (Fin.succAboveEmb 0) 0
    (Fin.succAbove_ne 0) (fun _ h => Fin.exists_succAbove_eq h) ht h.room_middle (hlocal Q)

theorem count_outside (h : PositiveDonorBudget a b c r t n d e) :
    (b-t)*(c-(t+(n+1)*t)) + t*e ≤ r-(t+(n+1)*t) := by
  have H : t+(n+1)*t=(n+1+1)*t := by ring
  have hR : t+(n+1)*t≤r := by
    rw [H]
    exact (Nat.mul_le_mul_right t (Nat.succ_le_of_lt h.q_bound)).trans h.mark
  exact positive_excess_budget h.nonempty h.excess h.room_middle h.room_right hR h.global

#print axioms grid_of_positive_donor_budget
#print axioms count_outside
end RectangularH3.Boundary.Matching

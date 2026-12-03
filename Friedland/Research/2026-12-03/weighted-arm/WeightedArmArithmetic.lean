import Mathlib

/-! Arithmetic pieces of the weighted upper-degree barrier.
No geometry, generic rank, or original conjecture is formalized here.
Uncompiled candidate. -/
namespace FriedlandWeightedArm

theorem after_deletion (d n slack q count removed : ℕ)
    (hcount : d ≤ count + n) (hremoved : removed ≤ slack)
    (hdegree : q + n + slack ≤ d) : q ≤ count - removed := by
  omega

theorem weighted_multiplicity {ι : Type*} [Fintype ι]
    (w degree count : ι → ℕ) (h : ∀ i, degree i ≤ count i) :
    (∑ i, w i * degree i) ≤ ∑ i, w i * count i := by
  classical
  exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left (w i) (h i))

theorem slack_identity (N r d rho delta slack : ℕ)
    (h₁ : rho + delta = N) (h₂ : rho + slack = r*d) :
    r*d + delta = N + slack := by omega

theorem family_budget (k b : ℤ) :
    let a := 4*k
    let mu := 2*(2*k-1)^2+k
    let c := (2*k-1)*b+mu
    let r := (4*k-2)*b+1
    r*(a+b+c-2)-a*b*c = a-2+mu := by
  dsimp
  ring

theorem family_residue_constant (k : ℤ) :
    2*(2*(2*k-1)^2+k)-1 = (2*k-1)*(8*k-3) := by ring

theorem family_gamma_congruence (r c D n gamma : ℤ)
    (hr : r = 2*c-D) (hg : D*gamma = n*c+1) :
    r*gamma+1 = c*(2*gamma-n) := by
  rw [hr]
  linear_combination -hg

end FriedlandWeightedArm

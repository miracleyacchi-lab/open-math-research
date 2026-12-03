import Mathlib

namespace ResearchVerification
namespace FriedlandGroupedTransfer

/-- The two scales prevent the mark perturbation from contaminating the
leading-order pure-pair transfer equation. -/
theorem twoScale {K : Type*} [Field K] (e alpha u v w : K)
    (he : e ≠ 0) (hm : u + e^2 * alpha * w = 0)
    (hd : u + e*v = 0) : v = e*alpha*w := by
  have hz : e * (v - e*alpha*w) = 0 := by
    linear_combination hd - hm
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left he)

/-- Subtract two marked tangent equations to recover an ordered swap. -/
theorem markSwap {K : Type*} [Field K] (e alpha beta u v : K)
    (he : e ≠ 0) (hab : alpha ≠ beta)
    (h1 : u + e^2*alpha*v = 0) (h2 : u + e^2*beta*v = 0) : v = 0 := by
  have hz : (e^2*(alpha-beta))*v = 0 := by
    linear_combination h1 - h2
  exact (mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (pow_ne_zero 2 he) (sub_ne_zero.mpr hab))

/-- Unused dummy preparation capacity equals the rounding slack in scalar units. -/
theorem groupedBudget (a b m t h q : ℤ)
    (hq : m*(q+a+m-2) = h*(t-m)) :
    m*(b-m-h-q) = m*(a+b-2)-t*h := by
  linear_combination -hq

/-- Complementation is the recursive step of the Euclidean packing. -/
theorem complementWeight {ι : Type*} [Fintype ι]
    (w : ι → ℤ) (mark : ι → Bool) :
    (∑ i, if mark i then 0 else w i) =
      (∑ i, w i) - (∑ i, if mark i then w i else 0) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : mark i <;> simp [h]

/-- Exact dimension budget for the new four-row perfect family. -/
theorem fourRowPerfect (k : ℤ) :
    4*(10*k+8)*(15*k+10) =
      (24*k+16)*(4+(10*k+8)+(15*k+10)-2) := by
  ring

end FriedlandGroupedTransfer
#print axioms FriedlandGroupedTransfer.twoScale
#print axioms FriedlandGroupedTransfer.markSwap
#print axioms FriedlandGroupedTransfer.groupedBudget
#print axioms FriedlandGroupedTransfer.complementWeight
#print axioms FriedlandGroupedTransfer.fourRowPerfect
end ResearchVerification

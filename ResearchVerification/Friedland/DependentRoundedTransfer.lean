import Mathlib

namespace ResearchVerification
namespace FriedlandDependentRoundedTransfer

/-- Exact marked swap for a linear functional, without coordinate assumptions
on the other factors at which the trilinear form is evaluated. -/
theorem vectorSwap {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    (H : X →ₗ[K] K) (x x' : X) (e α β : K)
    (he : e ≠ 0) (hab : α ≠ β)
    (h1 : H (x + (e^2*α) • x') = 0)
    (h2 : H (x + (e^2*β) • x') = 0) : H x' = 0 := by
  simp only [map_add, map_smul, smul_eq_mul] at h1 h2
  have hz : (e^2*(α-β))*H x' = 0 := by
    linear_combination h1 - h2
  exact (mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (pow_ne_zero 2 he) (sub_ne_zero.mpr hab))

/-- A dummy transfer in the presence of a second-order mark perturbation. -/
theorem vectorTransfer {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    (H : X →ₗ[K] K) (x y z : X) (e α : K)
    (he : e ≠ 0) (hm : H (x + (e^2*α) • z) = 0)
    (hd : H (x + e • y) = 0) : H y = e*α*H z := by
  simp only [map_add, map_smul, smul_eq_mul] at hm hd
  have hz : e*(H y-e*α*H z) = 0 := by
    linear_combination hd - hm
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left he)

/-- Vanishing of a lane functional on spanning evaluations. -/
theorem spanZero {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    (H : X →ₗ[K] K) (S : Set X) (h : ∀ y ∈ S, H y = 0)
    {x : X} (hx : x ∈ Submodule.span K S) : H x = 0 := by
  have hs : Submodule.span K S ≤ LinearMap.ker H :=
    Submodule.span_le.mpr (fun y hy => LinearMap.mem_ker.mpr (h y hy))
  exact LinearMap.mem_ker.mp (hs hx)

/-- All cuts of the extra one-unit-edge routing problem, including the
small and large subset regimes. Variables are integers to avoid truncation. -/
theorem roundedCut (a n d j k : ℤ) (hj : 0 ≤ j) (hjn : j ≤ n)
    (hk : 0 ≤ k) (hkA : k ≤ a-1) (hbudget : (k+1)*n ≤ a*d) :
    k*j ≤ (a-n)*min d j + (n-j)*min (d-1) j + j*min (d-1) (j-1) := by
  by_cases hsmall : j < d
  · rw [min_eq_right (show j ≤ d by omega),
      min_eq_right (show j ≤ d-1 by omega),
      min_eq_right (show j-1 ≤ d-1 by omega)]
    calc
      k*j ≤ (a-1)*j := mul_le_mul_of_nonneg_right hkA hj
      _ = (a-n)*j+(n-j)*j+j*(j-1) := by ring
  · rw [min_eq_left (show d ≤ j by omega),
      min_eq_left (show d-1 ≤ j by omega),
      min_eq_left (show d-1 ≤ j-1 by omega)]
    calc
      k*j ≤ k*n := mul_le_mul_of_nonneg_left hjn hk
      _ ≤ a*d-n := by linarith
      _ = (a-n)*d+(n-j)*(d-1)+j*(d-1) := by ring

/-- Low-row unused preparation slots equal the Euclidean remainder. -/
theorem baseBudget (a b m k h d : ℤ)
    (hs : a+b-2 = (k+1)*h+d) :
    (b-m-h)-(k*h-a-m+2) = d := by
  linear_combination hs

/-- Exact scalar slack after raising n lanes by one. -/
theorem remainderBudget (a h d k n : ℤ) :
    a*((k+1)*h+d) = (k+1)*(a*h+n)+(a*d-(k+1)*n) := by
  ring

/-- A perfect family using dependent marks in both factor directions. -/
theorem sevenRowPerfect (v : ℤ) :
    7*(3*v-2)*(4*v+4) = (12*v-8)*(7+(3*v-2)+(4*v+4)-2) := by
  ring

end FriedlandDependentRoundedTransfer
#print axioms FriedlandDependentRoundedTransfer.vectorSwap
#print axioms FriedlandDependentRoundedTransfer.vectorTransfer
#print axioms FriedlandDependentRoundedTransfer.spanZero
#print axioms FriedlandDependentRoundedTransfer.roundedCut
#print axioms FriedlandDependentRoundedTransfer.baseBudget
#print axioms FriedlandDependentRoundedTransfer.remainderBudget
#print axioms FriedlandDependentRoundedTransfer.sevenRowPerfect
end ResearchVerification

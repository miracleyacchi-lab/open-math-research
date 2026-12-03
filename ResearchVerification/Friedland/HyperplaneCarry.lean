import Mathlib

namespace ResearchVerification

/-- When group equality and the label-coordinate zeros hold, the common
covector is zero in every coordinate of a full coordinate group. -/
theorem hyperplaneCarryGroupZero {K : Type*} [Zero K] {I J : Type*}
    (H : I → J → K) (r : I) (label : J → I)
    (heq : ∀ j k, H (label j) k = H r k)
    (hz : ∀ j, H (label j) j = 0) : H r = 0 := by
  funext j
  exact (heq j j).symm.trans (hz j)

/-- The direct sum of separate coefficient blocks has zero kernel if each
coordinate coefficient map is injective. -/
theorem hyperplaneCarryCoordinateKernel {K I J : Type*} [Zero K]
    (v : J → I → K) (F : J → (I → K) → (I → K))
    (hinj : ∀ j, Function.Injective (F j))
    (hzero : ∀ j, F j 0 = 0) (hv : ∀ j, F j (v j) = 0) : v = 0 := by
  funext j
  apply hinj j
  exact (hv j).trans (hzero j).symm

/-- The last pure dummy kills the intersection graph left by a mixed dummy. -/
theorem hyperplaneCarryMixedKernel {K N E Z : Type*} [Semiring K]
    [AddCommMonoid N] [AddCommMonoid E] [AddCommMonoid Z]
    [Module K N] [Module K E] [Module K Z]
    (f : N →ₗ[K] Z) (g : E →ₗ[K] Z)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (n : N) (e : E) (hmix : f n + g e = 0) (hn : f n = 0) :
    n = 0 ∧ e = 0 := by
  constructor
  · apply hf
    simpa using hn
  · apply hg
    simpa [hn] using hmix

/-- Exact per-band equality budget, including the leftover small group. -/
theorem hyperplaneCarryBandBudget (p t s k m : ℤ) (hp : p=k*t+m) :
    p*s*(t-1)-t*s*(p-k-1)=s*(t-m) := by
  rw [hp]
  ring

/-- The two remainder budgets add without an extra carry point. -/
theorem hyperplaneCarryTotalBudget (D E t n q r v : ℤ)
    (hD : D=t*n+r) (hE : E=t*q+v) :
    D+E-t*(n+q)=r+v := by
  rw [hD, hE]
  ring

end ResearchVerification

#print axioms ResearchVerification.hyperplaneCarryGroupZero
#print axioms ResearchVerification.hyperplaneCarryCoordinateKernel
#print axioms ResearchVerification.hyperplaneCarryMixedKernel
#print axioms ResearchVerification.hyperplaneCarryBandBudget
#print axioms ResearchVerification.hyperplaneCarryTotalBudget

import Mathlib.LinearAlgebra.Prod

namespace RectangularH3.SecondCarryChain

variable {K U V W X : Type*} [Field K]
variable [AddCommGroup U] [Module K U]
variable [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W]
variable [AddCommGroup X] [Module K X]

/-- The next stage is computed on actual old solutions and newly introduced variables.
Injectivity of the old readout on the old solution subspace, not on its ambient space,
is enough for the combined readout to preserve all solutions. -/
omit [AddCommGroup W] [Module K W] in
theorem stage_readout_injective
    (S : Submodule K U) (R : S →ₗ[K] V) (hR : Function.Injective R) :
    Function.Injective (fun uv : S × W => (R uv.1, uv.2)) := by
  intro x y h
  have hs : x.2 = y.2 := congrArg (fun p : V × W => p.2) h
  exact Prod.ext (hR (congrArg (fun p : V × W => p.1) h)) hs

/-- In a nonterminal SECOND step, independence of the trailing part of an exact
kernel basis makes its readout faithful. The trailing matrix is the readout
composed with the inclusion of the kernel basis. -/
theorem carry_injective_of_exact_kernel (A : U →ₗ[K] V)
    (B : W ≃ₗ[K] LinearMap.ker A) (R : LinearMap.ker A →ₗ[K] X)
    (h : Function.Injective (fun w : W => R (B w))) :
    Function.Injective R := by
  intro x y hxy
  have hx : R (B (B.symm x)) = R (B (B.symm y)) := by simpa using hxy
  have hxy' := h hx
  simpa using congrArg (fun w : W => B w) hxy'

/-- A terminal block with zero exact kernel kills every accumulated solution.
This consumes injectivity of the actual terminal linear map. A dimension
prediction or a report of success from a script cannot supply this input. -/
theorem terminal_solution_zero (A : U →ₗ[K] V) (hA : Function.Injective A)
    (x : U) (hx : A x = 0) : x = 0 := by
  exact hA (hx.trans A.map_zero.symm)

end RectangularH3.SecondCarryChain

#print axioms RectangularH3.SecondCarryChain.stage_readout_injective
#print axioms RectangularH3.SecondCarryChain.carry_injective_of_exact_kernel
#print axioms RectangularH3.SecondCarryChain.terminal_solution_zero

import SecondReserve90
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! Independence of the literal swapped root-products on the physical
two-axis evaluation grid. Specializing along the common diagonal solves
the original scalar node equations. -/
namespace RectangularH3.SecondReserve90
open Polynomial
open scoped BigOperators
variable {K : Type*} [Field K] [DecidableEq K]

noncomputable def gridRow90 (I J : Finset K) (p x : ↥I × ↥J) : K :=
  (leftSwap I p.1 p.2).eval (x.1 : K) * (rightSwap J p.1 p.2).eval (x.2 : K)

theorem literal_swap_independent90 (I J : Finset K) (hIJ : Disjoint I J) :
    LinearIndependent K (gridRow90 I J) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro coeff h p
  have hp : gridRow90 I J p p ≠ 0 :=
    (swap_grid I J hIJ p.1.property p.2.property p.1.property p.2.property).2 ⟨rfl,rfl⟩
  have hzero (q : ↥I × ↥J) (hq : q ≠ p) : gridRow90 I J q p = 0 := by
    by_contra hn
    have hh := (swap_grid I J hIJ q.1.property q.2.property p.1.property p.2.property).1 hn
    exact hq ((Prod.ext (Subtype.ext hh.1) (Subtype.ext hh.2)).symm)
  have hz := congrFun h p
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hz
  rw [Finset.sum_eq_single p] at hz
  · exact (mul_eq_zero.mp hz).resolve_right hp
  · intro q _ hq
    rw [hzero q hq,mul_zero]
  · simp

#print axioms literal_swap_independent90
end RectangularH3.SecondReserve90

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Complex.Basic

namespace RectangularH3.FiveCorePoles.Cotangent

open Polynomial

/-- WIDTHFREE_SECOND §3.1, at a literal split-root product: the derivative
of the actual node equations x(ν)y(ν) realizes each right-hand side.
Use strictly lower-degree perturbations, so the leading coefficients of
the chosen split-root polynomials need not change. -/
theorem scalar_node_split_transverse
    {I J : Type*} [Fintype I] [Fintype J]
    (node : I ⊕ J ↪ ℂ) (x y : Polynomial ℂ)
    (hI : ∀ i, x.eval (node (.inl i)) = 0 ∧ y.eval (node (.inl i)) ≠ 0)
    (hJ : ∀ j, y.eval (node (.inr j)) = 0 ∧ x.eval (node (.inr j)) ≠ 0)
    (rhs : I ⊕ J → ℂ) :
    ∃ dx dy : Polynomial ℂ,
      dx.degree < Fintype.card I ∧ dy.degree < Fintype.card J ∧
      ∀ q, dx.eval (node q) * y.eval (node q) +
        x.eval (node q) * dy.eval (node q) = rhs q := by
  classical
  let ni (i : I) := node (.inl i)
  let nj (j : J) := node (.inr j)
  have hi : Set.InjOn ni (Finset.univ : Finset I) :=
    (fun i _ j _ h => Sum.inl.inj (node.injective h))
  have hj : Set.InjOn nj (Finset.univ : Finset J) :=
    (fun i _ j _ h => Sum.inr.inj (node.injective h))
  let a (i : I) := rhs (.inl i) / y.eval (ni i)
  let b (j : J) := rhs (.inr j) / x.eval (nj j)
  let dx := Lagrange.interpolate Finset.univ ni a
  let dy := Lagrange.interpolate Finset.univ nj b
  have hdx (i : I) : dx.eval (ni i) = a i :=
    Lagrange.eval_interpolate_at_node a hi (Finset.mem_univ _)
  have hdy (j : J) : dy.eval (nj j) = b j :=
    Lagrange.eval_interpolate_at_node b hj (Finset.mem_univ _)
  refine ⟨dx,dy,?_,?_,?_⟩
  · simpa [dx] using Lagrange.degree_interpolate_lt a hi
  · simpa [dy] using Lagrange.degree_interpolate_lt b hj
  · rintro (i|j)
    · change dx.eval (ni i) * y.eval (ni i) + x.eval (ni i) * dy.eval (ni i) = _
      rw [hdx,(hI i).1,zero_mul,add_zero]
      exact div_mul_cancel₀ _ (hI i).2
    · change dx.eval (nj j) * y.eval (nj j) + x.eval (nj j) * dy.eval (nj j) = _
      rw [(hJ j).1,mul_zero,zero_add,hdy,mul_comm]
      exact div_mul_cancel₀ _ (hJ j).2

#print axioms scalar_node_split_transverse
end RectangularH3.FiveCorePoles.Cotangent

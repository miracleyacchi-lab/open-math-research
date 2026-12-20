import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

namespace RectangularH3.ThirdG9
open Polynomial

/-- The two original third-vector coordinates are formed at a common
group axis. The normalized row is polynomial, with precisely the earlier
donor's star coefficient as its value at the origin. -/
theorem literal_star_difference {K : Type*} [CommRing K]
    {i j : ℕ} (hij : i < j) (base left right : K) :
    let normalized : K[X] := C left - X^(j-i)*C right
    (C base + X^(i+1)*C left) - (C base + X^(j+1)*C right) =
      X^(i+1)*normalized ∧ normalized.eval 0 = left := by
  dsimp
  have e : i+1+(j-i)=j+1 := by omega
  have hz : j-i ≠ 0 := by omega
  constructor
  · have hx : (X : K[X])^(j+1) = X^(i+1)*X^(j-i) := by
      rw [← pow_add, e]
    rw [hx]
    ring
  · simp [zero_pow hz]

/-- At the same nonzero parameter, the normalized added equation is a
row consequence of the two original tangent evaluations. This also
works for a shared bridge, using the sum of the two target coordinates
as the donor coefficient, without changing the vertex parameter. -/
theorem literal_star_ext_at {K : Type*} [Field K]
    {i j : ℕ} (hij : i < j) {t : K} (ht : t ≠ 0)
    (base left right : K)
    (hleft : base+t^(i+1)*left=0)
    (hright : base+t^(j+1)*right=0) :
    left-t^(j-i)*right=0 := by
  have h := congrArg (Polynomial.eval t) (literal_star_difference hij base left right).1
  simp only [eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C] at h
  rw [hleft,hright,sub_self] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ ht)

#print axioms literal_star_difference
#print axioms literal_star_ext_at
end RectangularH3.ThirdG9

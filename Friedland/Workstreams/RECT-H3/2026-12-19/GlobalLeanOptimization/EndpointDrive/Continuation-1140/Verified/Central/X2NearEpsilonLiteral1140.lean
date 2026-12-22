import X2NearZeroPolynomialRead0945
import X2QuarticActualPredecessors0245

namespace RectangularH3.X2
open Polynomial

variable {I J H : Type*} {d : ℕ}

/-- Literal (71), with only the common epsilon factor removed. At a
linked position the preceding physical end is one slot earlier than
the inserted link. Farther coefficients vanish at the same origin. -/
noncomputable def nearEpsilonNumber1140
    (linked : ℕ → Bool) (x link old2 old3 : ℕ → I → ℂ)
    (τ lam tag : H → ℂ) (j : Fin d) (h : H) (i : I) : ℂ[X] :=
  let s := chainSlope0245 (τ h) (lam h) (tag h)
  chainCubeNum0245 (τ h) (lam h) (tag h) * C (x (j.val+1) i) +
    if linked j.val then
      s^2*C (link j.val i) + s*C (x j.val i) + X*C (old3 j.val i)
    else
      s^2*C (x j.val i) + s*X*C (old2 j.val i) + X*C (old3 j.val i)

noncomputable def nearEpsilonOrdinary1140
    (x : ℕ → I → ℂ) (xEnd : I → ℂ) (τ lam tag : H → ℂ)
    (h : H) (i : I) : ℂ[X] :=
  C (x d i) + chainSlope0245 (τ h) (lam h) (tag h) * C (xEnd i)

noncomputable def nearEpsilonMatrix1140
    (linked : ℕ → Bool) (x link old2 old3 : ℕ → I → ℂ) (xEnd : I → ℂ)
    (τ lam tag : H → ℂ) (z : H → J → ℂ) :
    Matrix (I × J) (H ⊕ (Fin d × H)) ℂ[X] :=
  fun ij => Sum.elim
    (fun h => nearEpsilonOrdinary1140 (d:=d) x xEnd τ lam tag h ij.1 * C (z h ij.2))
    (fun p => nearEpsilonNumber1140 linked x link old2 old3 τ lam tag p.1 p.2 ij.1 *
      C (((τ p.2)^2)⁻¹) * C (z p.2 ij.2))

theorem near_epsilon_number_origin1140
    (linked : ℕ → Bool) (x link old2 old3 : ℕ → I → ℂ)
    (τ lam tag : H → ℂ) (hτ : ∀ h, τ h ≠ 0) (hLam : ∀ h, lam h ≠ 0)
    (j : Fin d) (h : H) (i : I) :
    (nearEpsilonNumber1140 linked x link old2 old3 τ lam tag j h i).eval 0 / τ h ^ 2 =
      -(lam h)⁻¹ * x (j.val+1) i +
        if linked j.val then link j.val i + x j.val i / τ h else x j.val i := by
  have hS : (chainSlope0245 (τ h) (lam h) (tag h)).eval 0 = τ h := by
    simp [chainSlope0245]
  cases hj : linked j.val <;>
    simp [nearEpsilonNumber1140,hj,hS,chain_cube_constant_0245 _ _ _ (hLam h)] <;>
    field_simp [hτ h,hLam h]

/-- The actual normalized polynomial bank at internal epsilon=0 is
the recurrence matrix on the same marked columns, without a new N or z. -/
theorem near_epsilon_matrix_origin1140
    (linked : ℕ → Bool) (x link old2 old3 : ℕ → I → ℂ) (xEnd : I → ℂ)
    (τ lam tag : H → ℂ) (hτ : ∀ h, τ h ≠ 0) (hLam : ∀ h, lam h ≠ 0)
    (z : H → J → ℂ) :
    (nearEpsilonMatrix1140 (d:=d) linked x link old2 old3 xEnd τ lam tag z).map (Polynomial.eval 0) =
      nearZeroOwnerReceiver0945 linked x link xEnd τ lam z := by
  exact near_zero_polynomial_read0945 linked x link xEnd τ lam z
    (nearEpsilonOrdinary1140 (d:=d) x xEnd τ lam tag)
    (nearEpsilonNumber1140 linked x link old2 old3 τ lam tag)
    (by intro h i; simp [nearEpsilonOrdinary1140,chainSlope0245])
    (near_epsilon_number_origin1140 linked x link old2 old3 τ lam tag hτ hLam)

#print axioms near_epsilon_matrix_origin1140
end RectangularH3.X2

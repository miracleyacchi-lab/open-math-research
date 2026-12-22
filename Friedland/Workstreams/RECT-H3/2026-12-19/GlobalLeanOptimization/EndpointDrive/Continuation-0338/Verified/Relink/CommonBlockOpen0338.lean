import ProjectedTangent
import Mathlib.Algebra.MvPolynomial.Funext

namespace RectangularH3.StarBlocks0338
open Matrix MvPolynomial
open scoped BigOperators

/-- A finite family of matrices over the same free polynomial variables
can be made simultaneously surjective, provided each has an actual
surjective evaluation on that same affine parameter space. -/
theorem common_surjective_eval {Z J : Type*} [Fintype J]
    {R C : J → Type*} [∀ j,Fintype (R j)] [∀ j,Fintype (C j)]
    (A : ∀ j, Matrix (R j) (C j) (MvPolynomial Z ℂ))
    (h : ∀ j, ∃ v : Z→ℂ, Function.Surjective ((A j).map (eval v)).mulVec) :
    ∃ v : Z→ℂ, ∀ j, Function.Surjective ((A j).map (eval v)).mulVec := by
  classical
  let : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  choose w hw using h
  choose B hB using fun j => Matrix.mulVec_surjective_iff_exists_right_inverse.mp (hw j)
  let B' (j : J) := (B j).map (MvPolynomial.C : ℂ →+* MvPolynomial Z ℂ)
  let D (j : J) := ((A j)*B' j).det
  have hread (v : Z→ℂ) (j : J) : eval v (D j)=
      (((A j).map (eval v))*B j).det := by
    change eval v (((A j)*B' j).det)=_
    rw [(eval v).map_det]
    change ((A j*B' j).map (eval v)).det=_
    rw [Matrix.map_mul]
    have hBB : (B' j).map (eval v)=B j := by ext i k; simp [B']
    rw [hBB]
  have hD (j : J) : D j≠0 := by
    intro hz
    have hh := hread (w j) j
    rw [hz,map_zero,hB j,Matrix.det_one] at hh
    exact zero_ne_one hh
  have hProd : (∏ j,D j)≠0 := Finset.prod_ne_zero_iff.mpr fun j _=>hD j
  obtain ⟨v,hv⟩ : ∃ v : Z→ℂ, eval v (∏ j,D j)≠0 := by
    by_contra! hh
    exact hProd (MvPolynomial.funext fun u=>(hh u).trans (map_zero _).symm)
  refine ⟨v,fun j => ?_⟩
  have hvD : eval v (D j)≠0 := by
    rw [map_prod] at hv
    exact Finset.prod_ne_zero_iff.mp hv j (Finset.mem_univ _)
  have hinv : Function.Surjective (((A j).map (eval v))*B j).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hread v j ▸ hvD)))
  intro t
  obtain ⟨u,hu⟩ := hinv t
  exact ⟨(B j).mulVec u,(Matrix.mulVec_mulVec _ _ _).trans hu⟩

#print axioms common_surjective_eval
end RectangularH3.StarBlocks0338

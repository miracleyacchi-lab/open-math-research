import ContactOpen
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace RectangularH3.X2
open RectangularH3.Contact Matrix MvPolynomial

/-- One native top projection simultaneously admissible at the finitely
many original physical rank witnesses, **including** the true guard
seed. Each local left inverse is used only to prove its polynomial is
nonzero. The final P is fixed, not a separate coordinate choice at
different H₀/Hall specializations. -/
theorem actual_witness_joint_top1858
    {K T F N : Type*} [Field K] [Infinite K] [Fintype T] [Fintype F] [Fintype N]
    (J : T → (F→K) →ₗ[K] (N→K)) (hJ : ∀ w,Function.Injective (J w)) :
    ∃ P : (N→K) →ₗ[K] (F→K), ∀ w, Function.Bijective (P.comp (J w)) := by
  classical
  let A : Matrix F N (MvPolynomial (F×N) K) := fun i j => X (i,j)
  let W (w : T) : Matrix F F (MvPolynomial (F×N) K) := A * ((J w).toMatrix'.map C)
  let P (x : F×N→K) : (N→K) →ₗ[K] (F→K) := (Matrix.of (fun i j => x (i,j))).mulVecLin
  have he (w : T) (x : F×N→K) :
      ((W w).map (eval x)).mulVecLin = (P x).comp (J w) := by
    change ((A * ((J w).toMatrix'.map C)).map (eval x)).mulVecLin = _
    rw [Matrix.map_mul]
    have eh : ((J w).toMatrix'.map (C : K→+* MvPolynomial (F×N) K)).map (eval x) =
        (J w).toMatrix' := by
      ext i j
      change eval x (C ((J w).toMatrix' i j)) = _
      exact eval_C _
    rw [eh]
    apply LinearMap.ext
    intro z
    change ((A.map (eval x)) * (J w).toMatrix').mulVec z =
      (Matrix.of (fun i j => x (i,j))).mulVec (J w z)
    rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    congr 1
    ext i j
    change eval x (X (i,j)) = x (i,j)
    exact eval_X _
  have hg (w : T) : Generic (fun x => Function.Surjective ((W w).map (eval x)).mulVec) := by
    apply generic_surjective (W w)
    obtain ⟨Q,hQ⟩ := (J w).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (hJ w))
    let x : F×N → K := fun ij => Q.toMatrix' ij.1 ij.2
    refine ⟨x,?_⟩
    change Function.Surjective (((W w).map (eval x)).mulVecLin)
    rw [he]
    have hP : P x = Q := by
      apply LinearMap.ext
      intro z
      exact LinearMap.toMatrix'_mulVec Q z
    rw [hP,hQ]
    exact Function.surjective_id
  obtain ⟨x,hx⟩ := (generic_forall hg).nonempty
  refine ⟨P x,fun w => ?_⟩
  have hs : Function.Surjective ((W w).map (eval x)).mulVecLin := hx w
  rw [he] at hs
  exact ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩

#print axioms actual_witness_joint_top1858
end RectangularH3.X2

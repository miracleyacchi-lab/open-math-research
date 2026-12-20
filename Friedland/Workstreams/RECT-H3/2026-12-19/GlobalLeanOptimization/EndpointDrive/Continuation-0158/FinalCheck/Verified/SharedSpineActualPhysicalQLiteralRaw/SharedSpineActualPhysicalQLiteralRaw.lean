import SharedSpineScalarPhysicalQReference
import SharedSpineRawPairExactDualCoordinate
import Mathlib.Algebra.MvPolynomial.Funext

namespace RectangularH3.SharedSpine.Literal
open Module LinearMap Matrix MvPolynomial

/-- The physical fixed-P Q chart gives a target matrix for the literal
raw pair-normal kernel lemma, with exact old Q evaluation. One fixed
coordinate matrix is shared by all chosen original marks. -/
theorem physical_Q_reference_literal_raw_normal_kernel
    {a b r k : ℕ} {W J q : Type} [AddCommGroup W] [Module ℂ W]
    [Fintype J] [DecidableEq J] [Fintype q] [DecidableEq q]
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (mark : Fin k → Fin r)
    (Φ : Pair a b →ₗ[ℂ] W) (hΦ : Function.Surjective Φ)
    (hR : radialSpan x y = LinearMap.ker Φ)
    (F : Fin k → (q → ℂ) →ₗ[ℂ] Dual ℂ W)
    (hFinj : ∀ i, Function.Injective (F i))
    (hF : ∀ i, LinearMap.range (F i) =
      ((LinearMap.range (pairDLinear (x (mark i)) (y (mark i)))).map Φ).dualAnnihilator)
    (coord : Dual ℂ W ≃ₗ[ℂ] (J → ℂ))
    (Q : MvPolynomial (Fin k × J × q) ℂ)
    (hQ : eval (fun ijl => coord (F ijl.1 (Pi.single ijl.2.2 1)) ijl.2.1) Q ≠ 0) :
    ∃ (C : Matrix J (Fin a × Fin b) ℂ)
      (Frame : Fin k → Matrix (Fin a × Fin b) q ℂ),
      (∀ i, Function.Injective (Frame i).mulVec) ∧
      (∀ i, LinearMap.range (Frame i).mulVecLin =
        LinearMap.ker (rawPairNormalConstraint x y (mark i)).mulVecLin) ∧
      (∀ i j l, (C * Frame i) j l = coord (F i (Pi.single l 1)) j) ∧
      eval (fun ijl => (C * Frame ijl.1) ijl.2.1 ijl.2.2) Q ≠ 0 := by
  classical
  let e := rawPairDualCoordinate (K := ℂ) (a := a) (b := b)
  obtain ⟨C₀,-,hRange,hRead⟩ := scalar_physical_Q_reference_raw_frame Φ hΦ (radialSpan x y) hR
    (fun i => LinearMap.range (pairDLinear (x (mark i)) (y (mark i)))) F hF coord
  let D := C₀.comp e.symm.toLinearMap
  let G (i : Fin k) := e.toLinearMap.comp (Φ.dualMap.comp (F i))
  let C := D.toMatrix'
  let A (i : Fin k) := (G i).toMatrix'
  have hA (i : Fin k) : (A i).mulVecLin = G i := Matrix.toLin'_toMatrix' (G i)
  have hC : C.mulVecLin = D := Matrix.toLin'_toMatrix' D
  have hEntry (i : Fin k) (j : J) (l : q) : (C * A i) j l = coord (F i (Pi.single l 1)) j := by
    have hmat : C * A i = (D.comp (G i)).toMatrix' := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul]
      simp only [C,A,Matrix.toLin'_toMatrix']
    rw [hmat,LinearMap.toMatrix'_apply]
    change C₀ (e.symm (e (Φ.dualMap (F i (Pi.single l 1))))) j = _
    rw [e.symm_apply_apply,hRead]
  refine ⟨C,A,?_,?_,hEntry,?_⟩
  · intro i
    change Function.Injective (A i).mulVecLin
    rw [hA]
    exact e.injective.comp ((LinearMap.dualMap_injective_of_surjective hΦ).comp (hFinj i))
  · intro i
    rw [hA,rawPairNormalConstraint_exact_dual_coordinates]
    change LinearMap.range (e.toLinearMap.comp (Φ.dualMap.comp (F i))) = _
    rw [LinearMap.range_comp,hRange i]
  · simpa only [hEntry] using hQ

#print axioms physical_Q_reference_literal_raw_normal_kernel
end RectangularH3.SharedSpine.Literal

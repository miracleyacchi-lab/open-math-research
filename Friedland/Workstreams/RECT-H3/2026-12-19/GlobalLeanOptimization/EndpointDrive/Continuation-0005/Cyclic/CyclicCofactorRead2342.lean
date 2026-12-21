import CyclicPhysicalRaw2342
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace RectangularH3.G29OneTarget
open MvPolynomial Matrix

theorem map_cofactor_own2342 {R S E I J : Type*} [CommRing R] [CommRing S]
    [Fintype E] [Fintype I] [Fintype J] [DecidableEq E] [DecidableEq I]
    (f : R →+* S) (A : Matrix (E⊕I) (E⊕I) R) (B : Matrix (E⊕I) J R) (w : J→R)
    (j : I ⊕ J) :
    f (cofactorOwn2320 A B w j) = cofactorOwn2320 (A.map f) (B.map f) (f ∘ w) j := by
  rcases j with j|j
  · simp only [cofactorOwn2320, Sum.elim_inl, Function.comp_apply, cofactorPivot2320,
      Pi.neg_apply, map_neg, RingHom.map_mulVec]
    rw [show A.adjugate.map f = (A.map f).adjugate from f.map_adjugate A]
    rw [show f ∘ B.mulVec w = (B.map f).mulVec (f ∘ w) from funext (f.map_mulVec B w)]
  · simp only [cofactorOwn2320, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
      map_mul, RingHom.map_det, Function.comp_apply]
    rfl

theorem native_weight_eval2342 (t : RawCyclic2342 → ℂ) (i : Fin 25)
    (w : JIdx2320 i) (j : Fin (M i.val)) :
    eval t (nativeWeight2320 (fun p l => MvPolynomial.X (yi2342 p l)) i (Pi.single w 1) j) =
      nativeWeight2320 (fun p l => t (yi2342 p l)) i (Pi.single w 1) j := by
  let Xr : Fin 608 → Fin 47 → MvPolynomial RawCyclic2342 ℂ := fun p l => MvPolynomial.X (yi2342 p l)
  let Y : Fin 608 → Fin 47 → ℂ := fun p l => t (yi2342 p l)
  have hA : (nativePivot2320 Xr i).map (eval t) = nativePivot2320 Y i := by
    ext a b
    rcases b with b|b <;> simp [nativePivot2320, pivotBank2320, ynMatrix2320, yiPivotMatrix2320,
      Matrix.fromCols, Xr, Y]
  have hB : (yiFreeMatrix2320 Xr i).map (eval t) = yiFreeMatrix2320 Y i := by
    ext a b
    simp [yiFreeMatrix2320, Xr, Y]
  have hw : (eval t) ∘ (Pi.single w 1 : JIdx2320 i → MvPolynomial RawCyclic2342 ℂ) = Pi.single w 1 := by
    funext s
    by_cases h : s = w <;> simp [h]
  change eval t (cofactorOwn2320 (nativePivot2320 Xr i) (yiFreeMatrix2320 Xr i) (Pi.single w 1)
      ((ownSplit2320 i).symm j)) = _
  rw [map_cofactor_own2342, hA, hB, hw]
  rfl

theorem native_pivot_det_ne2342 (t : RawYZ2320 → ℂ) (ht : G29RawFrame2320 t) (i : Fin 25) :
    (nativePivot2320 (fun p l => t (rawYIndex2320 p l)) i).det ≠ 0 := by
  have h := Matrix.mulVec_injective_iff_isUnit.mp (native_pivot_injective2320 t ht i)
  exact ((Matrix.isUnit_iff_isUnit_det _).mp h).ne_zero

#print axioms native_weight_eval2342
#print axioms native_pivot_det_ne2342
end RectangularH3.G29OneTarget

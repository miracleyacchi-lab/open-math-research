import FBSameMarkedCommonV5_2039
import FBSameMarkedActualMatrixV3_2039

/- Actual SAME local augmentation at one common affine factor tuple.
   All coefficients belong to the same actual labels. No rank tests. -/
namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
noncomputable section
variable {a n d:Nat}

theorem smActualSame_onto (L:SameMarkedLayout a n d):
    ∃z:SMVar a n d→ℂ,
      Function.Surjective (augmentMatrix (smActualFree L z) (smActualRadial L z)
        (smGroupCorr (smSeat L) (smActualVel L z))).mulVec:=by
  classical
  obtain ⟨z,free,each⟩:=smCommonActual L
  refine ⟨z,?_⟩
  rw [smActualFree_normal]
  apply smGroup_ambient_surj _ _ _ _ _ free
  intro g
  rw [←smActualTarget_read]
  exact each g

#print axioms smActualSame_onto
end
end RectangularH3.FBOriginalV24

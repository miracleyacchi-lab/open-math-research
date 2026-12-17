import ProjectiveQuotientTransport142
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! The explicit normalized chart reads the quotient of the very same
actual pair space: its kernel is precisely the actual radial span and its
readout is onto. The normalizer is an invertible physical pair change. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module
open scoped Kronecker
noncomputable section
variable {K I A B C W T : Type*} [Field K]
  [Fintype I] [Fintype A] [Fintype B] [Fintype W]
  [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq W]

def normalizedPairChange142 (F : NormalizedFrameData142 K I A B W T)
    (s : MarkedState141 K I A B C) : Matrix (A × B) (A × B) K :=
  (F.refA*(normalizerA142 F s).adjugate) ⊗ₖ
    (F.refB*(normalizerB142 F s).adjugate)

omit [Fintype I] [Fintype W] [DecidableEq I] [DecidableEq W] in
theorem normalizedPairChange_det142 (F : NormalizedFrameData142 K I A B W T)
    (s : MarkedState141 K I A B C) (hA : F.refA.det≠0) (hB : F.refB.det≠0)
    (h : normalizedRecordChart142 F s) :
    (normalizedPairChange142 F s).det≠0 := by
  have hh : normalizerDen142 F s*(rawNormalizedQuotientFrame142 F s).det≠0 := h
  have hh' := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hh).1)
  rw [normalizedPairChange142,Matrix.det_kronecker,Matrix.det_mul,Matrix.det_mul,
    Matrix.det_adjugate,Matrix.det_adjugate]
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hA (pow_ne_zero _ hh'.1)))
    (pow_ne_zero _ (mul_ne_zero hB (pow_ne_zero _ hh'.2)))

omit [Fintype I] [Fintype W] [DecidableEq I] [DecidableEq W] in
theorem normalizedFrame_radial_columns142 (F : NormalizedFrameData142 K I A B W T)
    (s : MarkedState141 K I A B C) :
    (rawNormalizedQuotientFrame142 F s).submatrix _root_.id (fun i => F.index (.inl i)) =
      normalizedPairChange142 F s * radialReadout141 s := by
  classical
  ext ⟨a,b⟩ i
  simp only [Matrix.submatrix_apply,id_eq,rawNormalizedQuotientFrame142,Matrix.of_apply,
    Equiv.symm_apply_apply,normalizedXNum142,normalizedYNum142,normalizedPairChange142,
    radialReadout141,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.mulVec,dotProduct,
    Matrix.kronecker_apply]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

def actualNormalizedQuotient142 (F : NormalizedFrameData142 K I A B W T)
    (s : MarkedState141 K I A B C) : Matrix W (A × B) K :=
  transportedQuotient142 F.index (rawNormalizedQuotientFrame142 F s) (normalizedPairChange142 F s)

omit [DecidableEq I] [DecidableEq W] in
theorem actual_normalized_quotient_exact142
    (F : NormalizedFrameData142 K I A B W T) (s : MarkedState141 K I A B C)
    (hA : F.refA.det≠0) (hB : F.refB.det≠0) (h : normalizedRecordChart142 F s) :
    Function.Surjective (actualNormalizedQuotient142 F s).mulVec ∧
      LinearMap.ker (actualNormalizedQuotient142 F s).mulVecLin=actualRadialSpan139 s.x s.y := by
  classical
  have hh : normalizerDen142 F s*(rawNormalizedQuotientFrame142 F s).det≠0 := h
  have hF : IsUnit (rawNormalizedQuotientFrame142 F s).det :=
    isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp hh).2
  have hN : IsUnit (normalizedPairChange142 F s).det :=
    isUnit_iff_ne_zero.mpr (normalizedPairChange_det142 F s hA hB h)
  exact ⟨transported_quotient_surjective142 F.index _ _ hF hN,
    (transported_quotient_exact142 F.index _ _ _ hF hN
      (normalizedFrame_radial_columns142 F s)).trans (by
        have hR : (radialReadout141 s).mulVecLin=radialLinear140 s.x s.y := rfl
        rw [hR,radial_linear_range140])⟩

#print axioms actual_normalized_quotient_exact142
end
end RectangularH3.Projective

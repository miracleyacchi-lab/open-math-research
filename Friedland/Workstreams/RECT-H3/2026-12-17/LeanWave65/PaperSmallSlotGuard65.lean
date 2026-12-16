import PaperSmallSlotBasis65
import PaperGuardProduct65
open scoped Polynomial BigOperators
namespace RectangularH3.Paper.SmallSeam
open RectangularH3.PaperArc65

theorem basisDet_eval (w : Moves) (t : ℂ) :
    (arcBasis w).det.eval t = (liveBasis (t • w)).det :=
  (eval_det (arcBasis w) t).symm.trans
    (congrArg (fun M : Matrix JS JS ℂ => M.det) (arcBasis_eval w t))

theorem basisDet_origin (w : Moves) : (arcBasis w).det.eval 0 ≠ 0 := by
  calc
    (arcBasis w).det.eval (0 : ℂ) = (liveBasis (0 • w)).det := basisDet_eval w 0
    _ = seedMat.det := congrArg (fun M : Matrix JS JS ℂ => M.det)
      ((congrArg liveBasis (zero_smul ℂ w)).trans liveBasis_origin)
    _ ≠ 0 := seed_basis_nonzero

noncomputable def normalGuard (w : Moves) : ℂ[X] :=
  normalProduct (arcBasis w).det (coeffGuard w)

theorem normalGuard_origin (w : Moves) : (normalGuard w).eval 0=1 :=
  normalProduct_origin (basisDet_origin w) (coeffGuard_origin w)

def SlotGood (v : Moves) : Prop :=
  (liveBasis v).det≠0 ∧ ∀ (j : Fin 20) (i : Fin 6), alphaCoeff (liveX v j) i≠0
theorem normalGuard_good (w : Moves) {t : ℂ} (h : (normalGuard w).eval t≠0) :
    SlotGood (t • w) := by
  have hh := normalProduct_factors (p := (arcBasis w).det) (q := coeffGuard w) h
  have hdet : (liveBasis (t • w)).det ≠ 0 := (basisDet_eval w t) ▸ hh.1
  have hc := hh.2
  rw [coeffGuard_eval] at hc
  refine ⟨hdet,fun j i => ?_⟩
  exact (Finset.prod_ne_zero_iff.mp
    (Finset.prod_ne_zero_iff.mp hc j (Finset.mem_univ _))) i (Finset.mem_univ _)

#print axioms normalGuard_origin
#print axioms normalGuard_good
end RectangularH3.Paper.SmallSeam

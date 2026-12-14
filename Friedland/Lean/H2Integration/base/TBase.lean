import SReplay
-- ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionRestrictedCrossCertificates
section




/-! Only the seven ordinary cross profiles used by the singleton
square layout. Small explicit factor tuples and fraction-free pivot
traces replace the old dense inverse certificates.
The underlying matrix and FullBasis conclusion are unchanged. -/
namespace ResearchVerification.Friedland.SquareH2.RestrictedCrossCertificates

open Matrix SatelliteCrossCertificates
open scoped BigOperators

def columnEquiv (b c r s e : ℕ)
    (hc : r*c+(s*b+e*3)=3*(b*c)) :
    Col b c r s e ≃ Fin (3*(b*c)) :=
  (colCode b c r s e).trans (finCongr hc)

def square {b c r s e : ℕ} (d : Data b c r s e)
    (hc : r*c+(s*b+e*3)=3*(b*c)) :
    Matrix (Fin (3*(b*c))) (Fin (3*(b*c))) ℤ :=
  (matrix d).submatrix (rowCode b c).symm
    (columnEquiv b c r s e hc).symm

/-- Actual square replay gives the original FullBasis proposition,
with no stored inverse or additional geometric assumption. -/
theorem full_of_trace {b c r s e : ℕ} (d : Data b c r s e)
    (hc : r*c+(s*b+e*3)=3*(b*c))
    (tr : List (SparseReplay1009.Pivot (3*(b*c))))
    (h : SparseReplay1009.check
      (SparseReplay1009.ofMatrix (square d hc)) tr=true) :
    FullBasis d := by
  classical
  have hu := SparseReplay1009.complex_unit (square d hc) tr h
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr hu
  let re := rowCode b c
  let ce := columnEquiv b c r s e hc
  let M := (matrix d).map (Int.castRingHom ℂ)
  have hS : Function.Surjective M.mulVec := by
    intro T
    obtain ⟨w,hw⟩ := hs (T ∘ re.symm)
    refine ⟨fun j => w (ce j),?_⟩
    funext i
    have H := congrFun hw (re i)
    change (∑ j : Fin (3*(b*c)),
      (matrix d (re.symm (re i)) (ce.symm j) : ℂ)*w j)=T (re.symm (re i)) at H
    simp only [Equiv.symm_apply_apply] at H
    change (∑ j : Col b c r s e,(matrix d i j : ℂ)*w (ce j))=T i
    rw [← ce.symm.sum_comp (fun j => (matrix d i j : ℂ)*w (ce j))]
    simpa only [Equiv.apply_symm_apply] using H
  have hd : Module.finrank ℂ (Col b c r s e → ℂ)=
      Module.finrank ℂ (Row b c → ℂ) := by
    simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_sum,
      Fintype.card_prod,Fintype.card_fin]
    exact hc
  have hi : Function.Injective M.mulVec :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
      (f:=M.mulVecLin)).mpr hS
  exact ⟨hS,Matrix.mulVec_injective_iff.mp hi⟩

end ResearchVerification.Friedland.SquareH2.RestrictedCrossCertificates
end

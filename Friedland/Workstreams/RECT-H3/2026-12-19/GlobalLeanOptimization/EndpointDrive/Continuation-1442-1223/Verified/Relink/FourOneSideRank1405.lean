import FourEpsilonRank1405
import FourOrdinaryPaperBasis1405
import FourPaperMarkedFrame1405
namespace RectangularH3.Four.V24
open Matrix MvPolynomial
open scoped BigOperators Matrix
noncomputable section

/-- Construct the actual Y and all D marked kernel weights at the chosen
common t values, then use only the initial e rows for the ordinary
coefficient assignment. The original free quotient P succeeds on the
literal completed difference tests; the ideal tests are the only rank
premise, supplied by the accepted interval construction. -/
theorem paper_one_side_free_quotient1405 {e D m k l:ℕ} (hD:0<D)
    (W:Fin D→ℕ) (hm:e+(∑ i,W i)+D=m) (hmax:∀j,W j≤W ⟨0,hD⟩)
    (t:Fin m→ℂ) (ζ:Fin m→Fin l→ℂ) (ht:Function.Injective t) (ht0:∀i,t i≠0)
    (V₀:Fin 2→Fin e→Fin k→ℂ) (V:∀j:Fin D,Fin (W j)→Fin k→ℂ)
    (hIdeal:Function.Injective (paperDesiredTests1405 t ζ V₀ V).mulVec) :
    ∃ (Y:Matrix (PaperRows1405 e D W) (Fin m) ℂ) (w:Fin D→Fin m→ℂ)
      (P:Matrix (Fin k) (Fin 2×PaperRows1405 e D W) ℂ),
      Function.Surjective Y.mulVec ∧
      (∀j,Y.mulVec (w j)=0) ∧
      Function.Injective (paperRawQuotientTests1405 t ζ Y w (W ⟨0,hD⟩+1) P).mulVec := by
  classical
  obtain ⟨Y,w,hY,hYread,hw,hDiv⟩:=paper_marked_frame1405 W hm t ht
  obtain ⟨hInit,hLater,hSelf⟩:=paper_marked_shape_core1405 hD W hmax t (markedMoment1405 t Y w) hDiv
  choose C₀ hC using fun h:Fin 2=>paperP_initial_vector_combo1405 t (show e≤m by omega) (V₀ h)
  have hOrd (h:Fin 2) (i:Fin m) (r:Fin k) :
      (∑ s:Fin e,C₀ h s r*Y (.inl s) i)=∑s:Fin e,t i^s.val*V₀ h s r := by
    simpa only [hYread,paperRowNat1405] using hC h i r
  obtain ⟨P,hP⟩:=paper_quotient_rank1405 t ζ ht0 Y w C₀ V₀ V hOrd hInit hLater hSelf hIdeal
  exact ⟨Y,w,P,hY,hw,hP⟩

#print axioms paper_one_side_free_quotient1405
end
end RectangularH3.Four.V24

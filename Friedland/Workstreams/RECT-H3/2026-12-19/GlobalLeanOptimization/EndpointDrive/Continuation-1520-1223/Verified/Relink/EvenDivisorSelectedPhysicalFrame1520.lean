import EvenDivisorSelectedMarkedRank1520
import FourOrdinaryPaperBasis1405
import FourPaperMarkedFrame1405
namespace RectangularH3.Four.V24
open Matrix MvPolynomial RectangularH3.EvenDivisor
open scoped BigOperators Matrix
noncomputable section

/-- Partial receiving side of §6.159: use the same actual Y and all D
kernel weights. Retain the full frame/moments (including reserved marks).
Only the selected independent rows of the desired interpolation are
required to be onto. -/
theorem paper_selected_frame_surj1520 {e D m k l:ℕ} {J:Type*} [Fintype J] (hD:0<D)
    (W:Fin D→ℕ) (hm:e+(∑ i,W i)+D=m) (hmax:∀j,W j≤W ⟨0,hD⟩)
    (sel:J↪PaperTestRows1405 D m)
    (t:Fin m→ℂ) (ζ:Fin m→Fin l→ℂ) (ht:Function.Injective t) (ht0:∀i,t i≠0)
    (V₀:Fin 2→Fin e→Fin k→ℂ) (V:∀j:Fin D,Fin (W j)→Fin k→ℂ)
    (hIdeal:Function.Surjective ((paperDesiredTests1405 t ζ V₀ V).submatrix sel id).mulVec) :
    ∃ (Y:Matrix (PaperRows1405 e D W) (Fin m) ℂ) (w:Fin D→Fin m→ℂ)
      (P:Matrix (Fin k) (Fin 2×PaperRows1405 e D W) ℂ),
      Function.Surjective Y.mulVec ∧
      (∀x i,Y x i=paperP1302 t (paperRowNat1405 W x) (t i)) ∧
      (∀ j,Y.mulVec (w j)=0) ∧
      (∀ j i x u,u-1≤paperMarkNat1405 e W j →
        markedMoment1405 t Y w u j i x =
          if paperRowNat1405 W x≤paperMarkNat1405 e W j ∧
            paperMarkNat1405 e W j-paperRowNat1405 W x<u
          then t i^(u-1-(paperMarkNat1405 e W j-paperRowNat1405 W x)) else 0) ∧
      Function.Surjective ((paperRawQuotientTests1405 t ζ Y w (W ⟨0,hD⟩+1) P).submatrix sel id).mulVec := by
  classical
  obtain ⟨Y,w,hY,hYread,hw,hDiv⟩:=paper_marked_frame1405 W hm t ht
  obtain ⟨hInit,hLater,hSelf⟩:=paper_marked_shape_core1405 hD W hmax t (markedMoment1405 t Y w) hDiv
  choose C₀ hC using fun h:Fin 2=>paperP_initial_vector_combo1405 t (show e≤m by omega) (V₀ h)
  have hOrd (h:Fin 2) (i:Fin m) (r:Fin k) :
      (∑ s:Fin e,C₀ h s r*Y (.inl s) i)=∑s:Fin e,t i^s.val*V₀ h s r := by
    simpa only [hYread,paperRowNat1405] using hC h i r
  obtain ⟨P,hP⟩:=paper_selected_quotient_surj1520 sel t ζ ht0 Y w C₀ V₀ V hOrd hInit hLater hSelf hIdeal
  exact ⟨Y,w,P,hY,hYread,hw,hDiv,hP⟩

#print axioms paper_selected_frame_surj1520
end
end RectangularH3.Four.V24

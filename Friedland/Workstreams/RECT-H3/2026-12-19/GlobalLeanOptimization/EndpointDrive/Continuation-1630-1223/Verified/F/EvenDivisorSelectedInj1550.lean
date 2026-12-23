import FourEpsilonRank1405
namespace RectangularH3.Four.V24
open Matrix MvPolynomial
open scoped BigOperators Matrix
noncomputable section
theorem paper_selected_quotient_inj1550 {e D m k l U:ℕ} {J:Type*} [Fintype J] {W:Fin D→ℕ}
    (sel:J↪PaperTestRows1405 D m)
    (t:Fin m→ℂ) (ζ:Fin m→Fin l→ℂ) (ht0:∀i,t i≠0)
    (Y:Matrix (PaperRows1405 e D W) (Fin m) ℂ) (w:Fin D→Fin m→ℂ)
    (C₀ V₀:Fin 2→Fin e→Fin k→ℂ) (V:∀j:Fin D,Fin (W j)→Fin k→ℂ)
    (hOrd:∀h i r,(∑ s:Fin e,C₀ h s r*Y (.inl s) i)=∑s:Fin e,t i^s.val*V₀ h s r)
    (hInit:∀j i (s:Fin e),markedMoment1405 t Y w (U+1) j i (.inl s)=0)
    (hLater:∀j i h (s:Fin (W h)),j<h→markedMoment1405 t Y w (U+1) j i (.inr ⟨h,s⟩)=0)
    (hSelf:∀j i (s:Fin (W j)),markedMoment1405 t Y w (U+1) j i (.inr ⟨j,s⟩)=t i^(U-W j)*t i^s.val)
    (hIdeal:Function.Injective ((paperDesiredTests1405 t ζ V₀ V).submatrix sel id).mulVec) :
    ∃ P:Matrix (Fin k) (Fin 2×PaperRows1405 e D W) ℂ,
      Function.Injective ((paperRawQuotientTests1405 t ζ Y w (U+1) P).submatrix sel id).mulVec := by
  classical
  let T:=(paperNormalizedTests1405 t ζ Y w (U+1) C₀ V).submatrix sel id
  have hZero : Function.Injective (T.map (eval (fun _:Unit=>0))).mulVec := by
    intro X₁ X₂ hEq
    apply hIdeal
    funext row
    have hh:=congrFun hEq row
    change (∑ r,((paperNormalizedTests1405 t ζ Y w (U+1) C₀ V).map (eval (fun _:Unit=>0))) (sel row) r*X₁ r)=∑r,((paperNormalizedTests1405 t ζ Y w (U+1) C₀ V).map (eval (fun _:Unit=>0))) (sel row) r*X₂ r at hh
    simp_rw [paper_normalized_origin1405 t ζ Y w C₀ V₀ V hOrd hSelf] at hh
    simp only [mul_assoc,←Finset.mul_sum] at hh
    have hn : (match (sel row).1 with | .inl _=>1 | .inr j=>t (sel row).2^(U-W j))≠0 := by
      rcases hr:sel row with ⟨h|j,i⟩
      · exact one_ne_zero
      · exact pow_ne_zero (U-W j) (ht0 i)
    exact mul_left_cancel₀ hn hh
  have hGen:=Contact.generic_injective T ⟨fun _=>0,hZero⟩
  have hNon : Contact.Generic (fun x:Unit→ℂ=>x ()≠0) :=
    ⟨X (),X_ne_zero (),fun x hx=>by simpa using hx⟩
  obtain ⟨x,hInj,hne⟩:=(hGen.and hNon).nonempty
  refine ⟨paperPhysicalP1405 C₀ V (x ()),?_⟩
  intro X₁ X₂ hEq
  apply hInj
  funext row
  have hh:=congrFun hEq row
  change (∑ r,paperRawQuotientTests1405 t ζ Y w (U+1) (paperPhysicalP1405 C₀ V (x ())) (sel row) r*X₁ r)=
    ∑r,paperRawQuotientTests1405 t ζ Y w (U+1) (paperPhysicalP1405 C₀ V (x ())) (sel row) r*X₂ r at hh
  simp_rw [paper_eps_readback1405 t ζ Y w (U+1) C₀ V hInit hLater (x ())] at hh
  simp only [mul_assoc,←Finset.mul_sum] at hh
  have hx : (fun _:Unit=>x ())=x := by funext u;cases u;rfl
  rw [hx] at hh
  have hn : paperRowScale1405 (x ()) (sel row)≠0 := by
    rcases hr:sel row with ⟨h|j,i⟩
    · exact one_ne_zero
    · exact pow_ne_zero (D-j.val) hne
  exact mul_left_cancel₀ hn hh

#print axioms paper_selected_quotient_inj1550
end
end RectangularH3.Four.V24

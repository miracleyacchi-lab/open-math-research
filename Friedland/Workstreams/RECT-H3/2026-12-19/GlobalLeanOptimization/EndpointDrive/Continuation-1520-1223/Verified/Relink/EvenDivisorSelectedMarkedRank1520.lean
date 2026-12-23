import FourEpsilonRank1405
namespace RectangularH3.Four.V24
open Matrix MvPolynomial
open scoped BigOperators Matrix
noncomputable section

/-- The exact row-selected version of the accepted epsilon readback.
For the half-divisor branch only the two ordinary rows and the
unconsumed marked rows are used; previously reserved marked rows
are not counted again. A full row rank in the ideal physical
interpolation is carried to a full row rank at one nonzero epsilon. -/
theorem paper_selected_quotient_surj1520 {e D m k l U:ℕ} {J:Type*} [Fintype J] {W:Fin D→ℕ}
    (sel:J↪PaperTestRows1405 D m)
    (t:Fin m→ℂ) (ζ:Fin m→Fin l→ℂ) (ht0:∀i,t i≠0)
    (Y:Matrix (PaperRows1405 e D W) (Fin m) ℂ) (w:Fin D→Fin m→ℂ)
    (C₀ V₀:Fin 2→Fin e→Fin k→ℂ) (V:∀j:Fin D,Fin (W j)→Fin k→ℂ)
    (hOrd:∀h i r,(∑ s:Fin e,C₀ h s r*Y (.inl s) i)=∑s:Fin e,t i^s.val*V₀ h s r)
    (hInit:∀j i (s:Fin e),markedMoment1405 t Y w (U+1) j i (.inl s)=0)
    (hLater:∀j i h (s:Fin (W h)),j<h→markedMoment1405 t Y w (U+1) j i (.inr ⟨h,s⟩)=0)
    (hSelf:∀j i (s:Fin (W j)),markedMoment1405 t Y w (U+1) j i (.inr ⟨j,s⟩)=t i^(U-W j)*t i^s.val)
    (hIdeal:Function.Surjective ((paperDesiredTests1405 t ζ V₀ V).submatrix sel id).mulVec) :
    ∃ P:Matrix (Fin k) (Fin 2×PaperRows1405 e D W) ℂ,
      Function.Surjective ((paperRawQuotientTests1405 t ζ Y w (U+1) P).submatrix sel id).mulVec := by
  classical
  let T := (paperNormalizedTests1405 t ζ Y w (U+1) C₀ V).submatrix sel id
  let a (j:J):ℂ := match (sel j).1 with | .inl _=>1 | .inr h=>t (sel j).2^(U-W h)
  have ha (j:J):a j≠0 := by
    rcases h:sel j with ⟨u|v,i⟩
    · simp [a,h]
    · simpa [a,h] using pow_ne_zero (U-W v) (ht0 i)
  have hZero : Function.Surjective (T.map (eval (fun _:Unit=>0))).mulVec := by
    intro y
    obtain ⟨X,hX⟩:=hIdeal (fun j=>y j/a j)
    refine ⟨X,?_⟩
    funext j
    have hj:=congrFun hX j
    change (∑ u,paperDesiredTests1405 t ζ V₀ V (sel j) u*X u)=y j/a j at hj
    change (∑ u,eval (fun _:Unit=>0) (paperNormalizedTests1405 t ζ Y w (U+1) C₀ V (sel j) u)*X u)=y j
    have hentry (u:Fin k×Fin l) :
        eval (fun _:Unit=>0) (paperNormalizedTests1405 t ζ Y w (U+1) C₀ V (sel j) u) =
          a j*paperDesiredTests1405 t ζ V₀ V (sel j) u :=
      paper_normalized_origin1405 t ζ Y w C₀ V₀ V hOrd hSelf (sel j) u
    simp_rw [hentry,mul_assoc,←Finset.mul_sum]
    rw [hj]
    field_simp [ha j]
  have hGen:=Contact.generic_surjective T ⟨fun _=>0,hZero⟩
  have hNon : Contact.Generic (fun x:Unit→ℂ=>x ()≠0) :=
    ⟨X (),X_ne_zero (),fun x hx=>by rw [eval_X] at hx;exact hx⟩
  obtain ⟨x,hS,hne⟩:=(hGen.and hNon).nonempty
  refine ⟨paperPhysicalP1405 C₀ V (x ()),?_⟩
  intro y
  obtain ⟨v,hv⟩:=hS (fun j=>y j / paperRowScale1405 (x ()) (sel j))
  refine ⟨v,?_⟩
  funext j
  have hj:=congrFun hv j
  have hx:(fun _:Unit=>x ())=x:=by funext u;cases u;rfl
  change (∑ u,eval x (paperNormalizedTests1405 t ζ Y w (U+1) C₀ V (sel j) u)*v u)=_ at hj
  change (∑ u,paperRawQuotientTests1405 t ζ Y w (U+1) (paperPhysicalP1405 C₀ V (x ())) (sel j) u*v u)=_
  simp_rw [paper_eps_readback1405 t ζ Y w (U+1) C₀ V hInit hLater (x ()),hx,mul_assoc,←Finset.mul_sum]
  change paperRowScale1405 (x ()) (sel j) * (∑ u,eval x (paperNormalizedTests1405 t ζ Y w (U+1) C₀ V (sel j) u)*v u)=y j
  rw [hj]
  have hn:paperRowScale1405 (x ()) (sel j)≠0 := by
    rcases h:sel j with ⟨a|b,i⟩
    · simp [paperRowScale1405]
    · simpa [paperRowScale1405,h] using pow_ne_zero (D-b.val) hne
  field_simp [hn]

#print axioms paper_selected_quotient_surj1520
end
end RectangularH3.Four.V24

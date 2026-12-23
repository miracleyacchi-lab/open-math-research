import FourEpsilonReadback1405
namespace RectangularH3.Four.V24
open Matrix MvPolynomial
open scoped BigOperators Matrix
noncomputable section

/-- The exact polynomial tests targeted by §6.14, padded only in the
initial e ordinary rows. -/
def paperDesiredTests1405 {e D m k l:ℕ} {W:Fin D→ℕ}
    (t:Fin m→ℂ) (ζ:Fin m→Fin l→ℂ)
    (V₀:Fin 2→Fin e→Fin k→ℂ) (V:∀j:Fin D,Fin (W j)→Fin k→ℂ) :
    Matrix (PaperTestRows1405 D m) (Fin k×Fin l) ℂ :=
  fun row rx=>(match row.1 with
    | .inl h=>∑s:Fin e,t row.2^s.val*V₀ h s rx.1
    | .inr j=>∑s:Fin (W j),t row.2^s.val*V j s rx.1)*ζ row.2 rx.2

/-- The original ε=0 specialization equals the actual desired tests,
up to the nonzero t_i factor in a marked row. -/
theorem paper_normalized_origin1405 {e D m k l U:ℕ} {W:Fin D→ℕ}
    (t:Fin m→ℂ) (ζ:Fin m→Fin l→ℂ) (Y:Matrix (PaperRows1405 e D W) (Fin m) ℂ)
    (w:Fin D→Fin m→ℂ)
    (C₀ V₀:Fin 2→Fin e→Fin k→ℂ) (V:∀j:Fin D,Fin (W j)→Fin k→ℂ)
    (hOrd:∀h i r,(∑ s:Fin e,C₀ h s r*Y (.inl s) i)=∑s:Fin e,t i^s.val*V₀ h s r)
    (hSelf:∀j i (s:Fin (W j)),markedMoment1405 t Y w (U+1) j i (.inr ⟨j,s⟩)=t i^(U-W j)*t i^s.val)
    (row:PaperTestRows1405 D m) (rx:Fin k×Fin l) :
    ((paperNormalizedTests1405 t ζ Y w (U+1) C₀ V).map (eval (fun _:Unit=>0))) row rx =
      (match row.1 with | .inl _=>1 | .inr j=>t row.2^(U-W j))*paperDesiredTests1405 t ζ V₀ V row rx := by
  classical
  rcases row with ⟨h|j,i⟩
  · simp only [paperNormalizedTests1405,paperDesiredTests1405,Matrix.map_apply,
      map_mul,map_add,eval_C,one_mul,hOrd]
    have hz : eval (fun _:Unit=> (0:ℂ)) (if h=0 then
        ∑ j:Fin D,∑ s:Fin (W j),X ()^(D-j.val)*(C (V j s rx.1)*C (Y (.inr ⟨j,s⟩) i)) else 0)=0 := by
      by_cases hh:h=0
      · rw [if_pos hh,map_sum]
        apply Finset.sum_eq_zero
        intro j _
        rw [map_sum]
        apply Finset.sum_eq_zero
        intro s _
        rw [map_mul,map_pow,eval_X,zero_pow (by have:=j.isLt;omega : D-j.val≠0),zero_mul]
      · rw [if_neg hh,map_zero]
    rw [hz,add_zero]
  · simp only [paperNormalizedTests1405,paperDesiredTests1405,Matrix.map_apply,map_mul,eval_C,map_sum]
    have hj : (∑ h:Fin D, eval (fun _:Unit=> (0:ℂ)) (if h≤j then
       ∑ s:Fin (W h),X ()^(j.val-h.val)*(C (V h s rx.1)*C (markedMoment1405 t Y w (U+1) j i (.inr ⟨h,s⟩))) else 0))=
       ∑ s:Fin (W j),V j s rx.1*markedMoment1405 t Y w (U+1) j i (.inr ⟨j,s⟩) := by
      rw [Finset.sum_eq_single j]
      · rw [if_pos le_rfl,map_sum]
        simp
      · intro h _ hne
        by_cases hh:h≤j
        · rw [if_pos hh,map_sum]
          apply Finset.sum_eq_zero
          intro s _
          have hhval:h.val<j.val := lt_of_le_of_ne hh (fun he=>hne (Fin.ext he))
          rw [map_mul,map_pow,eval_X,zero_pow (by omega : j.val-h.val≠0),zero_mul]
        · rw [if_neg hh,map_zero]
      · simp
    rw [hj]
    simp_rw [hSelf]
    have hsum : (∑ s:Fin (W j),V j s rx.1*(t i^(U-W j)*t i^s.val))=
        t i^(U-W j)*(∑ s:Fin (W j),t i^s.val*V j s rx.1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring
    rw [hsum]
    ring

/-- Actual rank from the paper's scaled quotient construction, using the
same source labels. The witness P is a single matrix; its injective test
comes from a genuine nonzero ε value of a polynomial determinant. -/
theorem paper_quotient_rank1405 {e D m k l U:ℕ} {W:Fin D→ℕ}
    (t:Fin m→ℂ) (ζ:Fin m→Fin l→ℂ) (ht0:∀i,t i≠0)
    (Y:Matrix (PaperRows1405 e D W) (Fin m) ℂ) (w:Fin D→Fin m→ℂ)
    (C₀ V₀:Fin 2→Fin e→Fin k→ℂ) (V:∀j:Fin D,Fin (W j)→Fin k→ℂ)
    (hOrd:∀h i r,(∑ s:Fin e,C₀ h s r*Y (.inl s) i)=∑s:Fin e,t i^s.val*V₀ h s r)
    (hInit:∀j i (s:Fin e),markedMoment1405 t Y w (U+1) j i (.inl s)=0)
    (hLater:∀j i h (s:Fin (W h)),j<h→markedMoment1405 t Y w (U+1) j i (.inr ⟨h,s⟩)=0)
    (hSelf:∀j i (s:Fin (W j)),markedMoment1405 t Y w (U+1) j i (.inr ⟨j,s⟩)=t i^(U-W j)*t i^s.val)
    (hIdeal:Function.Injective (paperDesiredTests1405 t ζ V₀ V).mulVec) :
    ∃ P:Matrix (Fin k) (Fin 2×PaperRows1405 e D W) ℂ,
      Function.Injective (paperRawQuotientTests1405 t ζ Y w (U+1) P).mulVec := by
  classical
  let T:=paperNormalizedTests1405 t ζ Y w (U+1) C₀ V
  have hZero : Function.Injective (T.map (eval (fun _:Unit=>0))).mulVec := by
    intro X₁ X₂ hEq
    apply hIdeal
    funext row
    have hh:=congrFun hEq row
    change (∑ r,(T.map (eval (fun _:Unit=>0))) row r*X₁ r)=∑r,(T.map (eval (fun _:Unit=>0))) row r*X₂ r at hh
    dsimp only [T] at hh
    simp_rw [paper_normalized_origin1405 t ζ Y w C₀ V₀ V hOrd hSelf] at hh
    simp only [mul_assoc,←Finset.mul_sum] at hh
    have hn : (match row.1 with | .inl _=>1 | .inr j=>t row.2^(U-W j))≠0 := by
      rcases row with ⟨h|j,i⟩
      · exact one_ne_zero
      · exact pow_ne_zero _ (ht0 i)
    exact mul_left_cancel₀ hn hh
  have hGen:=Contact.generic_injective T ⟨fun _=>0,hZero⟩
  have hNon : Contact.Generic (fun x:Unit→ℂ=>x ()≠0) :=
    ⟨X (),X_ne_zero (),fun x hx=>by rw [eval_X] at hx;exact hx⟩
  obtain ⟨x,hInj,hne⟩:=(hGen.and hNon).nonempty
  refine ⟨paperPhysicalP1405 C₀ V (x ()),?_⟩
  intro X₁ X₂ hEq
  apply hInj
  funext row
  have hh:=congrFun hEq row
  change (∑ r,paperRawQuotientTests1405 t ζ Y w (U+1) (paperPhysicalP1405 C₀ V (x ())) row r*X₁ r)=
    ∑r,paperRawQuotientTests1405 t ζ Y w (U+1) (paperPhysicalP1405 C₀ V (x ())) row r*X₂ r at hh
  simp_rw [paper_eps_readback1405 t ζ Y w (U+1) C₀ V hInit hLater (x ())] at hh
  simp only [mul_assoc,←Finset.mul_sum] at hh
  have hx : (fun _:Unit=>x ())=x := by funext u;cases u;rfl
  rw [hx] at hh
  have hn : paperRowScale1405 (x ()) row≠0 := by
    rcases row with ⟨h|j,i⟩
    · exact one_ne_zero
    · exact pow_ne_zero _ hne
  exact mul_left_cancel₀ hn hh

#print axioms paper_normalized_origin1405
#print axioms paper_quotient_rank1405
end
end RectangularH3.Four.V24

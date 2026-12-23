import FourMarkRoster1405
namespace RectangularH3.Four.V24
open Matrix Polynomial
open scoped BigOperators Matrix Polynomial
noncomputable section
/-- The marked row shape used by the triangular ε scaling. The first mark
is a maximum-width block; no initial ordinary row is seen. For marked
block h>j the coefficient is zero; for h=j it has the exact common
factor t^(U−W_j) times the original monomial t^s. -/
theorem paper_marked_shape_core1405 {e D m:ℕ} (hD:0<D) (W:Fin D→ℕ)
    (hmax:∀j,W j≤W ⟨0,hD⟩) (t:Fin m→ℂ)
    (moment:ℕ→Fin D→Fin m→PaperRows1405 e D W→ℂ)
    (hDiv:∀ j i x u,u-1≤paperMarkNat1405 e W j →
        moment u j i x =
          if paperRowNat1405 W x≤paperMarkNat1405 e W j ∧
            paperMarkNat1405 e W j-paperRowNat1405 W x<u
          then t i^(u-1-(paperMarkNat1405 e W j-paperRowNat1405 W x)) else 0) :
    let U:=W ⟨0,hD⟩
    (∀j i (s:Fin e),moment (U+1) j i (.inl s)=0) ∧
    (∀j i h (s:Fin (W h)),j<h → moment (U+1) j i (.inr ⟨h,s⟩)=0) ∧
    (∀j i (s:Fin (W j)),moment (U+1) j i (.inr ⟨j,s⟩)=t i^(U-W j)*t i^s.val) := by
  let U:=W ⟨0,hD⟩
  have hbound (j:Fin D) : e+U≤paperMarkNat1405 e W j := by
    let o:Fin D:=⟨0,hD⟩
    have ho : e+U≤paperMarkNat1405 e W o := by
      have h:=paper_offset_ge1405 (e:=e) W o
      unfold paperMarkNat1405
      exact Nat.add_le_add_right h _
    by_cases hj:j=o
    · simpa [hj] using ho
    · have hjo:o<j:=by change 0<j.val;have hne:j.val≠0:=fun h=>hj (Fin.ext h);omega
      have h:=paper_mark_before1405 (e:=e) W hjo
      unfold paperMarkNat1405 at ⊢
      omega
  have hu (j:Fin D) : U+1-1≤paperMarkNat1405 e W j := by have:=hbound j;omega
  change _ ∧ _ ∧ _
  refine ⟨?_,?_,?_⟩
  · intro j i s
    rw [hDiv j i (.inl s) (U+1) (hu j)]
    change (if s.val≤paperMarkNat1405 e W j ∧ paperMarkNat1405 e W j-s.val<U+1 then _ else 0)=0
    rw [if_neg]
    have hs:=s.isLt;have hh:=hbound j;omega
  · intro j i h s hjh
    rw [hDiv j i (.inr ⟨h,s⟩) (U+1) (hu j)]
    have hh:=paper_mark_before1405 (e:=e) W hjh
    change (if paperOffset1405 e W h+s.val≤paperMarkNat1405 e W j ∧
      paperMarkNat1405 e W j-(paperOffset1405 e W h+s.val)<U+1 then _ else 0)=0
    rw [if_neg]
    omega
  · intro j i s
    rw [hDiv j i (.inr ⟨j,s⟩) (U+1) (hu j)]
    have hs:=s.isLt
    have hW:W j≤U:=hmax j
    change (if paperOffset1405 e W j+s.val≤paperOffset1405 e W j+W j ∧
      paperOffset1405 e W j+W j-(paperOffset1405 e W j+s.val)<U+1
      then t i^(U+1-1-(paperOffset1405 e W j+W j-(paperOffset1405 e W j+s.val))) else 0)=_
    rw [if_pos (by omega),show U+1-1-(paperOffset1405 e W j+W j-(paperOffset1405 e W j+s.val))=U-W j+s.val by omega,pow_add]


#print axioms paper_marked_shape_core1405
end
end RectangularH3.Four.V24

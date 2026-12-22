import ThirdG9ActualNormalizedRank1034R4
import ThirdG9NormalizedSingletonPay1328
import ThirdG9NormalizedRankOneMargin1034
set_option linter.unnecessarySeqFocus false

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section

/-- Exact odd-demand normalized singleton rank on the same chronology;
the quotient dimensions can occur in either orientation. -/
theorem g9_normalized_singleton_rank1328 {E I J C : Type*}
    [Fintype E] [Fintype I] [Fintype J] [Fintype C] {s : ℕ}
    (l k : E → Fin s) (rev : E → Bool) (part : ℕ → C) (sel : ℕ → Prop)
    (hEdges : ∀ i j : Fin s, i < j → sel i.val → part i.val=part j.val →
      (∃ e, (if rev e then (k e,l e) else (l e,k e))=(i,j)) ∧
      (∃ e, (if rev e then (k e,l e) else (l e,k e))=(j,i)))
    (a b L t R : ℕ)
    (hL : L+2=a+b) (hFour : 4*t≤L) (hA : 2*t+1≤a) (hAB : a≤b)
    (ht : 4≤t) (hRCount : 4≤R) (hGap : R+t*(L-t+1)=a*b)
    (hSize : (Fintype.card I=a-1 ∧ Fintype.card J=b-1) ∨
      (Fintype.card I=b-1 ∧ Fintype.card J=a-1))
    (hCount : s=R-4)
    (hWidth : ∀ c, (g8ActualFibreSelections0134 (s:=s) part sel c).length≤t)
    (hMass : 2*(∑ c, g8OneWayStarMass0203 (g8ActualFibreSelections0134 (s:=s) part sel c))=
      (t-1)*(L-t)-1) :
    ∃ p, Function.Surjective ((g9NormalizedFamily0945 (I:=I) (J:=J) l k rev).map
      (eval p)).mulVec := by
  apply g9_actual_normalized_rank1034 l k rev part sel hEdges
  · exact g9_normalized_rankone_margin1034 a b L t R 1 _ _ s ht hA
      (hA.trans hAB) hL hGap (by decide) (by omega) (by omega)
      (by rcases hSize with ⟨hI,hJ⟩|⟨hI,hJ⟩ <;> rw [hI,hJ] <;> omega) (by omega)
  · intro r hr hi hj
    exact g9_normalized_singleton_pay1328 r part sel a b L t R hL hFour hA hAB
      (by omega) hr hi hj hRCount hGap hSize hCount hWidth hMass

#print axioms g9_normalized_singleton_rank1328
end
end RectangularH3.ThirdG9

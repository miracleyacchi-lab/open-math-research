import ThirdG9ActualNormalizedRank1034R4
import ThirdG9NormalizedRankOneMargin1034
import ThirdG9ActualSpecialOccupiedPay0245
import ThirdG9NativeSpecialExactArea1057

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section

/-- Rank of the mixed pair's special side (the untransposed side).
The only payment is from the actual floor-paid retained book and
the one marked shared bridge. This directly supplies hRankP. -/
theorem g9_mixed_special_rank1521 {E C : Type*}
    [Fintype E] [Fintype C] {s : ℕ}
    (l k : E → Fin s) (rev : E → Bool) (part : ℕ → C) (sel : ℕ → Prop)
    (hEdges : ∀ i j : Fin s, i<j → sel i.val → part i.val=part j.val →
      (∃ e, (if rev e then (k e,l e) else (l e,k e))=(i,j)) ∧
      (∃ e, (if rev e then (k e,l e) else (l e,k e))=(j,i)))
    (a b L t q R : ℕ) (shape : C → G8SingleStarFibre0245)
    (ht : 6≤t) (hq : 1≤q) (hqt : q≤t-2)
    (ha : 2*t+1≤a) (hab : a≤b) (hL : L+2=a+b) (hFour : 4*t≤L)
    (hGap : R+t*(L-t+1)=a*b)
    (hCount : s=(R-(t-q))-3) (hN : t-q+3≤R) (htR : t≤R)
    (hShapes : ∀ c, g8ActualFibreSelections0134 (s:=s) part sel c=(shape c).flags)
    (hLegal : ∀ c, (shape c).legal (max 3 q+1))
    (hMass : 2*(∑ c,(shape c).degree)=q*(L-2*t+q+1)-1) :
    ∃ raw, Function.Surjective
      ((g9NormalizedFamily0945 (I:=Fin (a-(t-q))) (J:=Fin (b-(t-q))) l k rev).map
        (eval raw)).mulVec := by
  let A := a-(t-q)
  let B := b-(t-q)
  let N := R-(t-q)
  let D := q*(L-2*t+q+1)
  have hD : 1≤D := by
    dsimp [D]
    exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨hArea,hDemand⟩ := g9_native_special_exact_area1057 (R:=R) (q:=q)
    (by omega) (by omega) (by omega) htR hL hFour hGap
  apply g9_actual_normalized_rank1034 l k rev part sel hEdges
  · exact g9_normalized_rankone_margin1034 a b L t R (t-q) _ _ s
      (by omega) ha (ha.trans hab) hL hGap (by omega) (by omega) (by omega)
      (by simp) hCount
  · intro r hr hi _
    have hI : Fintype.card (Fin A)=A := Fintype.card_fin _
    have hJ : Fintype.card (Fin B)=B := Fintype.card_fin _
    exact g9_actual_special_bridge_occupied_pay0245 (I:=Fin A) (J:=Fin B) r part sel shape t q N D
      ht hq (by omega)
      (by rw [hI]; dsimp [A]; omega) (by rw [hI,hJ]; dsimp [A,B]; omega)
      hr hi hCount (by dsimp [N]; omega) hD
      (by rw [hI,hJ]; exact hArea) (by rw [hI,hJ]; exact hDemand)
      hShapes hLegal hMass

end
end RectangularH3.ThirdG9

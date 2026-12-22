import ThirdG9MixedLiteralRankInputs1741
import ThirdG9MixedLiteralLocal1741

namespace RectangularH3.ThirdG9

/-- Complete physical mixed-pair local proof. All selected columns of
both sides come from one literal cycle/frame with the established
native reserve, original shapes and marked targets. -/
theorem g9_mixed_literal_actual1741 {a b L u v t q R c m : ℕ}
    (F : G9MixedLiteralFrame1741 u v t q R c) (C : G9MixedLiteralCycle1741 F L m)
    (B : G9MixedLiteralSpecialBook1741 F L)
    (hq : 1≤q) (ha : 2*t+1≤a) (hab : a≤b)
    (hL : L+2=a+b) (hFour : 4*t≤L) (hGap : R+t*(L-t+1)=a*b)
    (hN : t-q+3≤R) (htR : t≤R) (hOdd : ((t-1)*(L-t))%2=1)
    (hTarget : ∀ i k, k∈F.target i → F.star i=some (F.recv k))
    (hCH : ∀ i∈F.chosen, F.target i={F.Q}) (hBridge : F.target F.pen={F.P,F.Q}) :
    F.Local a b := by
  obtain ⟨T⟩ := g9_mixed_literal_tags1741 F C.hm C.pay C.bin C.reserve C.j C.sameDonor
    C.payLt C.clean C.sep C.res C.union
  have hP : F.RankP a b := g9_mixed_literal_rankP1741 F T B hq ha hab hL hFour hGap hN htR
  have hQ : F.RankQ a b := g9_mixed_literal_rankQ1741 F C ha hab hL hFour hGap htR hOdd
  have hSa : t-q≤a := by omega
  have ha1 : 1≤a := by omega
  exact g9_mixed_literal_local1741 F T hSa (hSa.trans hab) ha1 (ha1.trans hab)
    hTarget hCH hBridge hP hQ

end RectangularH3.ThirdG9

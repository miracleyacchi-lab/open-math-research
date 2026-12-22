import ThirdG9MixedNativeGrid1616
import ThirdG9OddWideMinRoster1521

namespace RectangularH3.Backwards107

/-- The mixed wide odd-demand region. The final two receivers have
different literal head types, so the ordinary-pair hit cannot cover it. -/
def thirdG9MixedHit1702 (a b c : ℕ) : Prop :=
  ∃ u q v t : ℕ,
    expected a b c = u+(t-q)+(v+1)*t ∧ c=u+1+(v+1) ∧
    6≤t ∧ 1≤q ∧ q≤t-2 ∧ (L a b-t+1)/2≤v+1 ∧
    2*t+1≤a ∧ a≤b ∧ b<c ∧ t≤expected a b c ∧ L a b+2=a+b ∧
    4*t≤L a b ∧ expected a b c+t*(L a b-t+1)=a*b ∧
    a*b*c≤expected a b c*(L a b+c) ∧ ((t-1)*(L a b-t))%2=1 ∧ u%2=1

theorem valid_third_g9_mixed1702 : ∀ {a b c},
    Strict a b c → thirdG9MixedHit1702 a b c → GridSpan a b c (expected a b c) := by
  intro a b c _ h
  obtain ⟨u,q,v,t,hR,hc,ht,hq,hqt,hv,ha,hab,hbc,htR,hL,hFour,hGap,hCritical,hOdd,hu⟩ := h
  have hu3 := g9_odd_wide_at_least_three1521 hR hc ht hq hqt hv ha hab hL hFour hGap hOdd
  exact ThirdG9.g9_mixed_native_grid1616 hR hc ht hq hqt ha hab hbc htR hL hFour hGap hCritical hOdd hu hu3

end RectangularH3.Backwards107

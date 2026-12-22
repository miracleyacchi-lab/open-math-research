import Coverage
import ThirdG9OddWideGrid1444

namespace RectangularH3.Backwards107

/-- Only the actual covered branch; the witnesses are native roster and
budget parameters, not selected independently for the receivers. -/
def thirdG9OddWideHit1444 (a b c : ℕ) : Prop :=
  ∃ u q v t : ℕ,
    expected a b c = u+(t-q)+v*t ∧ c=u+1+v ∧
    6≤t ∧ 1≤q ∧ q≤t-2 ∧ (L a b-t+1)/2≤v ∧
    2*t+1≤a ∧ a≤b ∧ t≤expected a b c ∧ L a b+2=a+b ∧
    4*t≤L a b ∧ expected a b c+t*(L a b-t+1)=a*b ∧
    a*b*c≤expected a b c*(L a b+c) ∧ ((t-1)*(L a b-t))%2=1 ∧ u%2=0 ∧ 2≤u/2

theorem valid_third_g9_odd_wide1444 : ∀ {a b c},
    Strict a b c → thirdG9OddWideHit1444 a b c → GridSpan a b c (expected a b c) := by
  intro a b c _ h
  obtain ⟨u,q,v,t,hR,hc,ht,hq,hqt,hv,ha,hab,htR,hL,hFour,hGap,hCritical,hOdd,hu,hm⟩ := h
  exact ThirdG9.g9_odd_wide_grid1444 hR hc ht hq hqt hv ha hab htR hL hFour hGap hCritical hOdd hu hm

end RectangularH3.Backwards107

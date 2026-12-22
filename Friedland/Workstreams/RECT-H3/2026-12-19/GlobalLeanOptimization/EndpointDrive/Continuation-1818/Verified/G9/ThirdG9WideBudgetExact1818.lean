import ThirdG9EvenWideValidP371300
import ThirdG9OddWideMinRoster1521
import ThirdG9MixedValid1702

namespace RectangularH3.Backwards107

/-- One common convention, with v the *total* number of full donors,
including the donor retained out of the mixed special floor payment. -/
structure G9WideBudgetRoster1818 (a b c u q v t : ℕ) : Prop where
  rank : expected a b c = u+(t-q)+v*t
  width : c=u+1+v
  tmin : 6≤t
  qmin : 1≤q
  qmax : q≤t-2
  avail : (L a b-t+1)/2≤v
  amin : 2*t+1≤a
  order : a≤b
  trank : t≤expected a b c
  length : L a b+2=a+b
  wide : 4*t≤L a b
  gap : expected a b c+t*(L a b-t+1)=a*b
  critical : a*b*c≤expected a b c*(L a b+c)

def thirdG9WideBudget1818 (a b c : ℕ) : Prop :=
  ∃ u q v t, G9WideBudgetRoster1818 a b c u q v t

theorem g9_wide_budget_even_exact1818 {a b c : ℕ} :
    thirdG9EvenWideHitP371300 a b c ↔
      ∃ u q v t, G9WideBudgetRoster1818 a b c u q v t ∧ ((t-1)*(L a b-t))%2=0 := by
  constructor
  · rintro ⟨u,q,v,t,hR,hc,ht,hq,hqt,hv,ha,hab,htR,hL,hFour,hGap,hCr,hEven⟩
    exact ⟨u,q,v,t,⟨hR,hc,ht,hq,hqt,hv,ha,hab,htR,hL,hFour,hGap,hCr⟩,hEven⟩
  · rintro ⟨u,q,v,t,⟨hR,hc,ht,hq,hqt,hv,ha,hab,htR,hL,hFour,hGap,hCr⟩,hEven⟩
    exact ⟨u,q,v,t,hR,hc,ht,hq,hqt,hv,ha,hab,htR,hL,hFour,hGap,hCr,hEven⟩

theorem g9_wide_budget_odd_exact1818 {a b c : ℕ} :
    thirdG9OddWideHit1444 a b c ↔
      ∃ u q v t, G9WideBudgetRoster1818 a b c u q v t ∧
        ((t-1)*(L a b-t))%2=1 ∧ u%2=0 := by
  rw [←thirdG9OddWideHitNoMin_iff1521]
  constructor
  · rintro ⟨u,q,v,t,hR,hc,ht,hq,hqt,hv,ha,hab,htR,hL,hFour,hGap,hCr,hOdd,hu⟩
    exact ⟨u,q,v,t,⟨hR,hc,ht,hq,hqt,hv,ha,hab,htR,hL,hFour,hGap,hCr⟩,hOdd,hu⟩
  · rintro ⟨u,q,v,t,⟨hR,hc,ht,hq,hqt,hv,ha,hab,htR,hL,hFour,hGap,hCr⟩,hOdd,hu⟩
    exact ⟨u,q,v,t,hR,hc,ht,hq,hqt,hv,ha,hab,htR,hL,hFour,hGap,hCr,hOdd,hu⟩

theorem g9_wide_budget_mixed_exact1818 {a b c : ℕ} :
    thirdG9MixedHit1702 a b c ↔
      b<c ∧ ∃ u q v t, G9WideBudgetRoster1818 a b c u q v t ∧
        ((t-1)*(L a b-t))%2=1 ∧ u%2=1 := by
  constructor
  · rintro ⟨u,q,v,t,hR,hc,ht,hq,hqt,hv,ha,hab,hbc,htR,hL,hFour,hGap,hCr,hOdd,hu⟩
    exact ⟨hbc,u,q,v+1,t,⟨hR,hc,ht,hq,hqt,hv,ha,hab,htR,hL,hFour,hGap,hCr⟩,hOdd,hu⟩
  · rintro ⟨hbc,u,q,v,t,⟨hR,hc,ht,hq,hqt,hv,ha,hab,htR,hL,hFour,hGap,hCr⟩,hOdd,hu⟩
    have hv0 : 0<v := by omega
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hv0)
    exact ⟨u,q,d,t,hR,hc,ht,hq,hqt,hv,ha,hab,hbc,htR,hL,hFour,hGap,hCr,hOdd,hu⟩

/-- In the strict ordering range, parity no longer restricts the public
wide budget. Even demand, odd/even-u, and odd/odd-u exhaust it. -/
theorem g9_wide_budget_union_exact1818 {a b c : ℕ} (hbc : b<c) :
    (thirdG9EvenWideHitP371300 a b c ∨ thirdG9OddWideHit1444 a b c ∨
      thirdG9MixedHit1702 a b c) ↔ thirdG9WideBudget1818 a b c := by
  constructor
  · rintro (he|ho|hm)
    · obtain ⟨u,q,v,t,h,_⟩ := g9_wide_budget_even_exact1818.mp he
      exact ⟨u,q,v,t,h⟩
    · obtain ⟨u,q,v,t,h,_,_⟩ := g9_wide_budget_odd_exact1818.mp ho
      exact ⟨u,q,v,t,h⟩
    · obtain ⟨_,u,q,v,t,h,_,_⟩ := g9_wide_budget_mixed_exact1818.mp hm
      exact ⟨u,q,v,t,h⟩
  · rintro ⟨u,q,v,t,h⟩
    by_cases he : ((t-1)*(L a b-t))%2=0
    · exact Or.inl (g9_wide_budget_even_exact1818.mpr ⟨u,q,v,t,h,he⟩)
    · have ho : ((t-1)*(L a b-t))%2=1 := by omega
      by_cases hu : u%2=0
      · exact Or.inr (Or.inl (g9_wide_budget_odd_exact1818.mpr ⟨u,q,v,t,h,ho,hu⟩))
      · exact Or.inr (Or.inr (g9_wide_budget_mixed_exact1818.mpr
          ⟨hbc,u,q,v,t,h,ho,by omega⟩))

/-- The two old ordinary roster guards really are automatic in the odd
demand branch; we do not pretend that the paper covers a smaller t. -/
theorem g9_wide_budget_odd_roster_guard1818 {a b c u q v t : ℕ}
    (h : G9WideBudgetRoster1818 a b c u q v t) (ho : ((t-1)*(L a b-t))%2=1) :
    3≤u ∧ (u%2=0 → 2≤u/2) := by
  have hu := g9_odd_wide_at_least_three1521 h.rank h.width h.tmin h.qmin h.qmax
    h.avail h.amin h.order h.length h.wide h.gap ho
  exact ⟨hu,fun he => by omega⟩

/-- In the genuinely mixed branch, the required spare counts the
remaining full donors *after* omitting the one reserved donor. -/
theorem g9_wide_budget_mixed_availability1818 {a b c u q v t : ℕ}
    (hbc : b<c) (h : G9WideBudgetRoster1818 a b c u q v t)
    (hOdd : ((t-1)*(L a b-t))%2=1) (hu : u%2=1) :
    (L a b-t+1)/2≤v-1 := by
  have htq := h.qmax
  have hta := h.amin
  exact (ThirdG9.g9_mixed_cycle_actual_budget1616 h.tmin (by omega) h.wide
    h.length (by omega) h.order h.trank hbc h.rank h.width h.gap h.critical hOdd hu).2.1

end RectangularH3.Backwards107

import ThirdG9WideBudgetExact1818

namespace RectangularH3.Backwards107

private theorem g9_roster_charge1818 {a b c u q v t : ℕ}
    (h : G9WideBudgetRoster1818 a b c u q v t) :
    (t:ℤ)*c=(expected a b c:ℤ)+((t:ℤ)-1)*u+q := by
  have hqt := h.qmax
  have hR := congrArg (fun x : ℕ => (x:ℤ)) h.rank
  have hc := congrArg (fun x : ℕ => (x:ℤ)) h.width
  push_cast [Nat.cast_sub (show q≤t by omega)] at hR hc
  rw [hc]
  nlinarith only [hR]

/-- There is only one wide native roster at a fixed (a,b,c).
The gap function is strictly increasing in the 4t≤L branch; the
charge equation then has remainder q in 1..t-2 modulo t-1. -/
theorem g9_wide_budget_roster_unique1818 {a b c u q v t u' q' v' t' : ℕ}
    (h : G9WideBudgetRoster1818 a b c u q v t)
    (h' : G9WideBudgetRoster1818 a b c u' q' v' t') :
    u=u' ∧ q=q' ∧ v=v' ∧ t=t' := by
  have ht4 := h.wide
  have ht4' := h'.wide
  have hG := congrArg (fun x : ℕ => (x:ℤ)) h.gap
  have hG' := congrArg (fun x : ℕ => (x:ℤ)) h'.gap
  push_cast [Nat.cast_sub (show t≤L a b by omega)] at hG
  push_cast [Nat.cast_sub (show t'≤L a b by omega)] at hG'
  have hF : ((t:ℤ)-t')*((L a b:ℤ)+1-t-t')=0 := by
    nlinarith only [hG,hG']
  have hPos : 0<(L a b:ℤ)+1-t-t' := by omega
  have ht : t=t' := by
    have hzero := (mul_eq_zero.mp hF).resolve_right (ne_of_gt hPos)
    have he := sub_eq_zero.mp hzero
    exact_mod_cast he
  subst t'
  have hC := g9_roster_charge1818 h
  have hC' := g9_roster_charge1818 h'
  have hT := h.tmin
  have hq := h.qmin
  have hq' := h'.qmin
  have hqmax := h.qmax
  have hqmax' := h'.qmax
  have hcoef : 0≤(t:ℤ)-1 := by omega
  have hqlo : 1≤(q:ℤ) := by omega
  have hqlo' : 1≤(q':ℤ) := by omega
  have hqhi : (q:ℤ)≤(t:ℤ)-2 := by omega
  have hqhi' : (q':ℤ)≤(t:ℤ)-2 := by omega
  have hu : u=u' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · have hp := mul_nonneg hcoef (show 0≤(u':ℤ)-u-1 by omega)
      nlinarith only [hp,hC,hC',hqhi,hqlo']
    · have hp := mul_nonneg hcoef (show 0≤(u:ℤ)-u'-1 by omega)
      nlinarith only [hp,hC,hC',hqhi',hqlo]
  subst u'
  have hqeq : q=q' := by
    have he : (q:ℤ)=q' := by linarith only [hC,hC']
    exact_mod_cast he
  have hv := h.width
  have hv' := h'.width
  exact ⟨rfl,hqeq,by omega,rfl⟩

/-- The three wide hits overlap neither by changing payment parity nor
by choosing a different roster for the same exact dimensions. -/
theorem g9_wide_budget_cuts_disjoint1818 {a b c : ℕ} :
    (¬(thirdG9EvenWideHitP371300 a b c ∧ thirdG9OddWideHit1444 a b c)) ∧
    (¬(thirdG9EvenWideHitP371300 a b c ∧ thirdG9MixedHit1702 a b c)) ∧
    (¬(thirdG9OddWideHit1444 a b c ∧ thirdG9MixedHit1702 a b c)) := by
  constructor
  · rintro ⟨he,ho⟩
    obtain ⟨_,_,_,t,h,hpar⟩ := g9_wide_budget_even_exact1818.mp he
    obtain ⟨_,_,_,t',h',hpar',_⟩ := g9_wide_budget_odd_exact1818.mp ho
    rw [(g9_wide_budget_roster_unique1818 h h').2.2.2] at hpar
    omega
  constructor
  · rintro ⟨he,hm⟩
    obtain ⟨_,_,_,t,h,hpar⟩ := g9_wide_budget_even_exact1818.mp he
    obtain ⟨_,_,_,_,t',h',hpar',_⟩ := g9_wide_budget_mixed_exact1818.mp hm
    rw [(g9_wide_budget_roster_unique1818 h h').2.2.2] at hpar
    omega
  · rintro ⟨ho,hm⟩
    obtain ⟨u,_,_,_,h,_,hu⟩ := g9_wide_budget_odd_exact1818.mp ho
    obtain ⟨_,u',_,_,_,h',_,hu'⟩ := g9_wide_budget_mixed_exact1818.mp hm
    rw [(g9_wide_budget_roster_unique1818 h h').1] at hu
    omega

end RectangularH3.Backwards107

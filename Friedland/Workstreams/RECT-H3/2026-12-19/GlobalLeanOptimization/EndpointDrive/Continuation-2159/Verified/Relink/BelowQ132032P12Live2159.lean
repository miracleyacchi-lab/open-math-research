import BelowQ132032P37Live2159
import BelowQ131932NoRoster2159
import FirstAxis10BelowSplitCut2113
namespace RectangularH3.Backwards107
open EarlyTransport46
theorem below_q_132032_p12_live2159 : Strict 13 20 32 ∧
    scopeAfterFirstAxis10BelowSplit2113 13 20 32 ∧ Cap scopeAfterFirstAxis10BelowSplit2113 13 20 32 := by
  obtain ⟨hs,hp,hc⟩ := below_q_132032_p37_live2159
  have hr : expected 13 20 32=133 := by decide +kernel
  have hC (P : Scope) : Cap P 13 20 32 := fun _ _ => by decide +kernel
  have hD : ¬fixedD242772Hit0203 13 20 32 := by unfold fixedD242772Hit0203; decide +kernel
  have hG : ¬thirdG9WideBudget1818 13 20 32 := by
    rintro ⟨u,q,v,t,h⟩
    have hn := h.tmin
    have ha := h.amin
    have ht : t=6 := by omega
    subst t
    have hg := h.gap
    norm_num [hr,L] at hg
  have hCent : ¬centered157Hit1818 13 20 32 := by unfold centered157Hit1818; decide +kernel
  have h0 : scopeAfterP38WideG9Centered1571818 13 20 32 :=
    (g9_wide_budget_native_scope_exact1818 hs).mpr ⟨⟨hp,hc,hD⟩,hC _,hG,hCent⟩
  have h1n : ¬centeredPureQuotaPairHit1858 13 20 32 := by
    unfold centeredPureQuotaPairHit1858; decide +kernel
  have h1 : scopeAfterCenteredPureQuotaPair1858 13 20 32 := ⟨h0,hC _,h1n⟩
  have h2n : ¬evenPureQuotaHit1858 13 20 32 := by
    rintro ⟨n,m0,m1,q0,q1,hA,hN⟩
    omega
  have h2 : scopeAfterEvenPureQuota1858 13 20 32 := ⟨h1,hC _,h2n⟩
  have h3n : ¬pureNumericRosterHit1858 13 20 32 := by
    intro h
    rw [pureNumericRosterHit1858,hr] at h
    exact below_q_13_20_32_no_roster_2159 h
  have h3 : scopeAfterPureNumericRoster1858 13 20 32 := ⟨h2,hC _,h3n⟩
  have h4n : ¬firstAxis447Hit1858 13 20 32 := by unfold firstAxis447Hit1858; decide +kernel
  have hp4 : scopeAfterFirstAxis4471858 13 20 32 := ⟨h3,hC _,h4n⟩
  have hn5 : ¬firstAxis469Hit2033 13 20 32 := by unfold firstAxis469Hit2033; decide +kernel
  have hp5 : scopeAfterFirstAxis4692033 13 20 32 := ⟨hp4,hC _,hn5⟩
  have hn6 : ¬firstAxis7ShortShiftHit2033 13 20 32 := by rintro ⟨m,_,ha,_,_⟩; omega
  have hp6 : scopeAfterFirstAxis7ShortShift2033 13 20 32 := ⟨hp5,hC _,hn6⟩
  have hn7 : ¬evenShortShiftHit2033 13 20 32 := by
    rintro ⟨m,_,_,hb,_,hR⟩
    have hm : m=10 := by omega
    subst m
    norm_num [hr] at hR
  have hp7 : scopeAfterEvenShortShift2033 13 20 32 := ⟨hp6,hC _,hn7⟩
  have hn8 : ¬evenT2ShiftHit2113 13 20 32 := by rintro ⟨m,_,_,hb,hc,_⟩; omega
  have hp8 : scopeAfterEvenT2Shift2113 13 20 32 := ⟨hp7,hC _,hn8⟩
  have hn9 : ¬firstAxis556Hit2113 13 20 32 := by unfold firstAxis556Hit2113; decide +kernel
  have hp9 : scopeAfterFirstAxis5562113 13 20 32 := ⟨hp8,hC _,hn9⟩
  have hn10 : ¬odd7ShortShiftHit2113 13 20 32 := by rintro ⟨m,_,ha,_,_⟩; omega
  have hp10 : scopeAfterOdd7ShortShift2113 13 20 32 := ⟨hp9,hC _,hn10⟩
  have hn11 : ¬firstAxis9BelowSplitHit2113 13 20 32 := by rintro ⟨m,_,_,ha,_,_⟩; omega
  have hp11 : scopeAfterFirstAxis9BelowSplit2113 13 20 32 := ⟨hp10,hC _,hn11⟩
  have hn12 : ¬firstAxis10BelowSplitHit2113 13 20 32 := by rintro ⟨m,_,_,ha,_,_⟩; omega
  exact ⟨hs,⟨hp11,hC _,hn12⟩,hC _⟩
#print axioms below_q_132032_p12_live2159
end RectangularH3.Backwards107

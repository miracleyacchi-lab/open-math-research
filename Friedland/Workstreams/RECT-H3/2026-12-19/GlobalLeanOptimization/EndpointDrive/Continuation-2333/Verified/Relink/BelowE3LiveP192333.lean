import BelowE3LiveP372333
import BelowE3NoRoster2333
import Odd5AfterBelowTwoCut2253
namespace RectangularH3.Backwards107
open EarlyTransport46
theorem below_e3_151832_p19_live2333 : Strict 15 18 32 ∧
    scopeAfterOdd5ShortShift2253 15 18 32 ∧ Cap scopeAfterOdd5ShortShift2253 15 18 32 := by
  obtain ⟨hs,hp,hc⟩ := below_e3_151832_p37_live2333
  have hr : expected 15 18 32=138 := by decide +kernel
  have hC (P : Scope) : Cap P 15 18 32 := fun _ _ => by decide +kernel
  have hD : ¬fixedD242772Hit0203 15 18 32 := by unfold fixedD242772Hit0203; decide +kernel
  have hG : ¬thirdG9WideBudget1818 15 18 32 := by
    rintro ⟨u,q,v,t,h⟩
    have hn := h.tmin
    have ha := h.amin
    have ht : t=6 ∨ t=7 := by omega
    rcases ht with rfl|rfl
    all_goals have hg := h.gap; norm_num [hr,L] at hg
  have hCent : ¬centered157Hit1818 15 18 32 := by unfold centered157Hit1818; decide +kernel
  have h0 : scopeAfterP38WideG9Centered1571818 15 18 32 :=
    (g9_wide_budget_native_scope_exact1818 hs).mpr ⟨⟨hp,hc,hD⟩,hC _,hG,hCent⟩
  have h1n : ¬centeredPureQuotaPairHit1858 15 18 32 := by
    unfold centeredPureQuotaPairHit1858; decide +kernel
  have h1 : scopeAfterCenteredPureQuotaPair1858 15 18 32 := ⟨h0,hC _,h1n⟩
  have h2n : ¬evenPureQuotaHit1858 15 18 32 := by
    rintro ⟨n,m0,m1,q0,q1,hA,hN⟩
    omega
  have h2 : scopeAfterEvenPureQuota1858 15 18 32 := ⟨h1,hC _,h2n⟩
  have h3n : ¬pureNumericRosterHit1858 15 18 32 := by
    intro h
    rw [pureNumericRosterHit1858,hr] at h
    exact below_e3_15_18_32_no_roster2333 h
  have h3 : scopeAfterPureNumericRoster1858 15 18 32 := ⟨h2,hC _,h3n⟩
  have h4n : ¬firstAxis447Hit1858 15 18 32 := by unfold firstAxis447Hit1858; decide +kernel
  have hp4 : scopeAfterFirstAxis4471858 15 18 32 := ⟨h3,hC _,h4n⟩
  have hn5 : ¬firstAxis469Hit2033 15 18 32 := by unfold firstAxis469Hit2033; decide +kernel
  have hp5 : scopeAfterFirstAxis4692033 15 18 32 := ⟨hp4,hC _,hn5⟩
  have hn6 : ¬firstAxis7ShortShiftHit2033 15 18 32 := by rintro ⟨m,_,ha,_,_⟩; omega
  have hp6 : scopeAfterFirstAxis7ShortShift2033 15 18 32 := ⟨hp5,hC _,hn6⟩
  have hn7 : ¬evenShortShiftHit2033 15 18 32 := by
    rintro ⟨m,_,_,hb,_,hR⟩
    have hm : m=9 := by omega
    subst m
    norm_num [hr] at hR
  have hp7 : scopeAfterEvenShortShift2033 15 18 32 := ⟨hp6,hC _,hn7⟩
  have hn8 : ¬evenT2ShiftHit2113 15 18 32 := by rintro ⟨m,_,_,hb,hc,_⟩; omega
  have hp8 : scopeAfterEvenT2Shift2113 15 18 32 := ⟨hp7,hC _,hn8⟩
  have hn9 : ¬firstAxis556Hit2113 15 18 32 := by unfold firstAxis556Hit2113; decide +kernel
  have hp9 : scopeAfterFirstAxis5562113 15 18 32 := ⟨hp8,hC _,hn9⟩
  have hn10 : ¬odd7ShortShiftHit2113 15 18 32 := by rintro ⟨m,_,ha,_,_⟩; omega
  have hp10 : scopeAfterOdd7ShortShift2113 15 18 32 := ⟨hp9,hC _,hn10⟩
  have hn11 : ¬firstAxis9BelowSplitHit2113 15 18 32 := by rintro ⟨m,_,_,ha,_,_⟩; omega
  have hp11 : scopeAfterFirstAxis9BelowSplit2113 15 18 32 := ⟨hp10,hC _,hn11⟩
  have hn12 : ¬firstAxis10BelowSplitHit2113 15 18 32 := by rintro ⟨m,_,_,ha,_,_⟩; omega
  have hp12 : scopeAfterFirstAxis10BelowSplit2113 15 18 32 := ⟨hp11,hC _,hn12⟩
  have hn13 : ¬belowQSymbolicHit2159 15 18 32 := by rintro ⟨h,m,_,_,_,_,ha,_,_⟩; omega
  have hp13 : scopeAfterBelowQSymbolic2159 15 18 32 := ⟨hp12,hC _,hn13⟩
  have hn14 : ¬odd6ShortShiftHit2159 15 18 32 := by rintro ⟨m,_,ha,_,_⟩; omega
  have hp14 : scopeAfterOdd6ShortShift2159 15 18 32 := ⟨hp13,hC _,hn14⟩
  have hn15 : ¬oddShortTailHit2159 15 18 32 := by rintro ⟨h,e,m,_,_,_,_,_,_,hb,_⟩; omega
  have hp15 : scopeAfterOddShortTail2159 15 18 32 := ⟨hp14,hC _,hn15⟩
  have hn16 : ¬oddFourShortShiftHit2159 15 18 32 := by rintro ⟨h,m,_,_,_,_,hb,_⟩; omega
  have hp16 : scopeAfterOddFourShortShift2159 15 18 32 := ⟨hp15,hC _,hn16⟩
  have hn17 : ¬fourShortShiftHit2253 15 18 32 := by intro h; exact (by decide : ¬15=4) h.1
  have hp17 : scopeAfterFourShortShift2253 15 18 32 := ⟨hp16,hC _,hn17⟩
  have hn18 : ¬belowTwoSymbolicHit2253 15 18 32 := by rintro ⟨h,m,_,_,_,_,ha,_,_⟩; omega
  have hp18 : scopeAfterBelowTwoSymbolic2253 15 18 32 := ⟨hp17,hC _,hn18⟩
  have hn19 : ¬odd5ShortShiftHit2253 15 18 32 := by rintro ⟨m,_,ha,_,_⟩; omega
  exact ⟨hs,⟨hp18,hC _,hn19⟩,hC _⟩
#print axioms below_e3_151832_p19_live2333
end RectangularH3.Backwards107

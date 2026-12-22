import OddTail91725P37Live2159
import OddTail91725NoRoster2159
import Odd6ShortShiftCut2159
namespace RectangularH3.Backwards107
open EarlyTransport46
theorem odd_tail_91725_p14_live2159 : Strict 9 17 25 ∧
    scopeAfterOdd6ShortShift2159 9 17 25 ∧ Cap scopeAfterOdd6ShortShift2159 9 17 25 := by
  obtain ⟨hs,hp,hc⟩ := odd_tail_91725_p37_live2159
  have hr : expected 9 17 25=79 := by decide +kernel
  have hC (P : Scope) : Cap P 9 17 25 := fun _ _ => by decide +kernel
  have hD : ¬fixedD242772Hit0203 9 17 25 := by unfold fixedD242772Hit0203; decide +kernel
  have hG : ¬thirdG9WideBudget1818 9 17 25 := by
    rintro ⟨u,q,v,t,h⟩
    have hn := h.tmin
    have ha := h.amin
    omega
  have hCent : ¬centered157Hit1818 9 17 25 := by unfold centered157Hit1818; decide +kernel
  have h0 : scopeAfterP38WideG9Centered1571818 9 17 25 :=
    (g9_wide_budget_native_scope_exact1818 hs).mpr ⟨⟨hp,hc,hD⟩,hC _,hG,hCent⟩
  have h1n : ¬centeredPureQuotaPairHit1858 9 17 25 := by
    unfold centeredPureQuotaPairHit1858; decide +kernel
  have h1 : scopeAfterCenteredPureQuotaPair1858 9 17 25 := ⟨h0,hC _,h1n⟩
  have h2n : ¬evenPureQuotaHit1858 9 17 25 := by
    rintro ⟨n,m0,m1,q0,q1,hA,hN⟩
    omega
  have h2 : scopeAfterEvenPureQuota1858 9 17 25 := ⟨h1,hC _,h2n⟩
  have h3n : ¬pureNumericRosterHit1858 9 17 25 := by
    intro h
    rw [pureNumericRosterHit1858,hr] at h
    exact odd_tail_9_17_25_no_roster_2159 h
  have h3 : scopeAfterPureNumericRoster1858 9 17 25 := ⟨h2,hC _,h3n⟩
  have h4n : ¬firstAxis447Hit1858 9 17 25 := by unfold firstAxis447Hit1858; decide +kernel
  have hp4 : scopeAfterFirstAxis4471858 9 17 25 := ⟨h3,hC _,h4n⟩
  have hn5 : ¬firstAxis469Hit2033 9 17 25 := by unfold firstAxis469Hit2033; decide +kernel
  have hp5 : scopeAfterFirstAxis4692033 9 17 25 := ⟨hp4,hC _,hn5⟩
  have hn6 : ¬firstAxis7ShortShiftHit2033 9 17 25 := by rintro ⟨m,_,ha,_,_⟩; omega
  have hp6 : scopeAfterFirstAxis7ShortShift2033 9 17 25 := ⟨hp5,hC _,hn6⟩
  have hn7 : ¬evenShortShiftHit2033 9 17 25 := by
    rintro ⟨m,_,_,hb,_,hR⟩
    omega
  have hp7 : scopeAfterEvenShortShift2033 9 17 25 := ⟨hp6,hC _,hn7⟩
  have hn8 : ¬evenT2ShiftHit2113 9 17 25 := by rintro ⟨m,_,_,hb,hc,_⟩; omega
  have hp8 : scopeAfterEvenT2Shift2113 9 17 25 := ⟨hp7,hC _,hn8⟩
  have hn9 : ¬firstAxis556Hit2113 9 17 25 := by unfold firstAxis556Hit2113; decide +kernel
  have hp9 : scopeAfterFirstAxis5562113 9 17 25 := ⟨hp8,hC _,hn9⟩
  have hn10 : ¬odd7ShortShiftHit2113 9 17 25 := by rintro ⟨m,_,ha,_,_⟩; omega
  have hp10 : scopeAfterOdd7ShortShift2113 9 17 25 := ⟨hp9,hC _,hn10⟩
  have hn11 : ¬firstAxis9BelowSplitHit2113 9 17 25 := by rintro ⟨m,_,_,_,hb,_⟩; omega
  have hp11 : scopeAfterFirstAxis9BelowSplit2113 9 17 25 := ⟨hp10,hC _,hn11⟩
  have hn12 : ¬firstAxis10BelowSplitHit2113 9 17 25 := by rintro ⟨m,_,_,ha,_,_⟩; omega
  have hp12 : scopeAfterFirstAxis10BelowSplit2113 9 17 25 := ⟨hp11,hC _,hn12⟩
  have hn13 : ¬belowQSymbolicHit2159 9 17 25 := by rintro ⟨h,m,_,_,_,_,_,hb,_⟩; omega
  have hp13 : scopeAfterBelowQSymbolic2159 9 17 25 := ⟨hp12,hC _,hn13⟩
  have hn14 : ¬odd6ShortShiftHit2159 9 17 25 := by rintro ⟨m,_,ha,_,_⟩; omega
  exact ⟨hs,⟨hp13,hC _,hn14⟩,hC _⟩
#print axioms odd_tail_91725_p14_live2159
end RectangularH3.Backwards107

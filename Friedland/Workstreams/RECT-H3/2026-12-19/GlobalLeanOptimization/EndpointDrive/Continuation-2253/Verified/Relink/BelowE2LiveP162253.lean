import BelowE2LiveP372253
import BelowE2NoRoster2253
import OddFourShortShiftCut2159
namespace RectangularH3.Backwards107
open EarlyTransport46
theorem below_e2_141831_p16_live2253 : Strict 14 18 31 ∧
    scopeAfterOddFourShortShift2159 14 18 31 ∧ Cap scopeAfterOddFourShortShift2159 14 18 31 := by
  obtain ⟨hs,hp,hc⟩ := below_e2_141831_p37_live2253
  have hr : expected 14 18 31=129 := by decide +kernel
  have hC (P : Scope) : Cap P 14 18 31 := fun _ _ => by decide +kernel
  have hD : ¬fixedD242772Hit0203 14 18 31 := by unfold fixedD242772Hit0203; decide +kernel
  have hG : ¬thirdG9WideBudget1818 14 18 31 := by
    rintro ⟨u,q,v,t,h⟩
    have hn := h.tmin
    have ha := h.amin
    have ht : t=6 := by omega
    subst t
    have hg := h.gap
    norm_num [hr,L] at hg
  have hCent : ¬centered157Hit1818 14 18 31 := by unfold centered157Hit1818; decide +kernel
  have h0 : scopeAfterP38WideG9Centered1571818 14 18 31 :=
    (g9_wide_budget_native_scope_exact1818 hs).mpr ⟨⟨hp,hc,hD⟩,hC _,hG,hCent⟩
  have h1n : ¬centeredPureQuotaPairHit1858 14 18 31 := by
    unfold centeredPureQuotaPairHit1858; decide +kernel
  have h1 : scopeAfterCenteredPureQuotaPair1858 14 18 31 := ⟨h0,hC _,h1n⟩
  have h2n : ¬evenPureQuotaHit1858 14 18 31 := by
    rintro ⟨n,m0,m1,q0,q1,hA,hN⟩
    have : n=7 := by omega
    subst n
    have h := hN.ownerTotal
    rw [hr] at h
    omega
  have h2 : scopeAfterEvenPureQuota1858 14 18 31 := ⟨h1,hC _,h2n⟩
  have h3n : ¬pureNumericRosterHit1858 14 18 31 := by
    intro h
    rw [pureNumericRosterHit1858,hr] at h
    exact below_e2_14_18_31_no_roster2253 h
  have h3 : scopeAfterPureNumericRoster1858 14 18 31 := ⟨h2,hC _,h3n⟩
  have h4n : ¬firstAxis447Hit1858 14 18 31 := by unfold firstAxis447Hit1858; decide +kernel
  have hp4 : scopeAfterFirstAxis4471858 14 18 31 := ⟨h3,hC _,h4n⟩
  have hn5 : ¬firstAxis469Hit2033 14 18 31 := by unfold firstAxis469Hit2033; decide +kernel
  have hp5 : scopeAfterFirstAxis4692033 14 18 31 := ⟨hp4,hC _,hn5⟩
  have hn6 : ¬firstAxis7ShortShiftHit2033 14 18 31 := by rintro ⟨m,_,ha,_,_⟩; omega
  have hp6 : scopeAfterFirstAxis7ShortShift2033 14 18 31 := ⟨hp5,hC _,hn6⟩
  have hn7 : ¬evenShortShiftHit2033 14 18 31 := by
    rintro ⟨m,_,_,hb,_,hR⟩
    have hm : m=9 := by omega
    subst m
    norm_num [hr] at hR
  have hp7 : scopeAfterEvenShortShift2033 14 18 31 := ⟨hp6,hC _,hn7⟩
  have hn8 : ¬evenT2ShiftHit2113 14 18 31 := by rintro ⟨m,_,_,hb,hc,_⟩; omega
  have hp8 : scopeAfterEvenT2Shift2113 14 18 31 := ⟨hp7,hC _,hn8⟩
  have hn9 : ¬firstAxis556Hit2113 14 18 31 := by unfold firstAxis556Hit2113; decide +kernel
  have hp9 : scopeAfterFirstAxis5562113 14 18 31 := ⟨hp8,hC _,hn9⟩
  have hn10 : ¬odd7ShortShiftHit2113 14 18 31 := by rintro ⟨m,_,ha,_,_⟩; omega
  have hp10 : scopeAfterOdd7ShortShift2113 14 18 31 := ⟨hp9,hC _,hn10⟩
  have hn11 : ¬firstAxis9BelowSplitHit2113 14 18 31 := by rintro ⟨m,_,_,ha,_,_⟩; omega
  have hp11 : scopeAfterFirstAxis9BelowSplit2113 14 18 31 := ⟨hp10,hC _,hn11⟩
  have hn12 : ¬firstAxis10BelowSplitHit2113 14 18 31 := by rintro ⟨m,_,_,ha,_,_⟩; omega
  have hp12 : scopeAfterFirstAxis10BelowSplit2113 14 18 31 := ⟨hp11,hC _,hn12⟩
  have hn13 : ¬belowQSymbolicHit2159 14 18 31 := by rintro ⟨h,m,_,_,_,_,ha,_,_⟩; omega
  have hp13 : scopeAfterBelowQSymbolic2159 14 18 31 := ⟨hp12,hC _,hn13⟩
  have hn14 : ¬odd6ShortShiftHit2159 14 18 31 := by rintro ⟨m,_,ha,_,_⟩; omega
  have hp14 : scopeAfterOdd6ShortShift2159 14 18 31 := ⟨hp13,hC _,hn14⟩
  have hn15 : ¬oddShortTailHit2159 14 18 31 := by rintro ⟨h,e,m,_,_,_,_,_,_,hb,_⟩; omega
  have hp15 : scopeAfterOddShortTail2159 14 18 31 := ⟨hp14,hC _,hn15⟩
  have hn16 : ¬oddFourShortShiftHit2159 14 18 31 := by rintro ⟨h,m,_,_,_,_,hb,_⟩; omega
  exact ⟨hs,⟨hp15,hC _,hn16⟩,hC _⟩
#print axioms below_e2_141831_p16_live2253
end RectangularH3.Backwards107

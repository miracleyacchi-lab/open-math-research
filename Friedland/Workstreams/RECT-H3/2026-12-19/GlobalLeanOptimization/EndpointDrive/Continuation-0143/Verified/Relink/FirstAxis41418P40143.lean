import FirstAxis41418OldLate0143
namespace RectangularH3.Backwards107
open ShortPencil.Wide
set_option maxRecDepth 4000
/-- Exact non-vacuity check for the new candidate on the latest accepted P4.
The proof does not assume GridSpan or any numerical witness. -/
theorem first_axis_41418_p4_live2253 : Strict 4 14 18 ∧
    scopeAfterFirstAxis4471858 4 14 18 ∧ Cap scopeAfterFirstAxis4471858 4 14 18 := by
  obtain ⟨hs,hp,hc⟩ := first_axis_41418_old_late0143
  have hD : ¬fixedD242772Hit0203 4 14 18 := by unfold fixedD242772Hit0203; decide +kernel
  have hG : ¬thirdG9WideBudget1818 4 14 18 := by
    rintro ⟨u,q,v,t,h⟩
    have hn := h.tmin
    have ha := h.amin
    omega
  have hCent : ¬centered157Hit1818 4 14 18 := by unfold centered157Hit1818; decide +kernel
  have hC (P : Scope) : Cap P 4 14 18 := fun _ _ => by decide +kernel
  have h0 : scopeAfterP38WideG9Centered1571818 4 14 18 :=
    (g9_wide_budget_native_scope_exact1818 hs).mpr ⟨⟨hp,hc,hD⟩,hC _,hG,hCent⟩
  have h1n : ¬centeredPureQuotaPairHit1858 4 14 18 := by
    unfold centeredPureQuotaPairHit1858; decide +kernel
  have h1 : scopeAfterCenteredPureQuotaPair1858 4 14 18 := ⟨h0,hC _,h1n⟩
  have h2n : ¬evenPureQuotaHit1858 4 14 18 := by
    rintro ⟨n,m0,m1,q0,q1,hA,hN⟩
    have hmin := hN.minPairs
    omega
  have h2 : scopeAfterEvenPureQuota1858 4 14 18 := ⟨h1,hC _,h2n⟩
  have h3n : ¬pureNumericRosterHit1858 4 14 18 := by
    rintro ⟨w⟩
    exact (by decide : ¬8≤4) w.ha
  have h3 : scopeAfterPureNumericRoster1858 4 14 18 := ⟨h2,hC _,h3n⟩
  have h4n : ¬firstAxis447Hit1858 4 14 18 := by unfold firstAxis447Hit1858; decide +kernel
  exact ⟨hs,⟨h3,hC _,h4n⟩,hC _⟩


#print axioms first_axis_41418_p4_live2253
end RectangularH3.Backwards107

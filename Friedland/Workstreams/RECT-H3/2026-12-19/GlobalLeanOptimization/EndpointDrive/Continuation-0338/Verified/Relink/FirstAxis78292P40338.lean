import FirstAxis78292OldLate0338
namespace RectangularH3.Backwards107
open ShortPencil.Wide
set_option maxRecDepth 4000
/-- Exact non-vacuity check for the new candidate on the latest accepted P4.
The proof does not assume GridSpan or any numerical witness. -/
theorem first_axis_seven_82_92_p4_live0338 : Strict 7 82 92 ∧
    scopeAfterFirstAxis4471858 7 82 92 ∧ Cap scopeAfterFirstAxis4471858 7 82 92 := by
  obtain ⟨hs,hp,hc⟩ := first_axis_seven_82_92_old_late0338
  have hD : ¬fixedD242772Hit0203 7 82 92 := by unfold fixedD242772Hit0203; decide +kernel
  have hE : ¬thirdG9EvenWideHitP371300 7 82 92 := by
    rintro ⟨u,q,v,t,_,_,ht,_,_,_,ha,_,_,_,_,_,_,_⟩
    omega
  have hO : ¬thirdG9OddWideHit1444 7 82 92 := by
    rintro ⟨u,q,v,t,_,_,ht,_,_,_,ha,_,_,_,_,_,_,_,_,_⟩
    omega
  have hM : ¬thirdG9MixedHit1702 7 82 92 := by
    rintro ⟨u,q,v,t,_,_,ht,_,_,_,ha,_,_,_,_,_,_,_,_,_⟩
    omega
  have hCent : ¬centered157Hit1818 7 82 92 := by unfold centered157Hit1818; decide +kernel
  have hC (P : Scope) : Cap P 7 82 92 := fun _ _ => by decide +kernel
  have h0 : scopeAfterP38WideG9Centered1571818 7 82 92 :=
    ⟨⟨⟨⟨⟨hp,hc,hD⟩,hC _,hE⟩,hC _,hO⟩,hC _,hM⟩,hC _,hCent⟩
  have h1n : ¬centeredPureQuotaPairHit1858 7 82 92 := by
    unfold centeredPureQuotaPairHit1858; decide +kernel
  have h1 : scopeAfterCenteredPureQuotaPair1858 7 82 92 := ⟨h0,hC _,h1n⟩
  have h2n : ¬evenPureQuotaHit1858 7 82 92 := by
    rintro ⟨n,m0,m1,q0,q1,hA,hN⟩
    have hmin := hN.minPairs
    omega
  have h2 : scopeAfterEvenPureQuota1858 7 82 92 := ⟨h1,hC _,h2n⟩
  have h3n : ¬pureNumericRosterHit1858 7 82 92 := by
    rintro ⟨w⟩
    exact (by decide : ¬8≤7) w.ha
  have h3 : scopeAfterPureNumericRoster1858 7 82 92 := ⟨h2,hC _,h3n⟩
  have h4n : ¬firstAxis447Hit1858 7 82 92 := by unfold firstAxis447Hit1858; decide +kernel
  exact ⟨hs,⟨h3,hC _,h4n⟩,hC _⟩


#print axioms first_axis_seven_82_92_p4_live0338
end RectangularH3.Backwards107

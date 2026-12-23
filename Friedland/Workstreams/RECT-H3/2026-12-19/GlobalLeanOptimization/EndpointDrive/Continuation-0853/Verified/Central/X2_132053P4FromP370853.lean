import FirstAxis447CutPureRoster1858
import X2_132053NoPureRoster0853
namespace RectangularH3.Backwards107
open ShortPencil.Wide EarlyTransport46
set_option maxRecDepth 4000

theorem x2_132053_p4_from_historical_p370853
    (h37 : Strict 13 20 53 ∧ scopeAfterG29D2425660203 13 20 53 ∧
      Cap scopeAfterG29D2425660203 13 20 53) :
    Strict 13 20 53 ∧ scopeAfterFirstAxis4471858 13 20 53 ∧
      Cap scopeAfterFirstAxis4471858 13 20 53 := by
  obtain ⟨hs,hp,hc⟩ := h37
  have hr : expected 13 20 53=165 := by decide +kernel
  have hgap {t : ℕ} (ht : 6≤t) (ha : 2*t+1≤13) :
      ¬ expected 13 20 53+t*(L 13 20-t+1)=13*20 := by
    have ht' : t=6 := by omega
    subst t
    norm_num [hr,L]
  have hD : ¬fixedD242772Hit0203 13 20 53 := by unfold fixedD242772Hit0203; decide +kernel
  have hE : ¬thirdG9EvenWideHitP371300 13 20 53 := by
    rintro ⟨u,q,v,t,_,_,ht,_,_,_,ha,_,_,_,_,hg,_,_⟩
    exact hgap ht ha hg
  have hO : ¬thirdG9OddWideHit1444 13 20 53 := by
    rintro ⟨u,q,v,t,_,_,ht,_,_,_,ha,_,_,_,_,hg,_,_,_,_⟩
    exact hgap ht ha hg
  have hM : ¬thirdG9MixedHit1702 13 20 53 := by
    rintro ⟨u,q,v,t,_,_,ht,_,_,_,ha,_,_,_,_,_,hg,_,_,_⟩
    exact hgap ht ha hg
  have hCent : ¬centered157Hit1818 13 20 53 := by unfold centered157Hit1818; decide +kernel
  have hC (P : Scope) : Cap P 13 20 53 := fun _ _ => by decide +kernel
  have h0 : scopeAfterP38WideG9Centered1571818 13 20 53 :=
    ⟨⟨⟨⟨⟨hp,hc,hD⟩,hC _,hE⟩,hC _,hO⟩,hC _,hM⟩,hC _,hCent⟩
  have h1n : ¬centeredPureQuotaPairHit1858 13 20 53 := by
    unfold centeredPureQuotaPairHit1858; decide +kernel
  have h1 : scopeAfterCenteredPureQuotaPair1858 13 20 53 := ⟨h0,hC _,h1n⟩
  have h2n : ¬evenPureQuotaHit1858 13 20 53 := by
    rintro ⟨n,m0,m1,q0,q1,hA,hN⟩
    omega
  have h2 : scopeAfterEvenPureQuota1858 13 20 53 := ⟨h1,hC _,h2n⟩
  have h3n : ¬pureNumericRosterHit1858 13 20 53 := by
    unfold pureNumericRosterHit1858
    rw [hr]
    exact x2_132053_no_pure_roster0853
  have h3 : scopeAfterPureNumericRoster1858 13 20 53 := ⟨h2,hC _,h3n⟩
  have h4n : ¬firstAxis447Hit1858 13 20 53 := by unfold firstAxis447Hit1858; decide +kernel
  exact ⟨hs,⟨h3,hC _,h4n⟩,hC _⟩
#print axioms x2_132053_p4_from_historical_p370853
end RectangularH3.Backwards107

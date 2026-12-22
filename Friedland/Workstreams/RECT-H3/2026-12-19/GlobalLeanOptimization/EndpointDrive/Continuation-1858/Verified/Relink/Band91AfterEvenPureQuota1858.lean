import OfficialEvenPureQuota1858
import Band91AfterWideG9Centered1818

namespace RectangularH3.Backwards107

theorem band91_live_after_even_pure_quota_1858 :
    Strict 13 13 91 ∧ scopeAfterEvenPureQuota1858 13 13 91 ∧
      Cap scopeAfterEvenPureQuota1858 13 13 91 := by
  obtain ⟨hs,hp,hc⟩ := band91_live_after_centered157_1818
  have hpair : ¬ centeredPureQuotaPairHit1858 13 13 91 := by
    unfold centeredPureQuotaPairHit1858
    decide +kernel
  have hwide : ¬ evenPureQuotaHit1858 13 13 91 := by
    rintro ⟨n,m0,m1,q0,q1,ha,_⟩
    omega
  have hp' : scopeAfterCenteredPureQuotaPair1858 13 13 91 := ⟨hp,hc,hpair⟩
  have hc' : Cap scopeAfterCenteredPureQuotaPair1858 13 13 91 := fun hu h => hc hu h.1
  exact ⟨hs,⟨hp',hc',hwide⟩,fun hu h => hc' hu h.1⟩

#print axioms band91_live_after_even_pure_quota_1858
end RectangularH3.Backwards107

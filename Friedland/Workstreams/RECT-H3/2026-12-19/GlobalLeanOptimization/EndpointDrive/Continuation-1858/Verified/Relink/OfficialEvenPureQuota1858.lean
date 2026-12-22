import OfficialCenteredPureQuotaPair1858
import EvenPureQuotaPhysical1858
import Centered3252CurrentScope1858

namespace RectangularH3.Backwards107
open EarlyTransport46

/-- Unrestricted scalar form of the single-weight pure-quota certificate;
the deadline, finite examples, and any bound b≤64 are not hypotheses. -/
def evenPureQuotaHit1858 (a b c : ℕ) : Prop :=
  ∃ n m0 m1 q0 q1, a=n*2 ∧ EvenPureQuota1858 n b c (expected a b c) m0 m1 q0 q1

theorem valid_even_pure_quota_1858 : Valid evenPureQuotaHit1858 := by
  intro a b c _ h
  rcases h with ⟨n,m0,m1,q0,q1,rfl,h⟩
  exact grid_of_even_pure_quota1858 h

abbrev scopeAfterEvenPureQuota1858 :=
  afterHit scopeAfterCenteredPureQuotaPair1858 evenPureQuotaHit1858

theorem official_after_even_pure_quota_1858 : H3Exact ↔ Ends scopeAfterEvenPureQuota1858 :=
  official_after_centered_pure_quota_pair_1858.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_even_pure_quota_1858)).trans all_iff_ends)

theorem centered_32_52_92_even_pure_quota_hit1858 : evenPureQuotaHit1858 32 52 92 := by
  refine ⟨16,27,28,34,21,rfl,?_⟩
  constructor <;> decide +kernel

theorem centered_32_52_92_even_pure_quota_grid1858 : GridSpan 32 52 92 880 :=
  valid_even_pure_quota_1858 centered3252_native_current_live1858.1
    centered_32_52_92_even_pure_quota_hit1858

/-- This wider transport strictly shrinks the pair-cut residual. -/
theorem even_pure_quota_new_live_cut1858 :
    Strict 32 52 92 ∧ scopeAfterCenteredPureQuotaPair1858 32 52 92 ∧
      Cap scopeAfterCenteredPureQuotaPair1858 32 52 92 ∧
      ¬ scopeAfterEvenPureQuota1858 32 52 92 := by
  obtain ⟨hs,hp,hc⟩ := centered3252_native_current_live1858
  have hn : ¬ centeredPureQuotaPairHit1858 32 52 92 := by
    unfold centeredPureQuotaPairHit1858
    decide +kernel
  exact ⟨hs,⟨hp,hc,hn⟩,fun hu hnext => hc hu hnext.1,
    fun h => h.2.2 centered_32_52_92_even_pure_quota_hit1858⟩

#print axioms valid_even_pure_quota_1858
#print axioms official_after_even_pure_quota_1858
#print axioms centered_32_52_92_even_pure_quota_grid1858
#print axioms even_pure_quota_new_live_cut1858
end RectangularH3.Backwards107

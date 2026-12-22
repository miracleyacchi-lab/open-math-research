import Centered32CurrentScope1858
import Centered34CurrentScope1858
import Centered32PureQuotaGrid1858
import Centered34PureQuotaGrid1858

namespace RectangularH3.Backwards107
open EarlyTransport46

def centeredPureQuotaPairHit1858 (a b c : ℕ) : Prop :=
  (a,b,c) = (32,50,90) ∨ (a,b,c) = (34,50,100)

theorem centered_pure_quota_pair_valid_1858 : Valid centeredPureQuotaPairHit1858 := by
  intro a b c _ h
  rcases h with h | h <;>
    (obtain ⟨ha,hbc⟩ := Prod.mk.inj h
     obtain ⟨hb,hc⟩ := Prod.mk.inj hbc
     subst a; subst b; subst c)
  · exact centered_32_50_90_pure_quota_grid1858
  · exact centered_34_50_100_pure_quota_grid1858

abbrev scopeAfterCenteredPureQuotaPair1858 :=
  afterHit scopeAfterP38WideG9Centered1571818 centeredPureQuotaPairHit1858

theorem official_after_centered_pure_quota_pair_1858 :
    H3Exact ↔ Ends scopeAfterCenteredPureQuotaPair1858 :=
  official_after_p38_wide_g9_centered157_1818.trans
    ((all_iff_ends.symm.trans (afterHit_iff centered_pure_quota_pair_valid_1858)).trans all_iff_ends)

/-- Both points, not merely arithmetical candidates, enter the old residual
and cannot enter the new residual. -/
theorem centered_pure_quota_pair_nonempty_cut_1858 :
    (Strict 32 50 90 ∧ scopeAfterP38WideG9Centered1571818 32 50 90 ∧
      Cap scopeAfterP38WideG9Centered1571818 32 50 90 ∧ ¬ scopeAfterCenteredPureQuotaPair1858 32 50 90) ∧
    (Strict 34 50 100 ∧ scopeAfterP38WideG9Centered1571818 34 50 100 ∧
      Cap scopeAfterP38WideG9Centered1571818 34 50 100 ∧ ¬ scopeAfterCenteredPureQuotaPair1858 34 50 100) := by
  obtain ⟨h32,p32,c32⟩ := centered32_native_current_live1858
  obtain ⟨h34,p34,c34⟩ := centered34_native_current_live1858
  exact ⟨⟨h32,p32,c32,fun h => h.2.2 (Or.inl rfl)⟩,
    ⟨h34,p34,c34,fun h => h.2.2 (Or.inr rfl)⟩⟩

#print axioms centered_pure_quota_pair_valid_1858
#print axioms official_after_centered_pure_quota_pair_1858
#print axioms centered_pure_quota_pair_nonempty_cut_1858
end RectangularH3.Backwards107

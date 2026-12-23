import GeneralS1ShortDirect1015
import P43FlatOfficial1015
namespace RectangularH3.Backwards107

def p44OfficialCutList1015 : List Scope := p43OfficialCutList1015 ++ [generalFirstExcessShortHit1015]
theorem p44_official_scope_exact_fold1015 :
    scopeAfterGeneralFirstExcessShort1015 = p44OfficialCutList1015.foldl afterHit full := rfl

theorem p44_official_flat_guard1015 {a b c : ℕ} (hs : Strict a b c) :
    ScopeRankTopGuard0711 scopeAfterGeneralFirstExcessShort1015 a b c ↔
      c=smallRankHigh0225 a b (expected a b c) ∧
      ∀ H ∈ p44OfficialCutList1015, ¬ H a b c := by
  constructor
  · rintro ⟨hp,ht⟩
    rw [p44_official_scope_exact_fold1015] at hp
    exact ⟨ht,(official_fold_no_hit1015 p44OfficialCutList1015 full hp).2⟩
  · rintro ⟨ht,hn⟩
    obtain ⟨hr,hE⟩ := strict_rank_range0143 hs
    have hc : Cap full a b c := rank_top_cap_any0225 hs hr hE rfl ht full
    refine ⟨?_,ht⟩
    rw [p44_official_scope_exact_fold1015, official_fold_iff_full_cap1015 hc]
    exact ⟨trivial,hn⟩

/-- A complete, exact residual obligation for the latest actual root.
This is equivalent to the official theorem, not a proof of the residual obligation. -/
def P44FlatRankTopInputs1015 : Prop :=
  ∀ a b c, Strict a b c →
    c=smallRankHigh0225 a b (expected a b c) →
    (∀ H ∈ p44OfficialCutList1015, ¬ H a b c) → GridSpan a b c (expected a b c)

theorem official_after_general_first_excess_short_iff_flat_rank_tops1015 :
    H3Exact ↔ P44FlatRankTopInputs1015 := by
  apply official_after_general_first_excess_short_iff_direct_rank_tops1015.trans
  constructor
  · intro h a b c hs ht hn
    exact h a b c hs ((p44_official_flat_guard1015 hs).mpr ⟨ht,hn⟩)
  · intro h a b c hs hg
    obtain ⟨ht,hn⟩ := (p44_official_flat_guard1015 hs).mp hg
    exact h a b c hs ht hn

#print axioms p44_official_scope_exact_fold1015
#print axioms p44_official_flat_guard1015
#print axioms official_after_general_first_excess_short_iff_flat_rank_tops1015
end RectangularH3.Backwards107

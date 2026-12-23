import FirstDeficitAllDirect1059
import P44FlatOfficial1015
namespace RectangularH3.Backwards107

def p45OfficialCutList1059 : List Scope := p44OfficialCutList1015 ++ [generalFirstExcessAllHit1059]
theorem p45_official_scope_exact_fold1059 :
    scopeAfterFirstDeficitAll1059 = p45OfficialCutList1059.foldl afterHit full := rfl

theorem p45_official_flat_guard1059 {a b c : ℕ} (hs : Strict a b c) :
    ScopeRankTopGuard0711 scopeAfterFirstDeficitAll1059 a b c ↔
      c=smallRankHigh0225 a b (expected a b c) ∧
      ∀ H ∈ p45OfficialCutList1059, ¬ H a b c := by
  constructor
  · rintro ⟨hp,ht⟩
    rw [p45_official_scope_exact_fold1059] at hp
    exact ⟨ht,(official_fold_no_hit1015 p45OfficialCutList1059 full hp).2⟩
  · rintro ⟨ht,hn⟩
    obtain ⟨hr,hE⟩ := strict_rank_range0143 hs
    have hc : Cap full a b c := rank_top_cap_any0225 hs hr hE rfl ht full
    refine ⟨?_,ht⟩
    rw [p45_official_scope_exact_fold1059, official_fold_iff_full_cap1015 hc]
    exact ⟨trivial,hn⟩

/-- A complete, exact residual obligation for the latest actual root.
This is equivalent to the official theorem, not a proof of the residual obligation. -/
def P45FlatRankTopInputs1059 : Prop :=
  ∀ a b c, Strict a b c →
    c=smallRankHigh0225 a b (expected a b c) →
    (∀ H ∈ p45OfficialCutList1059, ¬ H a b c) → GridSpan a b c (expected a b c)

theorem official_after_first_deficit_all_iff_flat_rank_tops1059 :
    H3Exact ↔ P45FlatRankTopInputs1059 := by
  apply official_after_first_deficit_all_iff_direct_rank_tops1059.trans
  constructor
  · intro h a b c hs ht hn
    exact h a b c hs ((p45_official_flat_guard1059 hs).mpr ⟨ht,hn⟩)
  · intro h a b c hs hg
    obtain ⟨ht,hn⟩ := (p45_official_flat_guard1059 hs).mp hg
    exact h a b c hs ht hn

#print axioms p45_official_scope_exact_fold1059
#print axioms p45_official_flat_guard1059
#print axioms official_after_first_deficit_all_iff_flat_rank_tops1059
end RectangularH3.Backwards107

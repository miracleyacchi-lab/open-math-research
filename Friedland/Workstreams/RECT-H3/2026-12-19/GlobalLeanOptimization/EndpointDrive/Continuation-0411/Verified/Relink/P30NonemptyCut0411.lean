import P28Live755640411
import Active75564NoMatchFlat0411
import GroupedWindow0411
import GroupedShiftCutP290411

namespace RectangularH3.Backwards107
theorem p30_grouped_new_rank_top_example0411 :
    Strict 7 55 64 ∧ expected 7 55 64=199 ∧
    64=smallRankHigh0225 7 55 199 ∧
    scopeAfterActiveShift0338 7 55 64 ∧ Cap scopeAfterActiveShift0338 7 55 64 ∧
    activeGroupedHit0411 7 55 64 ∧ ¬scopeAfterGroupedShift0411 7 55 64 := by
  obtain ⟨hs,hr,ht,hp,hcap⟩ := grouped_75564_p28_live0411
  have ha : ¬activePermutationHit0338 7 55 64 := no_active_75564_0411
  have hp29 : scopeAfterActiveShift0338 7 55 64 := ⟨hp,hcap,ha⟩
  have hg : activeGroupedHit0411 7 55 64 :=
    EarlyTransport46.grouped_hit_odd_t4_a7l10_0411 (m:=27) (by decide) (by decide)
  exact ⟨hs,hr,ht,hp29,fun hu hnext=>hcap hu hnext.1,hg,fun hc=>hc.2.2 hg⟩

#print axioms p30_grouped_new_rank_top_example0411
end RectangularH3.Backwards107

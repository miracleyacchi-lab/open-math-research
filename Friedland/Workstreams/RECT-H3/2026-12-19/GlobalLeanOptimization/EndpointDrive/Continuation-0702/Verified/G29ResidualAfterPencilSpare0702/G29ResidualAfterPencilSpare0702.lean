import OfficialAfterAllPencilSpare0243
import G29LatestResidualRelevant0115

namespace RectangularH3.Backwards107

/-- Exact scope needed by the current official endpoint after the all-axis
Pencil and Spare cut. -/
abbrev g29CheckedScope0702 := afterHit
  (afterHit (afterHit g29LatestResidual0024 centeredSevenPairedHit0115) bandCheapHit0158)
  allPencilSpareHit0243

theorem g29_in_scope_after_all_pencil_spare_0702 : g29CheckedScope0702 25 47 75 := by
  have hp : ¬ ShortPencil.Wide.Certified 25 47 75 := by decide
  have hs : ¬ Packet.Multi.Spare.Slice 25 47 75 (expected 25 47 75) := by
    rw [g29_fixed_rank_0024]
    change ¬ (47 * 75 ≤ 608 + (608 / 25) * L 47 75)
    decide
  have ht : ¬ Packet.Multi.Spare.Slice 47 25 75 (expected 25 47 75) := by
    rw [g29_fixed_rank_0024]
    change ¬ (25 * 75 ≤ 608 + (608 / 47) * L 25 75)
    decide
  have hn : ¬ allPencilSpareHit0243 25 47 75 :=
    fun h => h.elim hp (fun h' => h'.elim hs ht)
  exact ⟨⟨g29_fixed_still_residual_0115, g29_fixed_cap_0024 _, fun h => hn h.2⟩, g29_fixed_cap_0024 _, hn⟩

theorem g29_required_by_endpoint_0702 (h : Ends g29CheckedScope0702) :
    GridSpan 25 47 75 608 := by
  rw [← g29_fixed_rank_0024]
  exact h 25 47 75 g29_fixed_strict_0024
    g29_in_scope_after_all_pencil_spare_0702 (g29_fixed_cap_0024 _)

#print axioms g29_in_scope_after_all_pencil_spare_0702
#print axioms g29_required_by_endpoint_0702
end RectangularH3.Backwards107

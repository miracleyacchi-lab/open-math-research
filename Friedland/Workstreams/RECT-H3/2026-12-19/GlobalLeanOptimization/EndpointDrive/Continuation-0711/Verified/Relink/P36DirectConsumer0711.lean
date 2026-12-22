import Seven7717CutP350711
import P35DirectTopConsumer0711
import ScopeDirectRankBoxes0711
namespace RectangularH3.Backwards107

abbrev P36DirectGuard0711 := ScopeRankTopGuard0711 scopeAfterSeven77170711

theorem rank_step_recovery_p36_0711 : RankStepRecovery0225 scopeAfterSeven77170711 :=
  rank_step_recovery_after_hit0225 rank_step_recovery_p35_thin0711 valid_seven7717_0711

theorem official_p36_iff_direct_rank_tops0711 :
    H3Exact ↔ ScopeRankTopInputs0711 scopeAfterSeven77170711 :=
  official_after_seven7717_0711.trans
    (ends_iff_scope_rank_top0711 rank_step_recovery_p36_0711)

theorem p36_direct_guard_increment0711 {a b c : ℕ} (hs : Strict a b c) :
    P36DirectGuard0711 a b c ↔ P35DirectGuard0711 a b c ∧ ¬seven7717Hit0711 a b c :=
  scope_rank_top_guard_after_hit0711 hs

theorem official_p36_iff_direct_unbounded_and_boxes0711 :
    H3Exact ↔ DirectUnboundedInputs0711 P36DirectGuard0711 ∧
       DirectFiniteRankBoxInputs0711 scopeAfterSeven77170711 :=
  official_p36_iff_direct_rank_tops0711.trans
    (scope_rank_top_iff_direct_boxes0711 scopeAfterSeven77170711)

#print axioms rank_step_recovery_p36_0711
#print axioms official_p36_iff_direct_rank_tops0711
#print axioms p36_direct_guard_increment0711
#print axioms official_p36_iff_direct_unbounded_and_boxes0711
end RectangularH3.Backwards107

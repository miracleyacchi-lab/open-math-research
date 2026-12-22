import Five1014CutP360812
import P36DirectConsumer0711
namespace RectangularH3.Backwards107

theorem official_after_five1014_iff_direct_rank_tops0812 :
    H3Exact ↔ ScopeRankTopInputs0711 scopeAfterFive10140812 :=
  official_p36_iff_direct_rank_tops0711.trans
    (scope_rank_top_inputs_after_hit0711 valid_five1014_0812)

theorem five1014_direct_guard_increment0812 {a b c : ℕ} (hs : Strict a b c) :
    ScopeRankTopGuard0711 scopeAfterFive10140812 a b c ↔
      P36DirectGuard0711 a b c ∧ ¬five1014Hit0812 a b c :=
  scope_rank_top_guard_after_hit0711 hs

theorem official_after_five1014_iff_direct_boxes0812 :
    H3Exact ↔ DirectUnboundedInputs0711 (ScopeRankTopGuard0711 scopeAfterFive10140812) ∧
      DirectFiniteRankBoxInputs0711 scopeAfterFive10140812 :=
  official_after_five1014_iff_direct_rank_tops0812.trans
    (scope_rank_top_iff_direct_boxes0711 scopeAfterFive10140812)

#print axioms official_after_five1014_iff_direct_rank_tops0812
#print axioms five1014_direct_guard_increment0812
#print axioms official_after_five1014_iff_direct_boxes0812
end RectangularH3.Backwards107

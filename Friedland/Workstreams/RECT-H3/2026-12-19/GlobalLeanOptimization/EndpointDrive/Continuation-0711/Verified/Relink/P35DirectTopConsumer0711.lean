import P35DirectRecovery0711
import ScopeRankTopIncrement0711
namespace RectangularH3.Backwards107

abbrev P35DirectGuard0711 := ScopeRankTopGuard0711 scopeAfterGapTwoEven0615

theorem official_p35_iff_direct_rank_tops0711 :
    H3Exact ↔ ScopeRankTopInputs0711 scopeAfterGapTwoEven0615 :=
  official_after_gap_two_even_0615.trans
    (ends_iff_scope_rank_top0711 rank_step_recovery_p35_thin0711)

theorem p35_direct_guard_increment0711 {a b c : ℕ} (hs : Strict a b c) :
    P35DirectGuard0711 a b c ↔
      ScopeRankTopGuard0711 scopeAfterG9FullRankTop0615 a b c ∧
      ¬fiveGapTwoEvenHit0615 a b c :=
  scope_rank_top_guard_after_hit0711 hs

theorem p35_direct_guard_live0711 {a b c : ℕ} (hs : Strict a b c)
    (hg : ScopeRankTopGuard0711 scopeAfterG9FullRankTop0615 a b c)
    (ha : a ≠ 5) : P35DirectGuard0711 a b c := by
  apply (p35_direct_guard_increment0711 hs).mpr
  exact ⟨hg,fun ⟨_,_,h,_,_⟩ => ha h⟩

#print axioms official_p35_iff_direct_rank_tops0711
#print axioms p35_direct_guard_increment0711
#print axioms p35_direct_guard_live0711
end RectangularH3.Backwards107

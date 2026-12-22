import P27GlobalRankTop0338
import ReducedLeafInputs0013

namespace RectangularH3.Backwards107

/-- The original 13-leaf predicates are evaluated at the actual right
endpoint, not at the point before moving to that endpoint. -/
def p27RankTopGuard0338 (a b c : ℕ) : Prop :=
  scopeAfterNoncyclic79140258 a b c ∧
  c=smallRankHigh0225 a b (expected a b c)

abbrev P27RankTopLeafInputs0338 : Prop :=
  ReducedLeafInputs0013 p27RankTopGuard0338

theorem p27_all_rank_tops_iff_rank_top_leaves0338 :
    P27AllRankTopInputs0338 ↔ P27RankTopLeafInputs0338 := by
  constructor
  · intro h
    have step {a b c : ℕ} (hs : Strict a b c) (hg : p27RankTopGuard0338 a b c) :
        Goal a b c := by
      let r := expected a b c
      have hRange : 0<r ∧ r<a*b := strict_rank_range0143 hs
      have hwin := (strict_rank_window_all0258 hs.first hs.ordered₁
        hRange.1 hRange.2).mp ⟨hs,rfl⟩
      have hcap := rank_top_cap_any0225 hs hRange.1 hRange.2 rfl hg.2
        scopeAfterNoncyclic79140258
      have hcuts := (p27_rank_top_scope_exact0338 hs hRange.1 hRange.2 rfl hg.2).mp
        ⟨hg.1,hcap⟩
      have hg' := h a b r hs.first hs.ordered₁ hRange.1 hRange.2
        (hwin.1.trans hwin.2) (by rw [←hg.2]; exact hcuts)
      change GridSpan a b c r
      rwa [←hg.2] at hg'
    exact ⟨fun hs hg _ => step hs hg,
      fun hs hg _ => step hs hg,
      fun hs hg _ _ _ _ => step hs hg,
      fun hs hg _ _ _ => step hs hg,
      fun hs hg _ _ _ _ _ => step hs hg,
      fun hs hg _ _ _ _ _ _ => step hs hg,
      fun hs hg _ _ _ _ _ _ => step hs hg,
      fun hs hg _ _ _ _ _ _ _ => step hs hg,
      fun hs hg _ _ _ _ _ => step hs hg,
      fun hs hg _ _ _ _ _ _ _ => step hs hg,
      fun hs hg _ _ _ _ _ _ _ => step hs hg,
      fun hs hg _ _ _ _ _ _ => step hs hg,
      fun hs hg _ _ _ _ _ _ => step hs hg⟩
  · intro h a b r ha hb hr hE hne hcuts
    obtain ⟨hs,he⟩ := rank_top_window_strict0338 ha hb hr hE hne
    have hp := ((p27_rank_top_scope_exact0338 hs hr hE he rfl).mpr hcuts).1
    have hguard : p27RankTopGuard0338 a b (smallRankHigh0225 a b r) :=
      ⟨hp,by rw [he]⟩
    have hg := grid_of_reduced_leaf_inputs0013 h hs hguard
    rwa [he] at hg

theorem official_p27_iff_rank_top_leaves0338 :
    H3Exact ↔ P27RankTopLeafInputs0338 :=
  official_p27_iff_all_rank_tops0338.trans p27_all_rank_tops_iff_rank_top_leaves0338

#print axioms p27_all_rank_tops_iff_rank_top_leaves0338
#print axioms official_p27_iff_rank_top_leaves0338
end RectangularH3.Backwards107

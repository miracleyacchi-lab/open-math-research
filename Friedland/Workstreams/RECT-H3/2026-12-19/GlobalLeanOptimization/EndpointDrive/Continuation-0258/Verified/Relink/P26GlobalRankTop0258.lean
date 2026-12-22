import SmallDeficitP26Top0225
import P26RankTopCutList0258
namespace RectangularH3.Backwards107

/-- For all thirteen leaf geometries, select only a genuine arithmetic
    right endpoint. The complete 89 ancestor cut list remains literal. -/
def P26AllRankTopInputs0258 : Prop :=
  ∀ a b r : ℕ, 4≤a → a≤b → 0<r → r<a*b →
    smallRankLow0225 a b r≤smallRankHigh0225 a b r →
    (∀ hit ∈ p26OrderedHits0258, ¬hit a b (smallRankHigh0225 a b r)) →
    GridSpan a b (smallRankHigh0225 a b r) r

theorem strict_rank_window_all0258 {a b c r : ℕ} (ha : 4≤a) (hb : a≤b)
    (hr : 0<r) (hE : r<a*b) :
    (Strict a b c ∧ expected a b c=r) ↔
      smallRankLow0225 a b r≤c ∧ c≤smallRankHigh0225 a b r := by
  constructor
  · rintro ⟨hs,hc⟩
    obtain ⟨hl,hu⟩ := (small_deficit_plateau_interval0143 hs hr hE).mp hc
    exact ⟨max_le (by have := hs.ordered₂; omega) hl,
      le_min (by have := hs.upper; omega) hu⟩
  · rintro ⟨hl,hu⟩
    have hbc : b+1≤c := (le_max_left _ _).trans hl
    have hUc : c≤Upper a b-1 := hu.trans (min_le_left _ _)
    have hs : Strict a b c := ⟨ha,hb,by omega,by omega⟩
    exact ⟨hs,(small_deficit_plateau_interval0143 hs hr hE).mpr
      ⟨(le_max_right _ _).trans hl,hu.trans (min_le_right _ _)⟩⟩

/-- Global exact reduction, not an assertion that the remaining inputs are
    inhabited. Both ordinary P26 endpoints and Cap-only removals are
    recovered by the actual 89 accepted Valid proofs. -/
theorem official_p26_iff_all_rank_tops0258 :
    H3Exact ↔ P26AllRankTopInputs0258 := by
  constructor
  · intro h a b r ha hb hr hE hne hcuts
    obtain ⟨hs,hR⟩ := (strict_rank_window_all0258 ha hb hr hE
      (c:=smallRankHigh0225 a b r)).mpr ⟨hne,le_rfl⟩
    have hq := (p26_rank_top_scope_exact0258 hs hr hE hR rfl).mpr hcuts
    have hg := official_after_lower_odd_boundary0225.mp h a b
      (smallRankHigh0225 a b r) hs hq.1 hq.2
    change GridSpan a b (smallRankHigh0225 a b r)
      (expected a b (smallRankHigh0225 a b r)) at hg
    rwa [hR] at hg
  · intro h
    apply official_after_lower_odd_boundary0225.mpr
    intro a b c hs _ _
    let r := expected a b c
    have hRange : 0<r ∧ r<a*b := strict_rank_range0143 hs
    obtain ⟨hl,hu⟩ := (strict_rank_window_all0258 hs.first hs.ordered₁
      hRange.1 hRange.2).mp ⟨hs,rfl⟩
    apply grid_from_rank_top_under_cuts0225 rank_step_recovery_p26_0225
      hs hRange.1 hRange.2 (rfl : expected a b c=r)
    intro hp hcap
    obtain ⟨hsTop,hRTop⟩ := (strict_rank_window_all0258 hs.first hs.ordered₁
      hRange.1 hRange.2 (c:=smallRankHigh0225 a b r)).mpr ⟨hl.trans hu,le_rfl⟩
    have hcuts := (p26_rank_top_scope_exact0258 hsTop hRange.1 hRange.2 hRTop rfl).mp ⟨hp,hcap⟩
    exact h a b r hs.first hs.ordered₁ hRange.1 hRange.2 (hl.trans hu) hcuts

#print axioms strict_rank_window_all0258
#print axioms official_p26_iff_all_rank_tops0258
end RectangularH3.Backwards107

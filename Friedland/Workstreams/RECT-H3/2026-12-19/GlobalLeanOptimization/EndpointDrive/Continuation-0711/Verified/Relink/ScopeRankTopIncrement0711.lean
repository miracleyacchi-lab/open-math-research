import SmallDeficitCanonical0225
namespace RectangularH3.Backwards107

/-- No enumerated cut-list: the actual Scope at a true right endpoint. -/
def ScopeRankTopGuard0711 (P : Scope) (a b c : ℕ) : Prop :=
  P a b c ∧ c = smallRankHigh0225 a b (expected a b c)

def ScopeRankTopInputs0711 (P : Scope) : Prop :=
  ∀ a b c, Strict a b c → ScopeRankTopGuard0711 P a b c → Goal a b c

theorem scope_rank_top_guard_after_hit0711 {P hit : Scope} {a b c : ℕ}
    (hs : Strict a b c) :
    ScopeRankTopGuard0711 (afterHit P hit) a b c ↔
      ScopeRankTopGuard0711 P a b c ∧ ¬hit a b c := by
  constructor
  · rintro ⟨⟨hp,_,hn⟩,ht⟩
    exact ⟨⟨hp,ht⟩,hn⟩
  · rintro ⟨⟨hp,ht⟩,hn⟩
    obtain ⟨hr,hE⟩ := strict_rank_range0143 hs
    exact ⟨⟨hp,rank_top_cap_any0225 hs hr hE rfl ht P,hn⟩,ht⟩

theorem ends_iff_scope_rank_top0711 {P : Scope}
    (hrec : RankStepRecovery0225 P) : Ends P ↔ ScopeRankTopInputs0711 P := by
  constructor
  · intro h a b c hs ⟨hp,ht⟩
    obtain ⟨hr,hE⟩ := strict_rank_range0143 hs
    exact h a b c hs hp (rank_top_cap_any0225 hs hr hE rfl ht P)
  · intro h a b c hs _ _
    obtain ⟨hr,hE⟩ := strict_rank_range0143 hs
    apply grid_from_rank_top_under_cuts0225 hrec hs hr hE rfl
    intro hp _
    obtain ⟨_,hsTop,hRTop⟩ := small_deficit_rank_plateau_endpoint0143 hs hr hE rfl
    change Strict a b (smallRankHigh0225 a b (expected a b c)) at hsTop
    change expected a b (smallRankHigh0225 a b (expected a b c)) = expected a b c at hRTop
    have htop : smallRankHigh0225 a b (expected a b c) =
        smallRankHigh0225 a b (expected a b (smallRankHigh0225 a b (expected a b c))) := by rw [hRTop]
    have hg := h a b (smallRankHigh0225 a b (expected a b c)) hsTop ⟨hp,htop⟩
    change GridSpan a b (smallRankHigh0225 a b (expected a b c))
      (expected a b (smallRankHigh0225 a b (expected a b c))) at hg
    rwa [hRTop] at hg

theorem scope_rank_top_inputs_after_hit0711 {P hit : Scope} (hv : Valid hit) :
    ScopeRankTopInputs0711 P ↔ ScopeRankTopInputs0711 (afterHit P hit) := by
  constructor
  · intro h a b c hs hg
    exact h a b c hs ((scope_rank_top_guard_after_hit0711 hs).mp hg).1
  · intro h a b c hs hg
    by_cases hh : hit a b c
    · exact hv hs hh
    · exact h a b c hs ((scope_rank_top_guard_after_hit0711 hs).mpr ⟨hg,hh⟩)

#print axioms scope_rank_top_guard_after_hit0711
#print axioms ends_iff_scope_rank_top0711
#print axioms scope_rank_top_inputs_after_hit0711
end RectangularH3.Backwards107

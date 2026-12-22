import RankTopCutList0258

namespace RectangularH3.Backwards107

/-- A list of genuine right-endpoint obligations, with exactly the
original cut predicates and the original rank window. -/
def OrderedRankTopInputs0338 (hits : List Scope) : Prop :=
  ∀ a b r : ℕ, 4≤a → a≤b → 0<r → r<a*b →
    smallRankLow0225 a b r≤smallRankHigh0225 a b r →
    (∀ hit ∈ hits, ¬hit a b (smallRankHigh0225 a b r)) →
    GridSpan a b (smallRankHigh0225 a b r) r

theorem rank_top_window_strict0338 {a b r : ℕ}
    (ha : 4≤a) (hb : a≤b) (hr : 0<r) (hE : r<a*b)
    (hne : smallRankLow0225 a b r≤smallRankHigh0225 a b r) :
    Strict a b (smallRankHigh0225 a b r) ∧
    expected a b (smallRankHigh0225 a b r)=r := by
  have hlo : b+1≤smallRankHigh0225 a b r :=
    (le_max_left _ _).trans hne
  have hup : smallRankHigh0225 a b r≤Upper a b-1 := min_le_left _ _
  have hUpPos : 0<Upper a b := by
    unfold Upper
    have h1 : 0<a-1 := by omega
    have h2 : 0<b-1 := by omega
    exact Nat.mul_pos h1 h2
  have hs : Strict a b (smallRankHigh0225 a b r) :=
    ⟨ha,hb,by omega,by omega⟩
  refine ⟨hs,(small_deficit_plateau_interval0143 hs hr hE).mpr ?_⟩
  exact ⟨(le_max_right _ _).trans hne,min_le_right _ _⟩

/-- A Valid cut can be appended without reopening the previous geometric
proofs.  Its own GridSpan proof is actually consumed. -/
theorem ordered_rank_top_append_iff0338 (hits : List Scope) {hit : Scope}
    (hv : Valid hit) :
    OrderedRankTopInputs0338 hits ↔ OrderedRankTopInputs0338 (hits ++ [hit]) := by
  constructor
  · intro h a b r ha hb hr hE hne hcuts
    exact h a b r ha hb hr hE hne (fun q hq => hcuts q (List.mem_append_left _ hq))
  · intro h a b r ha hb hr hE hne hcuts
    by_cases hh : hit a b (smallRankHigh0225 a b r)
    · obtain ⟨hs,he⟩ := rank_top_window_strict0338 ha hb hr hE hne
      have hg := hv hs hh
      change GridSpan a b (smallRankHigh0225 a b r)
        (expected a b (smallRankHigh0225 a b r)) at hg
      rwa [he] at hg
    · apply h a b r ha hb hr hE hne
      intro q hq
      rcases List.mem_append.mp hq with hp | hp
      · exact hcuts q hp
      · have he : q=hit := List.mem_singleton.mp hp
        subst q
        exact hh

theorem ordered_cut_fold_append0338 (hits : List Scope) (hit : Scope) :
    (hits ++ [hit]).foldl afterHit full = afterHit (hits.foldl afterHit full) hit := by
  rw [List.foldl_append]
  rfl

theorem ordered_rank_top_scope_exact0338 {a b c r : ℕ}
    (hs : Strict a b c) (hr : 0<r) (hE : r<a*b) (hc : expected a b c=r)
    (htop : c=smallRankHigh0225 a b r) (hits : List Scope) :
    ((hits.foldl afterHit full) a b c ∧ Cap (hits.foldl afterHit full) a b c) ↔
      ∀ hit ∈ hits, ¬hit a b c := by
  have hf := rank_top_foldl_scope_iff0258 hs hr hE hc htop full hits
  have hCap := rank_top_cap_any0225 hs hr hE hc htop (hits.foldl afterHit full)
  simpa [hCap,full] using hf

#print axioms ordered_rank_top_append_iff0338
#print axioms ordered_cut_fold_append0338
#print axioms ordered_rank_top_scope_exact0338
end RectangularH3.Backwards107

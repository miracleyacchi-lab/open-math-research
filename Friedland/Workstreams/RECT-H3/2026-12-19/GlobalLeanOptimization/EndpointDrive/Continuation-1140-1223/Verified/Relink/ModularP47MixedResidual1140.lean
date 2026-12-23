module
public import ModularP47FlatGuard1140
public section
namespace RectangularH3.Backwards107

/-- Instantiates the accepted full mixed proof on the literal canonical P47
residual domain, retaining its 110 ancestors and their Cap. This does not
assert that the full P47 official chain has yet been ported. -/
theorem modular_p47_mixed_residual1140 :
    Ends scopeAfterFive5101059 ↔ Ends (afterHit scopeAfterFive5101059 mixedShortHit0853) :=
  modular_mixed_cut1059 scopeAfterFive5101059

def P47MixedModuleFlatInputs1140 : Prop :=
  ∀ a b c : ℕ, Strict a b c →
    c = smallRankHigh0225 a b (expected a b c) →
    (∀ H ∈ p47ActualCutList1059, ¬ H a b c) →
    ¬ mixedShortHit0853 a b c →
    GridSpan a b c (expected a b c)

theorem modular_p47_mixed_flat_iff1140 :
    P47ModuleFlatInputs1140 ↔ P47MixedModuleFlatInputs1140 := by
  constructor
  · intro h a b c hs ht hn _
    exact (modular_p47_flat_guard_iff1140.mpr h) a b c hs
      ((p47_direct_rank_top_guard_iff_no_hit1059 hs).mpr ⟨ht, hn⟩)
  · intro h
    apply modular_p47_flat_guard_iff1140.mp
    intro a b c hs hg
    obtain ⟨ht, hn⟩ := (p47_direct_rank_top_guard_iff_no_hit1059 hs).mp hg
    by_cases hh : mixedShortHit0853 a b c
    · exact valid_mixed_short1015 hs hh
    · exact h a b c hs ht hn hh

#print axioms modular_p47_mixed_residual1140
#print axioms modular_p47_mixed_flat_iff1140
end RectangularH3.Backwards107

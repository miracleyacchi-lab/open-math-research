import AllBreakMixedTop1059
namespace RectangularH3.Backwards107

/-- Larger native mixed gate: allow any original ledger at the exact top,
not just a common four-owner palette. -/
def mixedShortTopHit1059 : ℕ → ℕ → ℕ → Prop := fun a b c =>
  let R:=expected a b c
  let top:=min (Upper a b-1) (R*L a b/(a*b-R))
  mixedShortHit0853 a b top

theorem mixed_break_top_implies_native1059 {a b c : ℕ}
    (h : mixedBreakTopHit1059 a b c) : mixedShortTopHit1059 a b c := by
  obtain ⟨pal,hp⟩:=h
  exact mixed_short_of_all_phase1015 (all_phase_mixed_of_break_rows1059 hp)

theorem mixed_canonical_top_implies_native1059 {a b c : ℕ}
    (h : mixedCanonicalBreakTopHit1059 a b c) : mixedShortTopHit1059 a b c :=
  mixed_break_top_implies_native1059 ⟨_,h⟩

theorem mixed_native_true_top_iff1059 {a b c : ℕ}
    (ht : c=min (Upper a b-1) (expected a b c*L a b/(a*b-expected a b c))) :
    mixedShortTopHit1059 a b c ↔ mixedShortHit0853 a b c := by
  unfold mixedShortTopHit1059
  dsimp only
  rw [←ht]

theorem valid_mixed_native_top1059 :
    ∀ {a b c : ℕ}, Strict a b c → mixedShortTopHit1059 a b c →
      GridSpan a b c (expected a b c) := by
  intro a b c hs h
  obtain ⟨hr,hE⟩ := strict_rank_range0143 hs
  apply small_deficit_grid_from_unchanged_rank_top0143 hs hr hE rfl
  let R:=expected a b c
  let top:=min (Upper a b-1) (R*L a b/(a*b-R))
  have hg : GridSpan a b top (expected a b top) := grid_of_mixed_short_hit1015 h
  obtain ⟨x,y,z,hspan⟩:=hg
  exact ⟨fun t i=>((x t i).val : ℂ),fun t j=>((y t j).val : ℂ),
    fun t k=>((z t k).val : ℂ),hspan⟩

/-- This single cut includes the pointwise native gate as well as both
breakpoint sufficient gates, without asserting their converse. -/
def mixedNativeOrTopHit1059 : ℕ → ℕ → ℕ → Prop := fun a b c =>
  mixedShortHit0853 a b c ∨ mixedShortTopHit1059 a b c

theorem valid_mixed_native_or_top1059 :
    ∀ {a b c : ℕ}, Strict a b c → mixedNativeOrTopHit1059 a b c →
      GridSpan a b c (expected a b c) := by
  intro a b c hs h
  rcases h with hp | ht
  · exact grid_of_mixed_short_hit1015 hp
  · exact valid_mixed_native_top1059 hs ht

#print axioms mixed_break_top_implies_native1059
#print axioms mixed_canonical_top_implies_native1059
#print axioms mixed_native_true_top_iff1059
#print axioms valid_mixed_native_top1059
#print axioms valid_mixed_native_or_top1059
end RectangularH3.Backwards107

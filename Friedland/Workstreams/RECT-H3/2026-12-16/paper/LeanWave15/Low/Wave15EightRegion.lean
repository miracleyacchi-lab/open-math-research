import Wave15EightAfterFour

namespace RectangularH3.SubmissionWave15
open ShortPlateau SubmissionWave14
private theorem pick_seed8 {b u : ℕ}
    (h : (b,u)∈shortEightOpen → GridSpan 8 b (b+u) (expected 8 b (b+u))) (hm : (b,u)∈seedEightList) :
    GridSpan 8 b (b+u) (expected 8 b (b+u)) := by
  simp only [seedEightList,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at hm
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals first
    | exact h (by decide)
    | exact grid_of_complex span_8_10_13
    | exact Boundary.Matching.grid_of_cover (⟨by decide,by decide,by decide,by decide⟩)
        (by unfold Boundary.Matching.Covers Boundary.Matching.Gate Boundary.Matching.maxOwners L expected; decide)

/-- Only seeds with the same gap and width parity, at most the actual width,
can be invoked by the exact plateau reduction. -/
theorem short_eight_selected {b c : ℕ} (h : Strict 8 b c) (hc : c≤L 8 b)
    (need : ∀ v, v≤b → v%2=b%2 → (v,c-b)∈shortEightOpen →
      GridSpan 8 v (v+(c-b)) (expected 8 v (v+(c-b)))) :
    GridSpan 8 b c (expected 8 b c) := by
  by_cases hd : c=L 8 b
  · exact ShortJoint.diagonal_all (by decide) (by have := h.ordered₁; omega) hd
  let u := c-b
  have hu : 0<u := by have := h.ordered₂; dsimp [u]; omega
  have hg : u+2<8 := by
    have := h.ordered₂
    unfold L at hc hd
    dsimp [u]
    omega
  have hC : c=b+u := by have := h.ordered₂; dsimp [u]; omega
  rw [hC]
  apply ShortPlateau.all_widths_direct_bounded hg h.ordered₁
  · intro e t he hp ht hs
    dsimp only
    intro hB hR
    change SpanAt 8 (exactStart 8 u e t) (exactStart 8 u e t+u)
    rcases seed_eight_bound hu hg he ht hs hR with h8 | hlist
    · let v := exactStart 8 u e t
      have hS := short_strict_of_gap (by decide : 4≤8)
        (exactStart_ge (e:=e) (u:=u) (t:=t) (by omega)) hu hg
      change v≤9 at h8
      by_cases hV : v=9
      · rw [show exactStart 8 u e t=9 from hV] at hS ⊢
        exact G59.complex_of_grid (Binary.grid_band_8_9_10_20 hS (by omega) (by omega))
      · exact G59.complex_of_grid (grid_through_eight 8 _ _ hS (by omega))
    · apply G59.complex_of_grid
      refine pick_seed8 ?_ hlist
      change exactStart 8 u e t ≤ b at hB
      exact need _ hB (by unfold exactStart; omega)
  · intro w hw hs hp
    unfold SpanAt
    rw [hs,show w+2+u=w+u+2 by omega]
    exact G59.short_width_two (by decide) hw (by omega) (by omega) hp


/-- The third short gap now has no width bound on the odd parity.
This result uses no pending witness or unproved rank hypothesis. -/
theorem eight_region_four {b c : ℕ} (hs : Strict 8 b c) (hc : c ≤ L 8 b)
    (h : (c-b=1 → b<32) ∧ (c-b=2 → b<28) ∧ (c-b=3 → b<24 ∨ b%2=1)) :
    GridSpan 8 b c (expected 8 b c) := by
  apply short_eight_selected hs hc
  intro v hv hp hm
  generalize hu : c-b = u at hm ⊢
  simp only [shortEightOpen,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at hm
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact QuotientBinary.seed_8_13_15
  · exact QuotientBinary.seed_8_15_16
  · exact QuotientBinary.seed_8_16_20
  · exact QuotientBinary.seed_8_23_26
  all_goals omega

#print axioms short_eight_selected
#print axioms eight_region_four
end RectangularH3.SubmissionWave15

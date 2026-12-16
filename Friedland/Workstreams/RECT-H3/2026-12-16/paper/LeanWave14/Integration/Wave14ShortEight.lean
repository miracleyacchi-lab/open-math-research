import CriticalLiftG59
import Wave14EightArithmetic
import Wave14ReadyEight
import ShortBoundedWidth
import MatchingCovers

namespace RectangularH3.SubmissionWave14
open ShortPlateau

def shortEightOpen : List (ℕ × ℕ) :=
  [(13,2),(15,1),(16,4),(23,3),(24,3),(28,2),(29,2),(32,1),(33,1)]

abbrev ShortEightRemaining : Prop :=
  ∀ b u, (b,u)∈shortEightOpen → GridSpan 8 b (b+u) (expected 8 b (b+u))

private theorem seed8_dispatch (h : ShortEightRemaining) {b u : ℕ} (hm : (b,u)∈seedEightList) :
    GridSpan 8 b (b+u) (expected 8 b (b+u)) := by
  simp only [seedEightList,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at hm
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals first
    | exact h _ _ (by decide)
    | exact grid_of_complex span_8_10_13
    | exact Boundary.Matching.grid_of_cover (⟨by decide,by decide,by decide,by decide⟩)
        (by unfold Boundary.Matching.Covers Boundary.Matching.Gate Boundary.Matching.maxOwners L expected; decide)

theorem short_eight_of_nine (h9 : ShortEightRemaining)
    {b c : ℕ} (h : Strict 8 b c) (hc : c≤L 8 b) :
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
  · intro e t he _ ht hs
    dsimp only
    intro _ hR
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
    · exact G59.complex_of_grid (seed8_dispatch h9 hlist)
  · intro w hw hs hp
    unfold SpanAt
    rw [hs,show w+2+u=w+u+2 by omega]
    exact G59.short_width_two (by decide) hw (by omega) (by omega) hp

theorem short_eight_necessity (h : H3Exact) : ShortEightRemaining := by
  intro b u hm
  apply exact_iff_grid.mp h
  simp only [shortEightOpen,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at hm
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨by decide,by decide,by decide,by decide⟩

#print axioms short_eight_of_nine
#print axioms short_eight_necessity
end RectangularH3.SubmissionWave14

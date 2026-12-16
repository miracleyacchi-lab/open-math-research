import CriticalLiftG59
import ShortBoundedWidth
import SmallSeedArithmetic
import MatchingCovers

/-! For a=11: exact width reduction. The finite tests concern only the
integer partition; every terminal matching branch uses an existing genuine
tangent construction, not numerical evidence for a rank. -/
namespace RectangularH3.SubmissionWave15
open ShortPlateau Boundary.Matching

def residual11 : List (ℕ × ℕ) :=
  [(11,1),(11,2),(11,3),(11,4),(11,5),(11,6),(11,7),(11,8),(12,1),(12,2),(12,4),(12,6),(12,7),(12,8),(13,2),(14,1),(14,4),(15,3),(15,4),(15,7),(16,2),(17,2),(18,1),(18,4),(19,3),(20,2),(20,5),(21,1),(22,7),(23,2),(24,1),(24,3),(24,8),(25,5),(27,1),(28,2),(29,6),(32,1),(32,5),(34,3),(35,4),(37,7),(42,2),(42,6),(45,3),(45,5),(46,4),(69,1),(80,2),(93,3),(106,1),(114,4),(137,2),(147,5),(192,3),(215,1),(240,6),(351,4),(418,2)]

private theorem budget11 :
    ∀ (u : Fin 9) (i : Fin 2), 0 < u.val →
      expected 11 (11+i.val) (11+i.val+u.val) ≤ 65 := by decide +kernel

set_option maxHeartbeats 3200000 in
private theorem route11 :
    ∀ (u : Fin 9) (i : Fin 2) (t : Fin 66),
      let e := 11+i.val
      let w := exactStart 11 u.val e t.val
      0 < u.val → t.val ≤ expected 11 e (e+u.val) → 0 < slope 11 e u.val t.val →
      expected 11 w (w+u.val) = t.val+11*firstTick (11*D 11 u.val*J 11 u.val)
        (2*e+J 11 u.val) (slope 11 e u.val t.val).toNat →
      (w,u.val)∈residual11 ∨ Covers 11 w (w+u.val) := by
  unfold Covers Gate maxOwners
  decide +kernel

theorem short11_filtered {b c : ℕ} (hs : Strict 11 b c) (hc : c≤L 11 b)
    (need : ∀ v, v≤b → v%2=b%2 → (v,c-b)∈residual11 →
      GridSpan 11 v (v+(c-b)) (expected 11 v (v+(c-b)))) :
    GridSpan 11 b c (expected 11 b c) := by
  by_cases hd : c=L 11 b
  · exact ShortJoint.diagonal_all (by decide) (by have := hs.ordered₁; omega) hd
  let u := c-b
  have hu : 0<u := by have := hs.ordered₂; dsimp [u]; omega
  have hg : u+2<11 := by
    have := hs.ordered₂
    unfold L at hc hd
    dsimp [u]
    omega
  have hC : c=b+u := by have := hs.ordered₂; dsimp [u]; omega
  rw [hC]
  apply all_widths_direct_bounded hg hs.ordered₁
  · intro e t he hp ht hpos
    dsimp only
    intro hB hR
    change exactStart 11 u e t ≤ b at hB
    change SpanAt 11 (exactStart 11 u e t) (exactStart 11 u e t+u)
    have E : ∃ i : Fin 2, e=11+i.val := by
      rcases he with rfl | rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    obtain ⟨i,rfl⟩ := E
    let u' : Fin 9 := ⟨u,by omega⟩
    have hmax : t ≤ 65 := ht.trans (budget11 u' i hu)
    apply G59.complex_of_grid
    rcases route11 u' i ⟨t,by omega⟩ hu ht hpos hR with hmem | gate
    · exact need _ hB (by unfold exactStart; omega) hmem
    · exact grid_of_cover (short_strict_of_gap (by decide) (exactStart_ge (by omega)) hu hg) gate
  · intro w hw hstep hp
    unfold SpanAt
    rw [hstep,show w+2+u=w+u+2 by omega]
    exact G59.short_width_two (by decide) hw (by omega) (by omega) hp

#print axioms short11_filtered
end RectangularH3.SubmissionWave15

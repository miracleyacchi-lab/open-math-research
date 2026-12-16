import CriticalLiftG59
import ShortBoundedWidth
import SmallSeedArithmetic
import MatchingCovers

/-! For a=12: exact width reduction. The finite tests concern only the
integer partition; every terminal matching branch uses an existing genuine
tangent construction, not numerical evidence for a rank. -/
namespace RectangularH3.SubmissionWave15
open ShortPlateau Boundary.Matching

def residual12 : List (ℕ × ℕ) :=
  [(12,1),(12,3),(12,4),(12,5),(12,6),(12,7),(12,8),(12,9),(13,2),(13,4),(13,5),(13,6),(13,7),(13,8),(13,9),(14,1),(15,1),(15,2),(15,4),(16,1),(16,2),(16,5),(17,1),(17,3),(17,6),(18,3),(18,7),(19,4),(19,8),(20,1),(20,4),(20,9),(21,3),(21,5),(22,3),(22,5),(23,2),(24,2),(24,6),(25,1),(25,4),(25,6),(26,1),(26,4),(28,3),(29,3),(30,7),(31,2),(31,5),(31,7),(32,1),(33,1),(36,4),(40,3),(41,6),(42,2),(43,2),(45,1),(46,8),(49,5),(50,5),(56,4),(57,4),(62,3),(63,3),(66,2),(67,2),(68,7),(69,1),(69,7),(70,1),(88,6),(89,6),(105,5),(106,5),(119,4),(120,4),(130,3),(131,3),(138,2),(139,2),(143,1),(144,1)]

private theorem budget12 :
    ∀ (u : Fin 10) (i : Fin 2), 0 < u.val →
      expected 12 (12+i.val) (12+i.val+u.val) ≤ 77 := by decide +kernel

set_option maxHeartbeats 3200000 in
private theorem route12 :
    ∀ (u : Fin 10) (i : Fin 2) (t : Fin 78),
      let e := 12+i.val
      let w := exactStart 12 u.val e t.val
      0 < u.val → t.val ≤ expected 12 e (e+u.val) → 0 < slope 12 e u.val t.val →
      expected 12 w (w+u.val) = t.val+12*firstTick (12*D 12 u.val*J 12 u.val)
        (2*e+J 12 u.val) (slope 12 e u.val t.val).toNat →
      (w,u.val)∈residual12 ∨ Covers 12 w (w+u.val) := by
  unfold Covers Gate maxOwners
  decide +kernel

theorem short12_filtered {b c : ℕ} (hs : Strict 12 b c) (hc : c≤L 12 b)
    (need : ∀ v, v≤b → v%2=b%2 → (v,c-b)∈residual12 →
      GridSpan 12 v (v+(c-b)) (expected 12 v (v+(c-b)))) :
    GridSpan 12 b c (expected 12 b c) := by
  by_cases hd : c=L 12 b
  · exact ShortJoint.diagonal_all (by decide) (by have := hs.ordered₁; omega) hd
  let u := c-b
  have hu : 0<u := by have := hs.ordered₂; dsimp [u]; omega
  have hg : u+2<12 := by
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
    change exactStart 12 u e t ≤ b at hB
    change SpanAt 12 (exactStart 12 u e t) (exactStart 12 u e t+u)
    have E : ∃ i : Fin 2, e=12+i.val := by
      rcases he with rfl | rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    obtain ⟨i,rfl⟩ := E
    let u' : Fin 10 := ⟨u,by omega⟩
    have hmax : t ≤ 77 := ht.trans (budget12 u' i hu)
    apply G59.complex_of_grid
    rcases route12 u' i ⟨t,by omega⟩ hu ht hpos hR with hmem | gate
    · exact need _ hB (by unfold exactStart; omega) hmem
    · exact grid_of_cover (short_strict_of_gap (by decide) (exactStart_ge (by omega)) hu hg) gate
  · intro w hw hstep hp
    unfold SpanAt
    rw [hstep,show w+2+u=w+u+2 by omega]
    exact G59.short_width_two (by decide) hw (by omega) (by omega) hp

#print axioms short12_filtered
end RectangularH3.SubmissionWave15

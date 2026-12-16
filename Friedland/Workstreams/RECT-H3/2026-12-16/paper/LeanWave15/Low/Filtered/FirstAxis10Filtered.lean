import CriticalLiftG59
import ShortBoundedWidth
import SmallSeedArithmetic
import MatchingCovers

/-! For a=10: exact width reduction. The finite tests concern only the
integer partition; every terminal matching branch uses an existing genuine
tangent construction, not numerical evidence for a rank. -/
namespace RectangularH3.SubmissionWave15
open ShortPlateau Boundary.Matching

def residual10 : List (ℕ × ℕ) :=
  [(10,1),(10,3),(10,4),(10,7),(11,1),(11,2),(11,3),(11,4),(11,6),(12,6),(14,1),(14,2),(14,4),(14,5),(15,2),(15,3),(15,4),(16,3),(19,1),(21,2),(23,3),(25,4),(27,5),(28,1),(29,6),(31,7),(33,2),(34,2),(41,3),(42,3),(48,1),(49,1),(54,4),(55,4),(70,2),(71,2),(91,5),(92,5),(132,3),(133,3),(153,1),(154,1)]

private theorem budget10 :
    ∀ (u : Fin 8) (i : Fin 2), 0 < u.val →
      expected 10 (10+i.val) (10+i.val+u.val) ≤ 54 := by decide +kernel

set_option maxHeartbeats 3200000 in
private theorem route10 :
    ∀ (u : Fin 8) (i : Fin 2) (t : Fin 55),
      let e := 10+i.val
      let w := exactStart 10 u.val e t.val
      0 < u.val → t.val ≤ expected 10 e (e+u.val) → 0 < slope 10 e u.val t.val →
      expected 10 w (w+u.val) = t.val+10*firstTick (10*D 10 u.val*J 10 u.val)
        (2*e+J 10 u.val) (slope 10 e u.val t.val).toNat →
      (w,u.val)∈residual10 ∨ Covers 10 w (w+u.val) := by
  unfold Covers Gate maxOwners
  decide +kernel

theorem short10_filtered {b c : ℕ} (hs : Strict 10 b c) (hc : c≤L 10 b)
    (need : ∀ v, v≤b → v%2=b%2 → (v,c-b)∈residual10 →
      GridSpan 10 v (v+(c-b)) (expected 10 v (v+(c-b)))) :
    GridSpan 10 b c (expected 10 b c) := by
  by_cases hd : c=L 10 b
  · exact ShortJoint.diagonal_all (by decide) (by have := hs.ordered₁; omega) hd
  let u := c-b
  have hu : 0<u := by have := hs.ordered₂; dsimp [u]; omega
  have hg : u+2<10 := by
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
    change exactStart 10 u e t ≤ b at hB
    change SpanAt 10 (exactStart 10 u e t) (exactStart 10 u e t+u)
    have E : ∃ i : Fin 2, e=10+i.val := by
      rcases he with rfl | rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    obtain ⟨i,rfl⟩ := E
    let u' : Fin 8 := ⟨u,by omega⟩
    have hmax : t ≤ 54 := ht.trans (budget10 u' i hu)
    apply G59.complex_of_grid
    rcases route10 u' i ⟨t,by omega⟩ hu ht hpos hR with hmem | gate
    · exact need _ hB (by unfold exactStart; omega) hmem
    · exact grid_of_cover (short_strict_of_gap (by decide) (exactStart_ge (by omega)) hu hg) gate
  · intro w hw hstep hp
    unfold SpanAt
    rw [hstep,show w+2+u=w+u+2 by omega]
    exact G59.short_width_two (by decide) hw (by omega) (by omega) hp

#print axioms short10_filtered
end RectangularH3.SubmissionWave15

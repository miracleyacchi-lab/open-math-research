import CriticalLiftG59
import ShortBoundedWidth
import SmallSeedArithmetic
import MatchingCovers

/-! For a=9: exact width reduction. The finite tests concern only the
integer partition; every terminal matching branch uses an existing genuine
tangent construction, not numerical evidence for a rank. -/
namespace RectangularH3.SubmissionWave15
open ShortPlateau Boundary.Matching

def residual9 : List (ℕ × ℕ) :=
  [(9,1),(9,3),(9,5),(9,6),(10,2),(10,4),(10,5),(10,6),(11,1),(12,1),(12,2),(15,1),(15,2),(16,4),(18,1),(18,3),(21,5),(25,2),(25,3),(25,4),(51,1),(63,2),(85,3),(104,1),(143,4),(198,2)]

private theorem budget9 :
    ∀ (u : Fin 7) (i : Fin 2), 0 < u.val →
      expected 9 (9+i.val) (9+i.val+u.val) ≤ 44 := by decide +kernel

set_option maxHeartbeats 3200000 in
private theorem route9 :
    ∀ (u : Fin 7) (i : Fin 2) (t : Fin 45),
      let e := 9+i.val
      let w := exactStart 9 u.val e t.val
      0 < u.val → t.val ≤ expected 9 e (e+u.val) → 0 < slope 9 e u.val t.val →
      expected 9 w (w+u.val) = t.val+9*firstTick (9*D 9 u.val*J 9 u.val)
        (2*e+J 9 u.val) (slope 9 e u.val t.val).toNat →
      (w,u.val)∈residual9 ∨ Covers 9 w (w+u.val) := by
  unfold Covers Gate maxOwners
  decide +kernel

theorem short9_filtered {b c : ℕ} (hs : Strict 9 b c) (hc : c≤L 9 b)
    (need : ∀ v, v≤b → v%2=b%2 → (v,c-b)∈residual9 →
      GridSpan 9 v (v+(c-b)) (expected 9 v (v+(c-b)))) :
    GridSpan 9 b c (expected 9 b c) := by
  by_cases hd : c=L 9 b
  · exact ShortJoint.diagonal_all (by decide) (by have := hs.ordered₁; omega) hd
  let u := c-b
  have hu : 0<u := by have := hs.ordered₂; dsimp [u]; omega
  have hg : u+2<9 := by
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
    change exactStart 9 u e t ≤ b at hB
    change SpanAt 9 (exactStart 9 u e t) (exactStart 9 u e t+u)
    have E : ∃ i : Fin 2, e=9+i.val := by
      rcases he with rfl | rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    obtain ⟨i,rfl⟩ := E
    let u' : Fin 7 := ⟨u,by omega⟩
    have hmax : t ≤ 44 := ht.trans (budget9 u' i hu)
    apply G59.complex_of_grid
    rcases route9 u' i ⟨t,by omega⟩ hu ht hpos hR with hmem | gate
    · exact need _ hB (by unfold exactStart; omega) hmem
    · exact grid_of_cover (short_strict_of_gap (by decide) (exactStart_ge (by omega)) hu hg) gate
  · intro w hw hstep hp
    unfold SpanAt
    rw [hstep,show w+2+u=w+u+2 by omega]
    exact G59.short_width_two (by decide) hw (by omega) (by omega) hp

#print axioms short9_filtered
end RectangularH3.SubmissionWave15

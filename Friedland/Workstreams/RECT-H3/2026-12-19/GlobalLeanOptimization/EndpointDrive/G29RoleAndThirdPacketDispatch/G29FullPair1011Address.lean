import G29FullPair1011Coverage
import G29FullPair1011MaskRead

namespace RectangularH3.External.G29.FullPair1011
set_option maxHeartbeats 1500000

theorem missingLocal_bound (s : Fin 2) : missingLocal s < 608 := by
  unfold missingLocal
  split <;> decide

theorem skipCell_bounds (s : Fin 2) (i : Fin 607) :
    skipCell s i < 608 ∧ skipCell s i ≠ missingLocal s := by
  have hi := i.isLt
  unfold skipCell
  split <;> omega

theorem skipCell_injective (s : Fin 2) : Function.Injective (skipCell s) := by
  intro i j h
  apply Fin.ext
  unfold skipCell at h
  split at h <;> split at h <;> omega

theorem skipCell_exists (s : Fin 2) (q : Fin 608) (hn : q.val ≠ missingLocal s) :
    ∃ i : Fin 607, skipCell s i=q.val := by
  by_cases h : q.val < missingLocal s
  · have hl := missingLocal_bound s
    refine ⟨⟨q.val,by omega⟩,by simp [skipCell,h]⟩
  · have hq := q.isLt
    let i : Fin 607 := ⟨q.val-1,by omega⟩
    refine ⟨i,?_⟩
    have hi : ¬ i.val < missingLocal s := by dsimp [i]; omega
    rw [skipCell,if_neg hi]
    dsimp [i]
    omega

theorem physAxis_injective (s : Fin 2) : Function.Injective (physAxis s) := by
  intro u v h
  unfold physAxis at h
  split at h <;> split at h <;> simp_all
  all_goals omega

theorem physAxis_keep (s : Fin 2) (i : Nat) :
    physAxis s i < 9*s.val ∨ 9*s.val+9 ≤ physAxis s i := by
  have hs := s.isLt
  unfold physAxis
  split
  · rename_i h
    have hev : s.val = 1 := congrArg Fin.val h.1
    omega
  · rename_i h
    by_cases hg : s.val=0
    · omega
    · have h1 : s = 1 := Fin.ext (by omega)
      have hi : ¬i<9 := fun hi => h ⟨h1,hi⟩
      omega

theorem physAxis_le (s : Fin 2) (i : Nat) : physAxis s i ≤ i+9 := by
  unfold physAxis
  split <;> omega

theorem physAxis_pair_injective (s : Fin 2) {u v : Nat}
    (hx : physAxis s (u/38) = physAxis s (v/38))
    (hy : physAxis s (u%38) = physAxis s (v%38)) : u=v := by
  have hx' := physAxis_injective s hx
  have hy' := physAxis_injective s hy
  omega

#print axioms skipCell_exists
#print axioms physAxis_keep
#print axioms physAxis_pair_injective
end RectangularH3.External.G29.FullPair1011

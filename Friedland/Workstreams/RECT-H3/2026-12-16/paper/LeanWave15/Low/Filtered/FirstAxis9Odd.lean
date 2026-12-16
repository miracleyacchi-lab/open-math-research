import FirstAxis9Filtered
import B9Band9_10_20

namespace RectangularH3.SubmissionWave15

/-- The first four residual entries are at width nine, hence already certified. -/
theorem short9_noBase {b c : ℕ} (hs : Strict 9 b c) (hc : c≤L 9 b)
    (need : ∀ v, v≤b → v%2=b%2 → (v,c-b)∈residual9.drop 4 →
      GridSpan 9 v (v+(c-b)) (expected 9 v (v+(c-b)))) :
    GridSpan 9 b c (expected 9 b c) := by
  apply short9_filtered hs hc
  intro v hv hp hm
  change (v,c-b)∈(9,1)::(9,3)::(9,5)::(9,6)::residual9.drop 4 at hm
  rcases List.mem_cons.mp hm with h | h
  · obtain ⟨rfl,hg⟩ := Prod.mk.inj h
    rw [hg]; exact Binary.grid_band_9_9_10_20 (by constructor <;> decide) (by decide) (by decide)
  rcases List.mem_cons.mp h with h | h
  · obtain ⟨rfl,hg⟩ := Prod.mk.inj h
    rw [hg]; exact Binary.grid_band_9_9_10_20 (by constructor <;> decide) (by decide) (by decide)
  rcases List.mem_cons.mp h with h | h
  · obtain ⟨rfl,hg⟩ := Prod.mk.inj h
    rw [hg]; exact Binary.grid_band_9_9_10_20 (by constructor <;> decide) (by decide) (by decide)
  rcases List.mem_cons.mp h with h | h
  · obtain ⟨rfl,hg⟩ := Prod.mk.inj h
    rw [hg]; exact Binary.grid_band_9_9_10_20 (by constructor <;> decide) (by decide) (by decide)
  exact need v hv hp h

private theorem avoid_odd_six :
    (residual9.drop 4).all (fun j => decide (j.2=6 → j.1%2≠1)) = true := by
  decide +kernel

/-- Infinite family. No external certificates or missing seeds are assumed. -/
theorem short9_odd_six {b : ℕ} (hb : 9≤b) (hp : b%2=1) :
    GridSpan 9 b (b+6) (expected 9 b (b+6)) := by
  apply short9_noBase (ShortPlateau.short_strict_of_gap (by decide) hb (by decide) (by decide))
    (by unfold L; omega)
  intro v _ he hm
  have hne := of_decide_eq_true (List.all_eq_true.mp avoid_odd_six _ hm)
  exact False.elim (hne (by simp) (he.trans hp))

#print axioms short9_noBase
#print axioms short9_odd_six
end RectangularH3.SubmissionWave15

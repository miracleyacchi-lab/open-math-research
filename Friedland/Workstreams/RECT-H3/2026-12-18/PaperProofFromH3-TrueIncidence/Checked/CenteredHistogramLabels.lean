import CenteredHistogram
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace RectangularH3.Centered.Histogram
open Finset
open scoped BigOperators
variable {m e : ℕ}

def padded (place : Fin m ↪ Fin e) (w : Fin m → ℕ) (j : Fin e) : ℕ :=
  ∑ i, if place i = j then w i else 0

theorem padded_hit (place : Fin m ↪ Fin e) (w : Fin m → ℕ) (i : Fin m) :
    padded place w (place i) = w i := by
  unfold padded
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    rw [if_neg (fun he => h (place.injective he))]
  · simp

theorem padded_miss (place : Fin m ↪ Fin e) (w : Fin m → ℕ) (j : Fin e)
    (hj : ∀ i, place i ≠ j) : padded place w j = 0 := by
  simp [padded, hj]

/-- Positive thresholds can be checked on the true labels before slot assignment. -/
theorem above_padded (place : Fin m ↪ Fin e) (w : Fin m → ℕ) (t : ℕ) (ht : 0 < t) :
    above (padded place w) t = (above w t).map place := by
  classical
  ext j
  rw [mem_above, Finset.mem_map]
  constructor
  · intro h
    by_cases hit : ∃ i, place i = j
    · obtain ⟨i,rfl⟩ := hit
      exact ⟨i,mem_above.mpr (padded_hit place w i ▸ h),rfl⟩
    · have he : padded place w j = 0 := padded_miss place w j (fun i e => hit ⟨i,e⟩)
      omega
  · rintro ⟨i,hi,rfl⟩
    rw [padded_hit]
    exact mem_above.mp hi

def paddedCount (e : ℕ) (w : Fin m → ℕ) (t : ℕ) : ℕ :=
  if t = 0 then e else (above w t).card

theorem padded_count (place : Fin m ↪ Fin e) (w : Fin m → ℕ) (t : ℕ) :
    (above (padded place w) t).card = paddedCount e w t := by
  by_cases h : t = 0
  · subst t
    simp [above,paddedCount]
  · rw [above_padded place w t (Nat.pos_of_ne_zero h), Finset.card_map, paddedCount, if_neg h]

/-- For packed loads, the exact slot-capacity condition can be given purely
in terms of the two masks' original indexed label weights. -/
theorem capacity_of_label_histograms {n K : ℕ}
    (p : Fin m ↪ Fin e) (q : Fin n ↪ Fin e) (w : Fin m → ℕ) (z : Fin n → ℕ)
    (hp : Monotone (padded p w)) (hq : Antitone (padded q z))
    (h : ∀ t ≤ K+1, paddedCount e w t + paddedCount e z (K+1-t) ≤ e) :
    ∀ i, padded p w i + padded q z i ≤ K := by
  apply (opposite_iff _ _ hp hq).2
  intro t ht
  simpa only [padded_count] using h t ht

#print axioms capacity_of_label_histograms
end RectangularH3.Centered.Histogram

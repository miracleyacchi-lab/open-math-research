import CenteredRectangleCapAudit
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace RectangularH3.Centered.Histogram
open Finset
open scoped BigOperators

def momentBound (e m W T t : Nat) : Nat :=
  if t=0 then e else if W<t then 0 else if t≤1 then m else min m (T/(t-1))

theorem paddedCount_le_momentBound {m e W T t : Nat}
    (w : Fin m → Nat) (hw : ∀ i, w i ≤ W)
    (hs : (∑ i, (w i-1)) ≤ T) :
    paddedCount e w t ≤ momentBound e m W T t := by
  by_cases ht : t=0
  · simp [paddedCount,momentBound,ht]
  simp only [paddedCount,momentBound,if_neg ht]
  by_cases hW : W<t
  · rw [if_pos hW, above_card_eq_zero w W t hw hW]
  simp only [if_neg hW]
  split_ifs with h1
  · exact above_card_bound w t
  apply le_min (above_card_bound w t)
  have hpos : 0<t-1 := by omega
  apply (Nat.le_div_iff_mul_le hpos).mpr
  have h : (∑ i ∈ above w t, (t-1)) ≤ (∑ i ∈ above w t, (w i-1)) :=
    Finset.sum_le_sum (fun i hi => Nat.sub_le_sub_right (mem_above.mp hi) 1)
  rw [Finset.sum_const, Nat.nsmul_eq_mul] at h
  have hh : (∑ i ∈ above w t, (w i-1)) ≤ ∑ i, (w i-1) :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ (above w t))
  exact h.trans (hh.trans hs)

/-- Only numerical dimension and moment bounds are checked; no permutation,
slot matching, or packet-specific histogram is used. -/
theorem paddedCount_of_momentBounds {m n e W Z TW TZ K : Nat}
    (w : Fin m → Nat) (z : Fin n → Nat)
    (hw : ∀ i, w i ≤ W) (hz : ∀ i, z i ≤ Z)
    (hsw : (∑ i, (w i-1)) ≤ TW) (hsz : (∑ i, (z i-1)) ≤ TZ)
    (bound : ∀ t ≤ K+1, momentBound e m W TW t +
       momentBound e n Z TZ (K+1-t) ≤ e) :
    ∀ t ≤ K+1, paddedCount e w t + paddedCount e z (K+1-t) ≤ e := by
  intro t ht
  exact (Nat.add_le_add (paddedCount_le_momentBound w hw hsw)
    (paddedCount_le_momentBound z hz hsz)).trans (bound t ht)

#print axioms paddedCount_of_momentBounds
end RectangularH3.Centered.Histogram

import SliceLift

/-!
# One arithmetic check selects every equal-count slice witness

The old search over t is not needed. If a formula admits any common number of
owners per slice, the largest feasible t works. The symbolic inequality
below is checked once and calls the actual simultaneous tangent proof.
-/

namespace RectangularH3

def sliceCount (a b t : Nat) : Nat :=
  (a-t)*(b-t)+t

def sliceOwners (a c r : Nat) : Nat :=
  min a (r/c)

theorem sliceCount_anti {a b s t : Nat} (hst : s ≤ t) (hta : t ≤ a)
    (hab : a ≤ b) : sliceCount a b t ≤ sliceCount a b s := by
  let d := t-s
  have hs : t = s+d := by omega
  have ha : a-s = (a-t)+d := by omega
  have hb : b-s = (b-t)+d := by omega
  have hsq : d ≤ d*d := by
    by_cases h : d = 0
    · simp [h]
    · simpa only [one_mul] using Nat.mul_le_mul_right d (show 1 ≤ d by omega)
  have hl : (a-t)*(b-t)+d*d ≤ ((a-t)+d)*((b-t)+d) := by
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_add]
    omega
  unfold sliceCount
  rw [ha,hb]
  omega

theorem slice_budget_iff {a b c r : Nat} (hab : a ≤ b) (hc : 0 < c) :
    (∃ t, t ≤ a ∧ c*t ≤ r ∧ sliceCount a b t ≤ r) ↔
      sliceCount a b (sliceOwners a c r) ≤ r := by
  constructor
  · rintro ⟨t,hta,hslots,ht⟩
    have hrt : t ≤ r/c := (Nat.le_div_iff_mul_le hc).mpr (by rwa [Nat.mul_comm])
    exact (sliceCount_anti (le_min hta hrt) (min_le_left ..) hab).trans ht
  · intro hm
    let t := sliceOwners a c r
    have hta : t ≤ a := min_le_left .. 
    have htq : t ≤ r/c := min_le_right ..
    have ht : t*c ≤ r := (Nat.le_div_iff_mul_le hc).mp htq
    exact ⟨t,hta,by rwa [Nat.mul_comm],hm⟩

theorem grid_of_slice_budget {a b c r : Nat} (hab : a ≤ b) (hc : 0 < c)
    (h : sliceCount a b (sliceOwners a c r) ≤ r) : GridSpan a b c r := by
  obtain ⟨t,hta,hslots,hn⟩ := (slice_budget_iff hab hc).mpr h
  exact Boundary.rectangular_slices_grid hta (hta.trans hab) hslots (by
    unfold sliceCount at hn
    omega)

#print axioms sliceCount_anti
#print axioms slice_budget_iff
#print axioms grid_of_slice_budget

end RectangularH3

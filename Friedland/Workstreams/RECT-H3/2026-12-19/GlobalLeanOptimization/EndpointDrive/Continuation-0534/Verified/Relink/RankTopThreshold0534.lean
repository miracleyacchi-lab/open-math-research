import SmallDeficitCanonical0225
import SmallDeficitExactE0258

namespace RectangularH3.Backwards107
open scoped Nat

/-- A true rank top crosses a given third-axis threshold exactly
when its rank crosses the original ceiling at that threshold.
This is an exact integer comparison, not an enumeration. -/
theorem rank_top_threshold_iff0534 {a b r d : ℕ}
    (ha : 4≤a) (hb : a≤b) (hr : r<a*b)
    (hd : d≤Upper a b-1) :
    d≤smallRankHigh0225 a b r ↔ expected a b d≤r := by
  have hL : L a b+2=a+b := by unfold L; omega
  have hD : 0<L a b+d := by omega
  have he : 0<a*b-r := by omega
  have hab : a*b=r+(a*b-r) := by omega
  have hden : a+b+d-2=L a b+d := by omega
  change d≤min (Upper a b-1) (r*L a b/(a*b-r)) ↔ a*b*d ⌈/⌉ (a+b+d-2)≤r
  rw [hden, _root_.ceilDiv_le_iff_le_mul hD]
  have hmul : a*b*d=r*d+(a*b-r)*d := by
    calc a*b*d = (r+(a*b-r))*d := congrArg (·*d) hab
      _ = _ := Nat.add_mul _ _ _
  constructor
  · intro h
    have he0 := (Nat.le_div_iff_mul_le he).mp (h.trans (min_le_right _ _))
    rw [hmul,Nat.add_mul]
    rw [Nat.mul_comm d (a*b-r)] at he0
    rw [Nat.mul_comm (L a b) r,Nat.mul_comm d r]
    omega
  · intro h
    rw [hmul,Nat.add_mul,
      Nat.mul_comm (L a b) r,Nat.mul_comm d r] at h
    apply le_min hd
    apply (Nat.le_div_iff_mul_le he).mpr
    rw [Nat.mul_comm d (a*b-r)]
    omega

/-- For finite boxes A/B/C all three geometric thresholds lie in
the strict third-axis capacity. -/
theorem rank_top_box_thresholds0534 {a b : ℕ} (ha : 13≤a) (hb : a≤b) :
    L a b+5≤Upper a b-1 ∧ 2*L a b-5≤Upper a b-1 ∧
      L a b+b+1≤Upper a b-1 := by
  obtain ⟨hu,_⟩ := upper_offset0258 (by omega : 4≤a) hb
  have hL : L a b≤2*b-2 := by unfold L; omega
  have hAB : 13*b≤a*b := Nat.mul_le_mul_right _ ha
  omega

theorem rank_top_lower_leaf_boundary0534 {a b r : ℕ}
    (ha : 13≤a) (hb : a≤b) (hr : r<a*b) :
    L a b+5≤smallRankHigh0225 a b r ↔ expected a b (L a b+5)≤r :=
  rank_top_threshold_iff0534 (by omega) hb hr (rank_top_box_thresholds0534 ha hb).1

theorem rank_top_centered_upper_boundary0534 {a b r : ℕ}
    (ha : 13≤a) (hb : a≤b) (hr : r<a*b) :
    smallRankHigh0225 a b r+6≤2*L a b ↔ r<expected a b (2*L a b-5) := by
  have h := rank_top_threshold_iff0534 (by omega : 4≤a) hb hr
    (rank_top_box_thresholds0534 ha hb).2.1
  have hL : 2≤L a b := by unfold L; omega
  have hL' : 6≤2*L a b := by unfold L; omega
  omega

theorem rank_top_braid_projective_boundary0534 {a b r : ℕ}
    (ha : 13≤a) (hb : a≤b) (hr : r<a*b) :
    smallRankHigh0225 a b r≤L a b+b ↔ r<expected a b (L a b+b+1) := by
  have h := rank_top_threshold_iff0534 (by omega : 4≤a) hb hr
    (rank_top_box_thresholds0534 ha hb).2.2
  omega

#print axioms rank_top_threshold_iff0534
#print axioms rank_top_box_thresholds0534
#print axioms rank_top_lower_leaf_boundary0534
#print axioms rank_top_centered_upper_boundary0534
#print axioms rank_top_braid_projective_boundary0534
end RectangularH3.Backwards107

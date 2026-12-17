import MatchingSliceGeometry104
import ThirdGapCheckedGates101
import Mathlib.Tactic.Ring

namespace RectangularH3.EarlyTransport46
open scoped BigOperators Nat

/-- Reorder the three axes without changing the official coordinate grid or
the order in which its witness is chosen. -/
theorem grid_rotate_matching104 {a b c r : Nat} (h : GridSpan c a b r) :
    GridSpan a b c r := by
  have hp : c*a*b=a*b*c := by ac_rfl
  dsimp only [GridSpan] at h ⊢
  rw [hp] at h
  obtain ⟨z,x,y,hG⟩ := h
  refine ⟨x,y,z,?_⟩
  intro T
  obtain ⟨w,u,v,hw⟩ := hG fun k i j => T i j k
  refine ⟨u,v,w,?_⟩
  intro i j k
  rw [hw k i j]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The original linear positive budget buys exactly the meaningful
outside rectangle complement in the coupled matching method. -/
theorem matching_slice_budget104 {a b c r t : Nat} (hc : 2≤c)
    (ha : 2*t≤a) (hb : 2*t≤b) (hslots : c*t≤r) (hlab : 2≤a+b)
    (hr : r≤a*b) (hE : a*b-r≤t*(a+b-2)) :
    (a-t)*(b-t)-t*t≤r-2*t := by
  let A := a-t
  let B := b-t
  let L := a+b-2
  have hA : A+t=a := Nat.sub_add_cancel (by omega)
  have hB : B+t=b := Nat.sub_add_cancel (by omega)
  have hr' : 2*t≤r := (Nat.mul_le_mul_right t hc).trans hslots
  have ht : t*t≤A*B := Nat.mul_le_mul (by omega) (by omega)
  have hsum : A*B+t*L+2*t=a*b+t*t := calc
    _ = A*B+t*(L+2) := by rw [Nat.mul_add t L 2]; ac_rfl
    _ = A*B+t*(a+b) := by rw [show L+2=a+b by dsimp [L]; omega]
    _ = (A+t)*(B+t)+t*t := by rw [←hA,←hB]; ring
    _ = _ := by rw [hA,hB]
  change a*b-r≤t*L at hE
  change A*B-t*t≤r-2*t
  omega

/-- Actual GridSpan on the nonnegative canonical branch in which t owners per
slice fit, with the paper's linear rather than quadratic deficit budget. -/
theorem third_gap_canonical_matching_grid104 {a b t : Nat}
    (ha : 4≤a) (hab : a≤b) (hat : 2*t≤a)
    (hslots : (a+b+1)*t≤expected a b (a+b+1))
    (hE : a*b-expected a b (a+b+1)≤t*(a+b-2)) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  let c := a+b+1
  let r := expected a b c
  have hd : 0<a+b+c-2 := by dsimp [c]; omega
  have hr : r≤a*b := by
    dsimp only [r]
    rw [expected,ceilDiv_le_iff_le_mul hd,mul_comm (a+b+c-2)]
    exact Nat.mul_le_mul_left _ (by omega)
  apply grid_rotate_matching104
  have hc : 2≤c := by dsimp [c]; omega
  exact Boundary.rectangular_matching_slices104 hc hat (hat.trans hab) hslots
    (matching_slice_budget104 hc hat (hat.trans hab) hslots (by omega) hr hE)

/-- For the actual third critical rank, the canonical band always has
two disjoint t-wide marks in each of the first two axes. -/
theorem third_canonical_twice_lt104 {a b t : Nat} (ha : 4≤a) (hab : a≤b)
    (ht : t<a) (hlo : t*(a+b-2-t+1)≤a*b-expected a b (a+b+1)) :
    2*t<a := by
  let c := a+b+1
  let D := a+b+c-2
  let p := a*b
  let R := expected a b c
  have hD : 0<D := by dsimp [D,c]; omega
  have hc : 0<c := by dsimp [c]; omega
  have hDc : D<2*c := by dsimp [D,c]; omega
  have hR : R=(p*c) ⌈/⌉ D := rfl
  have hN : p*c≤D*R := (ceilDiv_le_iff_le_mul hD).mp hR.ge
  have hp : 0<p*c := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hc
  have hR0 : 0<R := by
    by_cases hz : R=0
    · simp only [hz,Nat.mul_zero] at hN
      omega
    · omega
  have hhalf : p<2*R := Nat.lt_of_mul_lt_mul_right (hN.trans_lt
    (calc D*R < (2*c)*R := Nat.mul_lt_mul_of_pos_right hDc hR0
          _ = (2*R)*c := by ac_rfl))
  have hbt : t*b≤t*(a+b-2-t+1) := Nat.mul_le_mul_left _ (by omega)
  change p<2*R at hhalf
  change t*(a+b-2-t+1)≤p-R at hlo
  have hp0 : 0<p := Nat.mul_pos (by omega) (by omega)
  have hE : 2*(p-R)<p := by omega
  by_contra! h
  have hprod : p≤2*(t*b) := calc
    _ ≤ (2*t)*b := Nat.mul_le_mul_right _ h
    _ = _ := by ac_rfl
  omega

/-- Canonical layer with enough labels to give t owners to every slice. -/
theorem third_gap_actual_canonical_nonnegative104 {a b t : Nat} (ha : 4≤a) (hab : a≤b)
    (ht : t<a) (hlo : t*(a+b-2-t+1)≤a*b-expected a b (a+b+1))
    (hslots : (a+b+1)*t≤expected a b (a+b+1))
    (hE : a*b-expected a b (a+b+1)≤t*(a+b-2)) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) :=
  third_gap_canonical_matching_grid104 ha hab (third_canonical_twice_lt104 ha hab ht hlo).le hslots hE

#print axioms third_gap_actual_canonical_nonnegative104
#print axioms grid_rotate_matching104
#print axioms matching_slice_budget104
#print axioms third_gap_canonical_matching_grid104
end RectangularH3.EarlyTransport46

import SliceLift
import ThirdGapCheckedGates101
import Mathlib.Tactic.Ring

namespace RectangularH3.EarlyTransport46
open scoped Nat

/-- Exact rank budget for equal independent slices: deficit has to satisfy
the quadratic f(t), not the linear positive budget tL. -/
theorem independent_slice_budget_iff104 {a b t r : Nat} (ht : t≤a) (hab : a≤b)
    (hb : 2≤b) (hr : t≤r) (hRab : r≤a*b) :
    (a-t)*(b-t)≤r-t ↔ a*b-r≤t*(a+b-2-t+1) := by
  let A := a-t
  let B := b-t
  let f := t*(a+b-2-t+1)
  let E := a*b-r
  have hA : A+t=a := Nat.sub_add_cancel ht
  have hB : B+t=b := Nat.sub_add_cancel (ht.trans hab)
  have hshape : (a+b-2-t+1)+1=A+B+t := by omega
  have hsum : A*B+f+t=a*b := by
    calc
      _ = A*B+t*((a+b-2-t+1)+1) := by dsimp only [f]; rw [Nat.mul_add t (a+b-2-t+1) 1,Nat.mul_one]; ac_rfl
      _ = A*B+t*(A+B+t) := by rw [hshape]
      _ = (A+t)*(B+t) := by ring
      _ = _ := by rw [hA,hB]
  change A*B≤r-t ↔ E≤f
  dsimp only [E]
  omega

private theorem third_expected_le_products104 {a b : Nat} (ha : 4≤a) (hab : a≤b) :
    expected a b (a+b+1)≤a*b := by
  have hd : 0<a+b+(a+b+1)-2 := by omega
  rw [expected,ceilDiv_le_iff_le_mul hd]
  calc
    a*b*(a+b+1) ≤ (a*b)*(a+b+(a+b+1)-2) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := Nat.mul_comm _ _

/-- Actual (not merely numerical) coverage of every third-gap independent
slice gate under the original expected rank and integer witness. -/
theorem third_gap_independent_slice_grid104 {a b t : Nat}
    (ha : 4≤a) (hab : a≤b) (ht : t≤a)
    (hslots : (a+b+1)*t≤expected a b (a+b+1))
    (hb : a*b-expected a b (a+b+1)≤t*(a+b-2-t+1)) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  have ht' : t≤(a+b+1)*t := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right t (by omega : 1≤a+b+1)
  exact Boundary.rectangular_slices_grid ht (ht.trans hab) hslots
    ((independent_slice_budget_iff104 ht hab (by omega) (ht'.trans hslots)
      (third_expected_le_products104 ha hab)).mpr hb)

/-- In a canonical layer, an independent sliced witness exists at the lower
end when E=f(s), or throughout the layer as soon as s+1 owners per slice fit. -/
theorem third_gap_canonical_independent_grid104 {a b s : Nat}
    (ha : 4≤a) (hab : a≤b) (hs : s<a)
    (hupper : a*b-expected a b (a+b+1)<(s+1)*(a+b-2-s))
    (hfit : ((a+b+1)*s≤expected a b (a+b+1) ∧
      a*b-expected a b (a+b+1)=s*(a+b-2-s+1)) ∨
      (a+b+1)*(s+1)≤expected a b (a+b+1)) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  rcases hfit with ⟨hfit,heq⟩ | hfit
  · exact third_gap_independent_slice_grid104 ha hab (by omega : s≤a) hfit (le_of_eq heq)
  · exact third_gap_independent_slice_grid104 ha hab (by omega : s+1≤a) hfit
      (by rw [show a+b-2-(s+1)+1=a+b-2-s by omega]; exact hupper.le)

#print axioms independent_slice_budget_iff104
#print axioms third_gap_independent_slice_grid104
#print axioms third_gap_canonical_independent_grid104
end RectangularH3.EarlyTransport46

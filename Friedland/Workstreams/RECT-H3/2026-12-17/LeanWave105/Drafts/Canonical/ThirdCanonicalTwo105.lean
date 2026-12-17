import ThirdCanonicalMatching104
import SmallCanonicalEnum105
import SixEightGapThree104
import FiveCanonicalTwoRoutes105
import SplitFin26
import SplitGridBridge26
import SplitLeaf26

namespace RectangularH3.EarlyTransport46
open scoped Nat
open Split26 SplitRoute26

/-- Exact finite roster for the low positive canonical t=2 layer with too
few labels for two full owners per receiver slice. The bound is analytic
and the tiny classification uses only the kernel. -/
theorem two_canonical_residual_exact105 {a b : Nat} (ha : 4≤a) (hab : a≤b)
    (hlo : 2*(a+b-2-2+1)≤a*b-expected a b (a+b+1))
    (hpos : a*b-expected a b (a+b+1)≤2*(a+b-2))
    (hneg : expected a b (a+b+1)<(a+b+1)*2) :
    TwoCanonicalCases105 a b := by
  let c := a+b+1
  let D := a+b+c-2
  let R := expected a b c
  have hD : 0<D := by dsimp [D,c]; omega
  have hR : R=(a*b*c) ⌈/⌉ D := rfl
  have hn : a*b*c≤D*R := (ceilDiv_le_iff_le_mul hD).mp hR.ge
  change R<c*2 at hneg
  have hprod : a*b<2*D := Nat.lt_of_mul_lt_mul_right (hn.trans_lt
    (calc D*R<D*(c*2) := Nat.mul_lt_mul_of_pos_left hneg hD
          _ = (2*D)*c := by ac_rfl))
  have hab8 : a<8 := by
    by_cases h : a<8
    · exact h
    · have hh : 8*b≤a*b := Nat.mul_le_mul_right _ (by omega)
      dsimp [D,c] at hprod
      omega
  have ha5 : 5≤a := by
    have h := third_canonical_twice_lt104 ha hab (by omega : 2<a) hlo
    omega
  have hb18 : b<18 := by
    have ha' : a=5 ∨ a=6 ∨ a=7 := by omega
    dsimp [D,c] at hprod
    rcases ha' with rfl|rfl|rfl <;> omega
  exact two_canonical_bounded105 ha5 hab8 hb18 hab hlo hpos hneg

/-- Genuine integer-grid resolution of every third-gap canonical t=2 case
with the stated linear budget, including all six residual thin shapes. -/
theorem third_gap_canonical_two_grid105 {a b : Nat} (ha : 4≤a) (hab : a≤b)
    (hlo : 2*(a+b-2-2+1)≤a*b-expected a b (a+b+1))
    (hpos : a*b-expected a b (a+b+1)≤2*(a+b-2)) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  by_cases hh : (a+b+1)*2≤expected a b (a+b+1)
  · exact third_gap_actual_canonical_nonnegative104 ha hab (by omega : 2<a) hlo hh hpos
  obtain ⟨rfl, h⟩ | ⟨rfl,h⟩ | ⟨rfl,rfl⟩ := two_canonical_residual_exact105 ha hab hlo hpos (by omega)
  · rcases h with rfl|rfl|rfl
    · exact grid_of_realized (route_sound small_realized route_5_14_20)
    · exact grid_of_realized (route_sound small_realized route_5_15_21)
    · exact grid_of_realized (route_sound small_realized route_5_16_22)
  · rcases h with rfl|rfl
    · exact third_gap_low_widths_6_104 9 (by decide) (by decide)
    · exact third_gap_low_widths_6_104 10 (by decide) (by decide)
  · exact third_gap_low_widths_7_104 8 (by decide) (by decide)

#print axioms two_canonical_residual_exact105
#print axioms third_gap_canonical_two_grid105
end RectangularH3.EarlyTransport46

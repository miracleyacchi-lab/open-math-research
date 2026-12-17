import ThirdCanonicalMatching104
import EightAllGapThree104
import ThirdDivisibleGrid104
import SmallCanonicalEnum105
import SevenCanonicalThreeLowRoutes105
import SevenCanonicalThreeHighRoutes105
import HigherCanonicalThreeRoutes105
import SplitFin26
import SplitGridBridge26
import SplitLeaf26

namespace RectangularH3.EarlyTransport46
open scoped Nat
open Split26 SplitRoute26

/-- Exact finite residual for the low positive t=3 layer at c=L+3.
Only the bounded arithmetic residue is enumerated; tensor rank is not. -/
theorem three_canonical_residual_exact105 {a b : Nat} (ha : 4≤a) (hab : a≤b)
    (hlo : 3*(a+b-2-3+1)≤a*b-expected a b (a+b+1))
    (hpos : a*b-expected a b (a+b+1)≤3*(a+b-2))
    (hneg : expected a b (a+b+1)<(a+b+1)*3) :
    ThreeCanonicalCases105 a b := by
  let c := a+b+1
  let D := a+b+c-2
  let R := expected a b c
  have hD : 0<D := by dsimp [D,c]; omega
  have hR : R=(a*b*c) ⌈/⌉ D := rfl
  have hn : a*b*c≤D*R := (ceilDiv_le_iff_le_mul hD).mp hR.ge
  change R<c*3 at hneg
  have hprod : a*b<3*D := Nat.lt_of_mul_lt_mul_right (hn.trans_lt
    (calc D*R<D*(c*3) := Nat.mul_lt_mul_of_pos_left hneg hD
          _ = (3*D)*c := by ac_rfl))
  have hab12 : a<12 := by
    by_cases h : a<12
    · exact h
    · have hh : 12*b≤a*b := Nat.mul_le_mul_right _ (by omega)
      dsimp [D,c] at hprod
      omega
  have ha7 : 7≤a := by
    have h := third_canonical_twice_lt104 ha hab (by omega : 3<a) hlo
    omega
  have hb39 : b<39 := by
    have ha' : a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 := by omega
    dsimp [D,c] at hprod
    rcases ha' with rfl|rfl|rfl|rfl|rfl <;> omega
  exact three_canonical_bounded105 ha7 hab12 hb39 hab hlo hpos hneg

private theorem seven_canonical_three_grid105 {b : Nat} (hlo : 27≤b) (hhi : b≤37) :
    GridSpan 7 b (7+b+1) (expected 7 b (7+b+1)) := by
  have h : b=27 ∨ b=28 ∨ b=29 ∨ b=30 ∨ b=31 ∨ b=32 ∨
    b=33 ∨ b=34 ∨ b=35 ∨ b=36 ∨ b=37 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact grid_of_realized (route_sound small_realized route_7_27_35)
  · exact grid_of_realized (route_sound small_realized route_7_28_36)
  · exact grid_of_realized (route_sound small_realized route_7_29_37)
  · exact grid_of_realized (route_sound small_realized route_7_30_38)
  · exact grid_of_realized (route_sound small_realized route_7_31_39)
  · exact grid_of_realized (route_sound small_realized route_7_32_40)
  · exact grid_of_realized (route_sound small_realized route_7_33_41)
  · exact grid_of_realized (route_sound small_realized route_7_34_42)
  · exact grid_of_realized (route_sound small_realized route_7_35_43)
  · exact grid_of_realized (route_sound small_realized route_7_36_44)
  · exact grid_of_realized (route_sound small_realized route_7_37_45)

/-- Genuine GridSpan for every allowed positive canonical t=3 dimension,
including all shapes not reached by the global matching method. -/
theorem third_gap_canonical_three_grid105 {a b : Nat} (ha : 4≤a) (hab : a≤b)
    (hlo : 3*(a+b-2-3+1)≤a*b-expected a b (a+b+1))
    (hpos : a*b-expected a b (a+b+1)≤3*(a+b-2)) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  by_cases hh : (a+b+1)*3≤expected a b (a+b+1)
  · exact third_gap_actual_canonical_nonnegative104 ha hab (by omega : 3<a) hlo hh hpos
  obtain ⟨rfl,hl,hu⟩ | ⟨rfl,hl,_⟩ | ⟨rfl,hl,hu⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ :=
    three_canonical_residual_exact105 ha hab hlo hpos (by omega)
  · exact seven_canonical_three_grid105 hl hu
  · exact third_gap_eight_all104 (by omega)
  · have h : b=13 ∨ b=14 ∨ b=15 ∨ b=16 := by omega
    rcases h with rfl|rfl|rfl|rfl
    · exact third_gap_divisible_grid104 (by decide) (by decide) (by decide)
    · exact grid_of_realized (route_sound small_realized route_9_14_24)
    · exact third_gap_divisible_grid104 (by decide) (by decide) (by decide)
    · exact grid_of_realized (route_sound small_realized route_9_16_26)
  · rcases h with rfl|rfl
    · exact grid_of_realized (route_sound small_realized route_10_12_23)
    · exact third_gap_divisible_grid104 (by decide) (by decide) (by decide)
  · rcases h with rfl|rfl
    · exact grid_of_realized (route_sound small_realized route_11_11_23)
    · exact grid_of_realized (route_sound small_realized route_11_12_24)

#print axioms three_canonical_residual_exact105
#print axioms third_gap_canonical_three_grid105
end RectangularH3.EarlyTransport46

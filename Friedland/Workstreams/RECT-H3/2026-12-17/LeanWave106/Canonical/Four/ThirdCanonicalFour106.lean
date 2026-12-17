import ThirdCanonicalLow105
import CanonicalFourEnum106
import ThirdDivisibleGrid104
import SplitFin26
import SplitGridBridge26
import SplitLeaf26
import CanonicalFourRoutes106_0
import CanonicalFourRoutes106_1
import CanonicalFourRoutes106_2
import CanonicalFourRoutes106_3
import CanonicalFourRoutes106_4
import CanonicalFourRoutes106_5
import CanonicalFourRoutes106_6
import CanonicalFourRoutes106_7
import CanonicalFourRoutes106_8
import CanonicalFourRoutes106_9
import CanonicalFourRoutes106_10
import CanonicalFourRoutes106_11

namespace RectangularH3.EarlyTransport46
open scoped Nat
open Split26 SplitRoute26

/-- True integer-grid witnesses for the entire exact finite shortage roster.
Each split-route result is realized by the original tangent-space theorem. -/
theorem four_canonical_thin_grid106 {a b : Nat} (hcase : FourCanonicalCases106 a b) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  rcases hcase with ⟨rfl,hl,hu⟩|⟨rfl,hl,hu⟩|⟨rfl,hl,hu⟩|⟨rfl,hl,hu⟩|⟨rfl,hl,hu⟩|⟨rfl,hl,hu⟩|⟨rfl,hl,hu⟩
  · have h : b=44 ∨ b=45 ∨ b=46 ∨ b=47 ∨ b=48 ∨ b=49 ∨ b=50 ∨ b=51 ∨ b=52 ∨ b=53 ∨ b=54 ∨ b=55 ∨ b=56 ∨ b=57 ∨ b=58 ∨ b=59 ∨ b=60 ∨ b=61 ∨ b=62 ∨ b=63 ∨ b=64 ∨ b=65 ∨ b=66 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact grid_of_realized (route_sound small_realized route_9_44_54)
    · exact grid_of_realized (route_sound small_realized route_9_45_55)
    · exact grid_of_realized (route_sound small_realized route_9_46_56)
    · exact grid_of_realized (route_sound small_realized route_9_47_57)
    · exact grid_of_realized (route_sound small_realized route_9_48_58)
    · exact grid_of_realized (route_sound small_realized route_9_49_59)
    · exact grid_of_realized (route_sound small_realized route_9_50_60)
    · exact grid_of_realized (route_sound small_realized route_9_51_61)
    · exact grid_of_realized (route_sound small_realized route_9_52_62)
    · exact grid_of_realized (route_sound small_realized route_9_53_63)
    · exact grid_of_realized (route_sound small_realized route_9_54_64)
    · exact grid_of_realized (route_sound small_realized route_9_55_65)
    · exact grid_of_realized (route_sound small_realized route_9_56_66)
    · exact grid_of_realized (route_sound small_realized route_9_57_67)
    · exact grid_of_realized (route_sound small_realized route_9_58_68)
    · exact grid_of_realized (route_sound small_realized route_9_59_69)
    · exact grid_of_realized (route_sound small_realized route_9_60_70)
    · exact grid_of_realized (route_sound small_realized route_9_61_71)
    · exact grid_of_realized (route_sound small_realized route_9_62_72)
    · exact grid_of_realized (route_sound small_realized route_9_63_73)
    · exact grid_of_realized (route_sound small_realized route_9_64_74)
    · exact grid_of_realized (route_sound small_realized route_9_65_75)
    · exact grid_of_realized (route_sound small_realized route_9_66_76)
  · have h : b=26 ∨ b=27 ∨ b=28 ∨ b=29 ∨ b=30 ∨ b=31 ∨ b=32 ∨ b=33 ∨ b=34 ∨ b=35 ∨ b=36 ∨ b=37 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact grid_of_realized (route_sound small_realized route_10_26_37)
    · exact grid_of_realized (route_sound small_realized route_10_27_38)
    · exact grid_of_realized (route_sound small_realized route_10_28_39)
    · exact grid_of_realized (route_sound small_realized route_10_29_40)
    · exact grid_of_realized (route_sound small_realized route_10_30_41)
    · exact grid_of_realized (route_sound small_realized route_10_31_42)
    · exact grid_of_realized (route_sound small_realized route_10_32_43)
    · exact grid_of_realized (route_sound small_realized route_10_33_44)
    · exact grid_of_realized (route_sound small_realized route_10_34_45)
    · exact grid_of_realized (route_sound small_realized route_10_35_46)
    · exact grid_of_realized (route_sound small_realized route_10_36_47)
    · exact grid_of_realized (route_sound small_realized route_10_37_48)
  · have h : b=20 ∨ b=21 ∨ b=22 ∨ b=23 ∨ b=24 ∨ b=25 ∨ b=26 ∨ b=27 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact grid_of_realized (route_sound small_realized route_11_20_32)
    · exact third_gap_divisible_grid104 (by decide) (by decide) (by decide)
    · exact grid_of_realized (route_sound small_realized route_11_22_34)
    · exact grid_of_realized (route_sound small_realized route_11_23_35)
    · exact grid_of_realized (route_sound small_realized route_11_24_36)
    · exact grid_of_realized (route_sound small_realized route_11_25_37)
    · exact grid_of_realized (route_sound small_realized route_11_26_38)
    · exact grid_of_realized (route_sound small_realized route_11_27_39)
  · have h : b=17 ∨ b=18 ∨ b=19 ∨ b=20 ∨ b=21 ∨ b=22 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    · exact third_gap_divisible_grid104 (by decide) (by decide) (by decide)
    · exact grid_of_realized (route_sound small_realized route_12_18_31)
    · exact third_gap_divisible_grid104 (by decide) (by decide) (by decide)
    · exact grid_of_realized (route_sound small_realized route_12_20_33)
    · exact third_gap_divisible_grid104 (by decide) (by decide) (by decide)
    · exact grid_of_realized (route_sound small_realized route_12_22_35)
  · have h : b=15 ∨ b=16 ∨ b=17 ∨ b=18 ∨ b=19 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl
    · exact grid_of_realized (route_sound small_realized route_13_15_29)
    · exact grid_of_realized (route_sound small_realized route_13_16_30)
    · exact third_gap_divisible_grid104 (by decide) (by decide) (by decide)
    · exact grid_of_realized (route_sound small_realized route_13_18_32)
    · exact third_gap_divisible_grid104 (by decide) (by decide) (by decide)
  · have h : b=14 ∨ b=15 ∨ b=16 ∨ b=17 := by omega
    rcases h with rfl|rfl|rfl|rfl
    · exact grid_of_realized (route_sound small_realized route_14_14_29)
    · exact grid_of_realized (route_sound small_realized route_14_15_30)
    · exact grid_of_realized (route_sound small_realized route_14_16_31)
    · exact grid_of_realized (route_sound small_realized route_14_17_32)
  · have h : b=15 ∨ b=16 := by omega
    rcases h with rfl|rfl
    · exact grid_of_realized (route_sound small_realized route_15_15_31)
    · exact grid_of_realized (route_sound small_realized route_15_16_32)

/-- Literal coverage at the canonical fourth nonnegative layer. Matching
handles enough-slot data; exact thin bounds plus the true finite tensor
witnesses handle every one of the sixty other parameter pairs. -/
theorem third_gap_canonical_four_grid106 {a b : Nat} (ha : 4≤a) (hab : a≤b)
    (ht : 4<a)
    (hlo : 4*(a+b-2-4+1)≤a*b-expected a b (a+b+1))
    (hpos : a*b-expected a b (a+b+1)≤4*(a+b-2)) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  by_cases hs : (a+b+1)*4≤expected a b (a+b+1)
  · exact third_gap_actual_canonical_nonnegative104 ha hab ht hlo hs hpos
  have hs' : expected a b (a+b+1)<(a+b+1)*4 := by omega
  have H := third_canonical_thin_bounds105 ha hab ht hlo hs'
  apply four_canonical_thin_grid106
  exact (four_canonical_bounded_iff106 (by have := H.1; omega)
    (by have := H.2.1; omega) (by have := H.2.2.2; omega)).mp ⟨hab,hlo,hpos,hs'⟩

theorem third_gap_canonical_le_four_grid106 {a b t : Nat} (ha : 4≤a) (hab : a≤b)
    (ht : t<a) (ht4 : t≤4)
    (hlo : t*(a+b-2-t+1)≤a*b-expected a b (a+b+1))
    (hpos : a*b-expected a b (a+b+1)≤t*(a+b-2)) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  by_cases hh : t=4
  · subst t
    exact third_gap_canonical_four_grid106 ha hab ht hlo hpos
  exact third_gap_canonical_le_three_grid105 ha hab ht (by omega) hlo hpos

#print axioms four_canonical_thin_grid106
#print axioms third_gap_canonical_four_grid106
#print axioms third_gap_canonical_le_four_grid106
end RectangularH3.EarlyTransport46

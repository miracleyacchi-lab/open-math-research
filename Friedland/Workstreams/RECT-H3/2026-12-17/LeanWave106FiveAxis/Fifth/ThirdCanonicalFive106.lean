import FifthEnum106
import ThirdDivisibleGrid104
import ThirdCanonicalThin105
import SplitFin26
import SplitGridBridge26
import SplitLeaf26
import FifthPrefixGridA11B85W106
import FifthPrefixGridA11B93W106
import FifthPrefixGridA11B94W106
import FifthPrefixGridA12B44W106
import FifthPrefixGridA12B52W106
import FifthSplit106_0
import FifthSplit106_1
import FifthSplit106_2
import FifthSplit106_3
import FifthSplit106_4
import FifthSplit106_5
import FifthSplit106_6
import FifthSplit106_7
import FifthSplit106_8
import FifthSplit106_9
import FifthSplit106_Extra
namespace RectangularH3.EarlyTransport46
open scoped Nat
open Split26 SplitRoute26
/-- Actual integer-grid witnesses for the finite fifth-layer shortage roster. -/
theorem fifth_thin_grid106 {a b : Nat} (hcase : FifthCases106 a b) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  rcases hcase with ⟨rfl,hl,hu⟩|⟨rfl,hl,hu⟩|⟨rfl,hl,hu⟩|⟨rfl,hl,hu⟩|⟨rfl,hl,hu⟩|⟨rfl,hl,hu⟩|⟨rfl,hl,hu⟩|⟨rfl,hl,hu⟩|⟨rfl,hl,hu⟩
  · have h : b=65 ∨ b=66 ∨ b=67 ∨ b=68 ∨ b=69 ∨ b=70 ∨ b=71 ∨ b=72 ∨ b=73 ∨ b=74 ∨ b=75 ∨ b=76 ∨ b=77 ∨ b=78 ∨ b=79 ∨ b=80 ∨ b=81 ∨ b=82 ∨ b=83 ∨ b=84 ∨ b=85 ∨ b=86 ∨ b=87 ∨ b=88 ∨ b=89 ∨ b=90 ∨ b=91 ∨ b=92 ∨ b=93 ∨ b=94 ∨ b=95 ∨ b=96 ∨ b=97 ∨ b=98 ∨ b=99 ∨ b=100 ∨ b=101 ∨ b=102 ∨ b=103 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact grid_of_realized (route_sound small_realized route_11_65_77)
    · exact grid_of_realized (route_sound small_realized route_11_66_78)
    · exact grid_of_realized (route_sound small_realized route_11_67_79)
    · exact grid_of_realized (route_sound small_realized route_11_68_80)
    · exact grid_of_realized (route_sound small_realized route_11_69_81)
    · exact grid_of_realized (route_sound small_realized route_11_70_82)
    · exact grid_of_realized (route_sound small_realized route_11_71_83)
    · exact grid_of_realized (route_sound small_realized route_11_72_84)
    · exact grid_of_realized (route_sound small_realized route_11_73_85)
    · exact grid_of_realized (route_sound small_realized route_11_74_86)
    · exact grid_of_realized (route_sound small_realized route_11_75_87)
    · exact grid_of_realized (route_sound small_realized route_11_76_88)
    · exact grid_of_realized (route_sound small_realized route_11_77_89)
    · exact grid_of_realized (route_sound small_realized route_11_78_90)
    · exact grid_of_realized (route_sound small_realized route_11_79_91)
    · exact grid_of_realized (route_sound small_realized route_11_80_92)
    · exact grid_of_realized (route_sound small_realized route_11_81_93)
    · exact grid_of_realized (route_sound small_realized route_11_82_94)
    · exact grid_of_realized (route_sound small_realized route_11_83_95)
    · exact grid_of_realized (route_sound small_realized route_11_84_96)
    · exact LayerPacket106.A11B85.grid
    · exact grid_of_realized (route_sound small_realized route_11_86_98)
    · exact grid_of_realized (route_sound small_realized route_11_87_99)
    · exact grid_of_realized (route_sound small_realized route_11_88_100)
    · exact grid_of_realized (route_sound small_realized route_11_89_101)
    · exact grid_of_realized (route_sound small_realized route_11_90_102)
    · exact grid_of_realized (route_sound small_realized route_11_91_103)
    · exact grid_of_realized (route_sound small_realized route_11_92_104)
    · exact LayerPacket106.A11B93.grid
    · exact LayerPacket106.A11B94.grid
    · exact grid_of_realized (route_sound small_realized route_11_95_107)
    · exact grid_of_realized (route_sound small_realized route_11_96_108)
    · exact grid_of_realized (route_sound small_realized route_11_97_109)
    · exact grid_of_realized (route_sound small_realized route_11_98_110)
    · exact grid_of_realized (route_sound small_realized route_11_99_111)
    · exact grid_of_realized (route_sound small_realized route_11_100_112)
    · exact grid_of_realized (route_sound small_realized route_11_101_113)
    · exact grid_of_realized (route_sound small_realized route_11_102_114)
    · exact grid_of_realized (route_sound small_realized route_11_103_115)
  · have h : b=37 ∨ b=38 ∨ b=39 ∨ b=40 ∨ b=41 ∨ b=42 ∨ b=43 ∨ b=44 ∨ b=45 ∨ b=46 ∨ b=47 ∨ b=48 ∨ b=49 ∨ b=50 ∨ b=51 ∨ b=52 ∨ b=53 ∨ b=54 ∨ b=55 ∨ b=56 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact grid_of_realized (route_sound small_realized route_12_37_50)
    · exact grid_of_realized (route_sound small_realized route_12_38_51)
    · exact grid_of_realized (route_sound small_realized route_12_39_52)
    · exact grid_of_realized (route_sound small_realized route_12_40_53)
    · exact grid_of_realized (route_sound small_realized route_12_41_54)
    · exact grid_of_realized (route_sound small_realized route_12_42_55)
    · exact grid_of_realized (route_sound small_realized route_12_43_56)
    · exact LayerPacket106.A12B44.grid
    · exact grid_of_realized (route_sound small_realized route_12_45_58)
    · exact grid_of_realized (route_sound small_realized route_12_46_59)
    · exact grid_of_realized (route_sound small_realized route_12_47_60)
    · exact grid_of_realized (route_sound small_realized route_12_48_61)
    · exact grid_of_realized (route_sound small_realized route_12_49_62)
    · exact grid_of_realized (route_sound small_realized route_12_50_63)
    · exact grid_of_realized (route_sound small_realized route_12_51_64)
    · exact LayerPacket106.A12B52.grid
    · exact grid_of_realized (route_sound small_realized route_12_53_66)
    · exact grid_of_realized (route_sound small_realized route_12_54_67)
    · exact grid_of_realized (route_sound small_realized route_12_55_68)
    · exact grid_of_realized (route_sound small_realized route_12_56_69)
  · have h : b=28 ∨ b=29 ∨ b=30 ∨ b=31 ∨ b=32 ∨ b=33 ∨ b=34 ∨ b=35 ∨ b=36 ∨ b=37 ∨ b=38 ∨ b=39 ∨ b=40 ∨ b=41 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact grid_of_realized (route_sound small_realized route_13_28_42)
    · exact grid_of_realized (route_sound small_realized route_13_29_43)
    · exact grid_of_realized (route_sound small_realized route_13_30_44)
    · exact grid_of_realized (route_sound small_realized route_13_31_45)
    · exact grid_of_realized (route_sound small_realized route_13_32_46)
    · exact grid_of_realized (route_sound small_realized route_13_33_47)
    · exact grid_of_realized (route_sound small_realized route_13_34_48)
    · exact grid_of_realized (route_sound small_realized route_13_35_49)
    · exact grid_of_realized (route_sound small_realized route_13_36_50)
    · exact grid_of_realized (route_sound small_realized route_13_37_51)
    · exact grid_of_realized (route_sound small_realized route_13_38_52)
    · exact grid_of_realized (route_sound small_realized route_13_39_53)
    · exact grid_of_realized (route_sound small_realized route_13_40_54)
    · exact grid_of_realized (route_sound small_realized route_13_41_55)
  · have h : b=24 ∨ b=25 ∨ b=26 ∨ b=27 ∨ b=28 ∨ b=29 ∨ b=30 ∨ b=31 ∨ b=32 ∨ b=33 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact grid_of_realized (route_sound small_realized route_14_24_39)
    · exact third_gap_divisible_grid104 (by decide) (by decide) (by decide)
    · exact grid_of_realized (route_sound small_realized route_14_26_41)
    · exact third_gap_divisible_grid104 (by decide) (by decide) (by decide)
    · exact grid_of_realized (route_sound small_realized route_14_28_43)
    · exact grid_of_realized (route_sound small_realized route_14_29_44)
    · exact grid_of_realized (route_sound small_realized route_14_30_45)
    · exact grid_of_realized (route_sound small_realized route_14_31_46)
    · exact grid_of_realized (route_sound small_realized route_14_32_47)
    · exact grid_of_realized (route_sound small_realized route_14_33_48)
  · have h : b=21 ∨ b=22 ∨ b=23 ∨ b=24 ∨ b=25 ∨ b=26 ∨ b=27 ∨ b=28 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact third_gap_divisible_grid104 (by decide) (by decide) (by decide)
    · exact grid_of_realized (route_sound small_realized route_15_22_38)
    · exact third_gap_divisible_grid104 (by decide) (by decide) (by decide)
    · exact grid_of_realized (route_sound small_realized route_15_24_40)
    · exact third_gap_divisible_grid104 (by decide) (by decide) (by decide)
    · exact grid_of_realized (route_sound small_realized route_15_26_42)
    · exact third_gap_divisible_grid104 (by decide) (by decide) (by decide)
    · exact grid_of_realized (route_sound small_realized route_15_28_44)
  · have h : b=19 ∨ b=20 ∨ b=21 ∨ b=22 ∨ b=23 ∨ b=24 ∨ b=25 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact grid_of_realized (route_sound small_realized route_16_19_36)
    · exact grid_of_realized (route_sound small_realized route_16_20_37)
    · exact grid_of_realized (route_sound small_realized route_16_21_38)
    · exact grid_of_realized (route_sound small_realized route_16_22_39)
    · exact third_gap_divisible_grid104 (by decide) (by decide) (by decide)
    · exact grid_of_realized (route_sound small_realized route_16_24_41)
    · exact third_gap_divisible_grid104 (by decide) (by decide) (by decide)
  · have h : b=18 ∨ b=19 ∨ b=20 ∨ b=21 ∨ b=22 ∨ b=23 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    · exact grid_of_realized (route_sound small_realized route_17_18_36)
    · exact grid_of_realized (route_sound small_realized route_17_19_37)
    · exact grid_of_realized (route_sound small_realized route_17_20_38)
    · exact grid_of_realized (route_sound small_realized route_17_21_39)
    · exact grid_of_realized (route_sound small_realized route_17_22_40)
    · exact grid_of_realized (route_sound small_realized route_17_23_41)
  · have h : b=18 ∨ b=19 ∨ b=20 ∨ b=21 := by omega
    rcases h with rfl|rfl|rfl|rfl
    · exact grid_of_realized (route_sound small_realized route_18_18_37)
    · exact grid_of_realized (route_sound small_realized route_18_19_38)
    · exact grid_of_realized (route_sound small_realized route_18_20_39)
    · exact grid_of_realized (route_sound small_realized route_18_21_40)
  · have h : b=19 ∨ b=20 := by omega
    rcases h with rfl|rfl
    · exact grid_of_realized (route_sound small_realized route_19_19_39)
    · exact grid_of_realized (route_sound small_realized route_19_20_40)
/-- Every positive canonical fifth layer of the third gap is now covered. -/
theorem third_gap_canonical_five_grid106 {a b : Nat} (ha : 4≤a) (hab : a≤b)
    (hlo : 5*(a+b-2-5+1)≤a*b-expected a b (a+b+1))
    (hpos : a*b-expected a b (a+b+1)≤5*(a+b-2)) (ht : 5<a) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  by_cases hs : (a+b+1)*5≤expected a b (a+b+1)
  · exact third_gap_actual_canonical_nonnegative104 ha hab ht hlo hs hpos
  have hshort : expected a b (a+b+1)<(a+b+1)*5 := by omega
  have bounds := third_canonical_thin_bounds105 ha hab ht hlo hshort
  apply fifth_thin_grid106
  apply (fifth_bounded_cases106 (a := a) (b := b) (by omega) (by omega) (by omega)).mp
  exact ⟨hab,hlo,hpos,hshort⟩
#print axioms fifth_thin_grid106
#print axioms third_gap_canonical_five_grid106
end RectangularH3.EarlyTransport46

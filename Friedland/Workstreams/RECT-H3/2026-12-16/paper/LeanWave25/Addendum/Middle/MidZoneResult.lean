import MidZoneGeometry
import MidColorResidual
import MidZoneData13_16_34
import MidZoneData13_22_39
import MidZoneData13_38_54
import MidZoneData14_15_32
import MidZoneData15_26_45
import MidZoneData15_61_82
import MidZoneData15_62_81
import MidZoneData16_28_48
import MidZoneData16_46_68
import MidZoneData17_64_85
import MidZoneData18_22_45
import MidZoneData18_32_54
import MidZoneData19_34_57
import MidZoneData20_36_60
import MidZoneData21_24_50
import MidZoneData21_26_52
import MidZoneData21_27_57
import MidZoneData21_28_52
import MidZoneData21_38_63
import MidZoneData22_22_47
import MidZoneData22_23_52
import MidZoneData22_24_50
import MidZoneData22_27_56
import MidZoneData22_28_55
import MidZoneData22_31_57
import MidZoneData22_38_66
import MidZoneData22_40_66
import MidZoneData23_23_55
import MidZoneData23_26_54
import MidZoneData23_28_54
import MidZoneData23_30_60
import MidZoneData23_31_58
import MidZoneData23_31_59
import MidZoneData23_35_62
import MidZoneData23_42_69
import MidZoneData24_25_59
import MidZoneData24_28_57
import MidZoneData24_28_58
import MidZoneData24_30_59
import MidZoneData24_31_64
import MidZoneData24_42_69
import MidZoneData24_44_72

namespace RectangularH3.Packet.Zone
open SplitClip


theorem grid_13_16_34 : GridSpan 13 16 34 (expected 13 16 34) := by
  have h := grid (by decide) (by decide) valid_13_16_34
  exact h
#print axioms grid_13_16_34


theorem grid_13_22_39 : GridSpan 13 22 39 (expected 13 22 39) := by
  have h := grid (by decide) (by decide) valid_13_22_39
  exact h
#print axioms grid_13_22_39


theorem grid_13_38_54 : GridSpan 13 38 54 (expected 13 38 54) := by
  have h := grid (by decide) (by decide) valid_13_38_54
  exact h
#print axioms grid_13_38_54


theorem grid_14_15_32 : GridSpan 14 15 32 (expected 14 15 32) := by
  have h := grid (by decide) (by decide) valid_14_15_32
  exact Boundary.Matching.swap_first h
#print axioms grid_14_15_32


theorem grid_15_26_45 : GridSpan 15 26 45 (expected 15 26 45) := by
  have h := grid (by decide) (by decide) valid_15_26_45
  exact h
#print axioms grid_15_26_45


theorem grid_15_61_82 : GridSpan 15 61 82 (expected 15 61 82) := by
  have h := grid (by decide) (by decide) valid_15_61_82
  exact h
#print axioms grid_15_61_82


theorem grid_15_62_81 : GridSpan 15 62 81 (expected 15 62 81) := by
  have h := grid (by decide) (by decide) valid_15_62_81
  exact h
#print axioms grid_15_62_81


theorem grid_16_28_48 : GridSpan 16 28 48 (expected 16 28 48) := by
  have h := grid (by decide) (by decide) valid_16_28_48
  exact h
#print axioms grid_16_28_48


theorem grid_16_46_68 : GridSpan 16 46 68 (expected 16 46 68) := by
  have h := grid (by decide) (by decide) valid_16_46_68
  exact h
#print axioms grid_16_46_68


theorem grid_17_64_85 : GridSpan 17 64 85 (expected 17 64 85) := by
  have h := grid (by decide) (by decide) valid_17_64_85
  exact h
#print axioms grid_17_64_85


theorem grid_18_22_45 : GridSpan 18 22 45 (expected 18 22 45) := by
  have h := grid (by decide) (by decide) valid_18_22_45
  exact h
#print axioms grid_18_22_45

def selected25Block0 : List (Nat × Nat × Nat) := [
  (13,16,34), (13,22,39), (13,38,54), (14,15,32), (15,26,45), (15,61,82),
  (15,62,81), (16,28,48), (16,46,68), (17,64,85), (18,22,45)]

theorem sound25Block0 : GridOn selected25Block0 := by
  intro a b c h
  simp only [selected25Block0,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩
  · exact grid_13_16_34
  · exact grid_13_22_39
  · exact grid_13_38_54
  · exact grid_14_15_32
  · exact grid_15_26_45
  · exact grid_15_61_82
  · exact grid_15_62_81
  · exact grid_16_28_48
  · exact grid_16_46_68
  · exact grid_17_64_85
  · exact grid_18_22_45

#print axioms sound25Block0
end RectangularH3.Packet.Zone

namespace RectangularH3.Packet.Zone
open SplitClip


theorem grid_18_32_54 : GridSpan 18 32 54 (expected 18 32 54) := by
  have h := grid (by decide) (by decide) valid_18_32_54
  exact h
#print axioms grid_18_32_54


theorem grid_19_34_57 : GridSpan 19 34 57 (expected 19 34 57) := by
  have h := grid (by decide) (by decide) valid_19_34_57
  exact h
#print axioms grid_19_34_57


theorem grid_20_36_60 : GridSpan 20 36 60 (expected 20 36 60) := by
  have h := grid (by decide) (by decide) valid_20_36_60
  exact h
#print axioms grid_20_36_60


theorem grid_21_24_50 : GridSpan 21 24 50 (expected 21 24 50) := by
  have h := grid (by decide) (by decide) valid_21_24_50
  exact h
#print axioms grid_21_24_50


theorem grid_21_26_52 : GridSpan 21 26 52 (expected 21 26 52) := by
  have h := grid (by decide) (by decide) valid_21_26_52
  exact h
#print axioms grid_21_26_52


theorem grid_21_27_57 : GridSpan 21 27 57 (expected 21 27 57) := by
  have h := grid (by decide) (by decide) valid_21_27_57
  exact h
#print axioms grid_21_27_57


theorem grid_21_28_52 : GridSpan 21 28 52 (expected 21 28 52) := by
  have h := grid (by decide) (by decide) valid_21_28_52
  exact h
#print axioms grid_21_28_52


theorem grid_21_38_63 : GridSpan 21 38 63 (expected 21 38 63) := by
  have h := grid (by decide) (by decide) valid_21_38_63
  exact h
#print axioms grid_21_38_63


theorem grid_22_22_47 : GridSpan 22 22 47 (expected 22 22 47) := by
  have h := grid (by decide) (by decide) valid_22_22_47
  exact h
#print axioms grid_22_22_47


theorem grid_22_23_52 : GridSpan 22 23 52 (expected 22 23 52) := by
  have h := grid (by decide) (by decide) valid_22_23_52
  exact h
#print axioms grid_22_23_52


theorem grid_22_24_50 : GridSpan 22 24 50 (expected 22 24 50) := by
  have h := grid (by decide) (by decide) valid_22_24_50
  exact h
#print axioms grid_22_24_50

def selected25Block1 : List (Nat × Nat × Nat) := [
  (18,32,54), (19,34,57), (20,36,60), (21,24,50), (21,26,52), (21,27,57),
  (21,28,52), (21,38,63), (22,22,47), (22,23,52), (22,24,50)]

theorem sound25Block1 : GridOn selected25Block1 := by
  intro a b c h
  simp only [selected25Block1,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩
  · exact grid_18_32_54
  · exact grid_19_34_57
  · exact grid_20_36_60
  · exact grid_21_24_50
  · exact grid_21_26_52
  · exact grid_21_27_57
  · exact grid_21_28_52
  · exact grid_21_38_63
  · exact grid_22_22_47
  · exact grid_22_23_52
  · exact grid_22_24_50

#print axioms sound25Block1
end RectangularH3.Packet.Zone

namespace RectangularH3.Packet.Zone
open SplitClip


theorem grid_22_27_56 : GridSpan 22 27 56 (expected 22 27 56) := by
  have h := grid (by decide) (by decide) valid_22_27_56
  exact h
#print axioms grid_22_27_56


theorem grid_22_28_55 : GridSpan 22 28 55 (expected 22 28 55) := by
  have h := grid (by decide) (by decide) valid_22_28_55
  exact h
#print axioms grid_22_28_55


theorem grid_22_31_57 : GridSpan 22 31 57 (expected 22 31 57) := by
  have h := grid (by decide) (by decide) valid_22_31_57
  exact h
#print axioms grid_22_31_57


theorem grid_22_38_66 : GridSpan 22 38 66 (expected 22 38 66) := by
  have h := grid (by decide) (by decide) valid_22_38_66
  exact h
#print axioms grid_22_38_66


theorem grid_22_40_66 : GridSpan 22 40 66 (expected 22 40 66) := by
  have h := grid (by decide) (by decide) valid_22_40_66
  exact h
#print axioms grid_22_40_66


theorem grid_23_23_55 : GridSpan 23 23 55 (expected 23 23 55) := by
  have h := grid (by decide) (by decide) valid_23_23_55
  exact h
#print axioms grid_23_23_55


theorem grid_23_26_54 : GridSpan 23 26 54 (expected 23 26 54) := by
  have h := grid (by decide) (by decide) valid_23_26_54
  exact h
#print axioms grid_23_26_54


theorem grid_23_28_54 : GridSpan 23 28 54 (expected 23 28 54) := by
  have h := grid (by decide) (by decide) valid_23_28_54
  exact h
#print axioms grid_23_28_54


theorem grid_23_30_60 : GridSpan 23 30 60 (expected 23 30 60) := by
  have h := grid (by decide) (by decide) valid_23_30_60
  exact h
#print axioms grid_23_30_60


theorem grid_23_31_58 : GridSpan 23 31 58 (expected 23 31 58) := by
  have h := grid (by decide) (by decide) valid_23_31_58
  exact h
#print axioms grid_23_31_58


theorem grid_23_31_59 : GridSpan 23 31 59 (expected 23 31 59) := by
  have h := grid (by decide) (by decide) valid_23_31_59
  exact h
#print axioms grid_23_31_59

def selected25Block2 : List (Nat × Nat × Nat) := [
  (22,27,56), (22,28,55), (22,31,57), (22,38,66), (22,40,66), (23,23,55),
  (23,26,54), (23,28,54), (23,30,60), (23,31,58), (23,31,59)]

theorem sound25Block2 : GridOn selected25Block2 := by
  intro a b c h
  simp only [selected25Block2,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩
  · exact grid_22_27_56
  · exact grid_22_28_55
  · exact grid_22_31_57
  · exact grid_22_38_66
  · exact grid_22_40_66
  · exact grid_23_23_55
  · exact grid_23_26_54
  · exact grid_23_28_54
  · exact grid_23_30_60
  · exact grid_23_31_58
  · exact grid_23_31_59

#print axioms sound25Block2
end RectangularH3.Packet.Zone

namespace RectangularH3.Packet.Zone
open SplitClip


theorem grid_23_35_62 : GridSpan 23 35 62 (expected 23 35 62) := by
  have h := grid (by decide) (by decide) valid_23_35_62
  exact h
#print axioms grid_23_35_62


theorem grid_23_42_69 : GridSpan 23 42 69 (expected 23 42 69) := by
  have h := grid (by decide) (by decide) valid_23_42_69
  exact h
#print axioms grid_23_42_69


theorem grid_24_25_59 : GridSpan 24 25 59 (expected 24 25 59) := by
  have h := grid (by decide) (by decide) valid_24_25_59
  exact h
#print axioms grid_24_25_59


theorem grid_24_28_57 : GridSpan 24 28 57 (expected 24 28 57) := by
  have h := grid (by decide) (by decide) valid_24_28_57
  exact h
#print axioms grid_24_28_57


theorem grid_24_28_58 : GridSpan 24 28 58 (expected 24 28 58) := by
  have h := grid (by decide) (by decide) valid_24_28_58
  exact h
#print axioms grid_24_28_58


theorem grid_24_30_59 : GridSpan 24 30 59 (expected 24 30 59) := by
  have h := grid (by decide) (by decide) valid_24_30_59
  exact h
#print axioms grid_24_30_59


theorem grid_24_31_64 : GridSpan 24 31 64 (expected 24 31 64) := by
  have h := grid (by decide) (by decide) valid_24_31_64
  exact h
#print axioms grid_24_31_64


theorem grid_24_42_69 : GridSpan 24 42 69 (expected 24 42 69) := by
  have h := grid (by decide) (by decide) valid_24_42_69
  exact h
#print axioms grid_24_42_69


theorem grid_24_44_72 : GridSpan 24 44 72 (expected 24 44 72) := by
  have h := grid (by decide) (by decide) valid_24_44_72
  exact h
#print axioms grid_24_44_72

def selected25Block3 : List (Nat × Nat × Nat) := [
  (23,35,62), (23,42,69), (24,25,59), (24,28,57), (24,28,58), (24,30,59),
  (24,31,64), (24,42,69), (24,44,72)]

theorem sound25Block3 : GridOn selected25Block3 := by
  intro a b c h
  simp only [selected25Block3,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩
  · exact grid_23_35_62
  · exact grid_23_42_69
  · exact grid_24_25_59
  · exact grid_24_28_57
  · exact grid_24_28_58
  · exact grid_24_30_59
  · exact grid_24_31_64
  · exact grid_24_42_69
  · exact grid_24_44_72

#print axioms sound25Block3
end RectangularH3.Packet.Zone

namespace RectangularH3.Packet.Zone
open SplitClip Color

set_option maxHeartbeats 10000000
set_option maxRecDepth 9000

abbrev selected25 : List (Nat × Nat × Nat) :=
  selected25Block0 ++ (selected25Block1 ++ (selected25Block2 ++ (selected25Block3)))

def remaining25 : List (Nat × Nat × Nat) := [
  (13,53,70), (13,54,72), (13,61,81), (13,62,81), (13,63,81), (13,63,83),
  (14,19,36), (14,24,42), (15,15,33), (15,15,39), (16,20,40), (16,20,41),
  (16,63,83), (16,64,84), (17,17,37), (17,17,38), (17,52,72), (18,18,43),
  (18,20,46), (18,21,42), (18,25,46), (19,21,43), (19,23,46), (19,25,47),
  (19,28,56), (19,58,80), (19,60,82), (19,61,84), (19,62,86), (20,21,44),
  (20,22,45), (20,23,47), (20,58,84), (20,62,85), (21,21,46), (22,23,48),
  (22,31,56), (23,23,49), (23,23,51), (23,27,53), (23,27,54), (23,31,57),
  (23,43,73), (24,27,54), (24,31,58)]

theorem remaining_exact25 :
    remaining24.filter (fun k => decide (k ∉ selected25)) = remaining25 := by decide +kernel

theorem selected_exact25 :
    selected25.filter (fun k => decide (k ∈ remaining24)) = selected25 ∧
      selected25.Nodup := by decide +kernel

theorem remaining_count25 :
    selected25.length = 42 ∧ remaining25.length = 45 := by decide +kernel

theorem selected_grid25 : GridOn selected25 := by
  intro a b c h
  rcases List.mem_append.mp h with hm|h
  · exact sound25Block0 a b c hm
  rcases List.mem_append.mp h with hm|h
  · exact sound25Block1 a b c hm
  rcases List.mem_append.mp h with hm|h
  · exact sound25Block2 a b c hm
  exact sound25Block3 a b c h

theorem remaining_from_24 : GridOn remaining24 ↔ GridOn remaining25 := by
  rw [← remaining_exact25]
  constructor
  · intro h a b c hm
    exact h a b c (List.mem_filter.mp hm).1
  intro h a b c hm
  by_cases hs : (a,b,c) ∈ selected25
  · exact selected_grid25 a b c hs
  exact h a b c (List.mem_filter.mpr ⟨hm,decide_eq_true hs⟩)

theorem remaining_iff25 : GridOn prior ↔ GridOn remaining25 :=
  remaining_iff24.trans remaining_from_24

#print axioms selected_exact25
#print axioms remaining_exact25
#print axioms remaining_count25
#print axioms selected_grid25
#print axioms remaining_iff25
end RectangularH3.Packet.Zone

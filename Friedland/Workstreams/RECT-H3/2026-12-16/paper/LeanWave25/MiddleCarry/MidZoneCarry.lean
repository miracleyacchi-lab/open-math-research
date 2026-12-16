import MidZoneGeometry
import MidZoneResult
import MidZoneData13_53_70
import MidZoneData13_54_72
import MidZoneData13_61_81
import MidZoneData13_62_81
import MidZoneData13_63_81
import MidZoneData13_63_83
import MidZoneData14_24_42
import MidZoneData15_15_39
import MidZoneData16_20_40
import MidZoneData16_20_41
import MidZoneData16_63_83
import MidZoneData16_64_84
import MidZoneData17_52_72
import MidZoneData18_20_46
import MidZoneData19_23_46
import MidZoneData19_28_56
import MidZoneData19_58_80
import MidZoneData19_60_82
import MidZoneData19_61_84
import MidZoneData19_62_86
import MidZoneData20_21_44
import MidZoneData20_23_47
import MidZoneData20_58_84
import MidZoneData20_62_85
import MidZoneData23_27_54
import MidZoneData23_43_73

namespace RectangularH3.Packet.Zone
open SplitClip


theorem grid_13_53_70 : GridSpan 13 53 70 (expected 13 53 70) := by
  have h := grid (by decide) (by decide) valid_13_53_70
  exact h
#print axioms grid_13_53_70


theorem grid_13_54_72 : GridSpan 13 54 72 (expected 13 54 72) := by
  have h := grid (by decide) (by decide) valid_13_54_72
  exact h
#print axioms grid_13_54_72


theorem grid_13_61_81 : GridSpan 13 61 81 (expected 13 61 81) := by
  have h := grid (by decide) (by decide) valid_13_61_81
  exact h
#print axioms grid_13_61_81


theorem grid_13_62_81 : GridSpan 13 62 81 (expected 13 62 81) := by
  have h := grid (by decide) (by decide) valid_13_62_81
  exact h
#print axioms grid_13_62_81


theorem grid_13_63_81 : GridSpan 13 63 81 (expected 13 63 81) := by
  have h := grid (by decide) (by decide) valid_13_63_81
  exact h
#print axioms grid_13_63_81


theorem grid_13_63_83 : GridSpan 13 63 83 (expected 13 63 83) := by
  have h := grid (by decide) (by decide) valid_13_63_83
  exact h
#print axioms grid_13_63_83


theorem grid_14_24_42 : GridSpan 14 24 42 (expected 14 24 42) := by
  have h := grid (by decide) (by decide) valid_14_24_42
  exact h
#print axioms grid_14_24_42


theorem grid_15_15_39 : GridSpan 15 15 39 (expected 15 15 39) := by
  have h := grid (by decide) (by decide) valid_15_15_39
  exact h
#print axioms grid_15_15_39


theorem grid_16_20_40 : GridSpan 16 20 40 (expected 16 20 40) := by
  have h := grid (by decide) (by decide) valid_16_20_40
  exact h
#print axioms grid_16_20_40


theorem grid_16_20_41 : GridSpan 16 20 41 (expected 16 20 41) := by
  have h := grid (by decide) (by decide) valid_16_20_41
  exact h
#print axioms grid_16_20_41


theorem grid_16_63_83 : GridSpan 16 63 83 (expected 16 63 83) := by
  have h := grid (by decide) (by decide) valid_16_63_83
  exact h
#print axioms grid_16_63_83

def selected25bBlock0 : List (Nat × Nat × Nat) := [
  (13,53,70), (13,54,72), (13,61,81), (13,62,81), (13,63,81), (13,63,83),
  (14,24,42), (15,15,39), (16,20,40), (16,20,41), (16,63,83)]

theorem sound25bBlock0 : GridOn selected25bBlock0 := by
  intro a b c h
  simp only [selected25bBlock0,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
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
  · exact grid_13_53_70
  · exact grid_13_54_72
  · exact grid_13_61_81
  · exact grid_13_62_81
  · exact grid_13_63_81
  · exact grid_13_63_83
  · exact grid_14_24_42
  · exact grid_15_15_39
  · exact grid_16_20_40
  · exact grid_16_20_41
  · exact grid_16_63_83

#print axioms sound25bBlock0
end RectangularH3.Packet.Zone

namespace RectangularH3.Packet.Zone
open SplitClip


theorem grid_16_64_84 : GridSpan 16 64 84 (expected 16 64 84) := by
  have h := grid (by decide) (by decide) valid_16_64_84
  exact h
#print axioms grid_16_64_84


theorem grid_17_52_72 : GridSpan 17 52 72 (expected 17 52 72) := by
  have h := grid (by decide) (by decide) valid_17_52_72
  exact h
#print axioms grid_17_52_72


theorem grid_18_20_46 : GridSpan 18 20 46 (expected 18 20 46) := by
  have h := grid (by decide) (by decide) valid_18_20_46
  exact h
#print axioms grid_18_20_46


theorem grid_19_23_46 : GridSpan 19 23 46 (expected 19 23 46) := by
  have h := grid (by decide) (by decide) valid_19_23_46
  exact h
#print axioms grid_19_23_46


theorem grid_19_28_56 : GridSpan 19 28 56 (expected 19 28 56) := by
  have h := grid (by decide) (by decide) valid_19_28_56
  exact h
#print axioms grid_19_28_56


theorem grid_19_58_80 : GridSpan 19 58 80 (expected 19 58 80) := by
  have h := grid (by decide) (by decide) valid_19_58_80
  exact h
#print axioms grid_19_58_80


theorem grid_19_60_82 : GridSpan 19 60 82 (expected 19 60 82) := by
  have h := grid (by decide) (by decide) valid_19_60_82
  exact h
#print axioms grid_19_60_82


theorem grid_19_61_84 : GridSpan 19 61 84 (expected 19 61 84) := by
  have h := grid (by decide) (by decide) valid_19_61_84
  exact h
#print axioms grid_19_61_84


theorem grid_19_62_86 : GridSpan 19 62 86 (expected 19 62 86) := by
  have h := grid (by decide) (by decide) valid_19_62_86
  exact h
#print axioms grid_19_62_86


theorem grid_20_21_44 : GridSpan 20 21 44 (expected 20 21 44) := by
  have h := grid (by decide) (by decide) valid_20_21_44
  exact Boundary.Matching.swap_first h
#print axioms grid_20_21_44


theorem grid_20_23_47 : GridSpan 20 23 47 (expected 20 23 47) := by
  have h := grid (by decide) (by decide) valid_20_23_47
  exact h
#print axioms grid_20_23_47

def selected25bBlock1 : List (Nat × Nat × Nat) := [
  (16,64,84), (17,52,72), (18,20,46), (19,23,46), (19,28,56), (19,58,80),
  (19,60,82), (19,61,84), (19,62,86), (20,21,44), (20,23,47)]

theorem sound25bBlock1 : GridOn selected25bBlock1 := by
  intro a b c h
  simp only [selected25bBlock1,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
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
  · exact grid_16_64_84
  · exact grid_17_52_72
  · exact grid_18_20_46
  · exact grid_19_23_46
  · exact grid_19_28_56
  · exact grid_19_58_80
  · exact grid_19_60_82
  · exact grid_19_61_84
  · exact grid_19_62_86
  · exact grid_20_21_44
  · exact grid_20_23_47

#print axioms sound25bBlock1
end RectangularH3.Packet.Zone

namespace RectangularH3.Packet.Zone
open SplitClip


theorem grid_20_58_84 : GridSpan 20 58 84 (expected 20 58 84) := by
  have h := grid (by decide) (by decide) valid_20_58_84
  exact h
#print axioms grid_20_58_84


theorem grid_20_62_85 : GridSpan 20 62 85 (expected 20 62 85) := by
  have h := grid (by decide) (by decide) valid_20_62_85
  exact h
#print axioms grid_20_62_85


theorem grid_23_27_54 : GridSpan 23 27 54 (expected 23 27 54) := by
  have h := grid (by decide) (by decide) valid_23_27_54
  exact h
#print axioms grid_23_27_54


theorem grid_23_43_73 : GridSpan 23 43 73 (expected 23 43 73) := by
  have h := grid (by decide) (by decide) valid_23_43_73
  exact h
#print axioms grid_23_43_73

def selected25bBlock2 : List (Nat × Nat × Nat) := [
  (20,58,84), (20,62,85), (23,27,54), (23,43,73)]

theorem sound25bBlock2 : GridOn selected25bBlock2 := by
  intro a b c h
  simp only [selected25bBlock2,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩
  · exact grid_20_58_84
  · exact grid_20_62_85
  · exact grid_23_27_54
  · exact grid_23_43_73

#print axioms sound25bBlock2
end RectangularH3.Packet.Zone

namespace RectangularH3.Packet.Zone
open SplitClip Color

set_option maxHeartbeats 10000000
set_option maxRecDepth 9000

abbrev selected25b : List (Nat × Nat × Nat) :=
  selected25bBlock0 ++ (selected25bBlock1 ++ (selected25bBlock2))

def remaining25b : List (Nat × Nat × Nat) := [
  (14,19,36), (15,15,33), (17,17,37), (17,17,38), (18,18,43), (18,21,42),
  (18,25,46), (19,21,43), (19,25,47), (20,22,45), (21,21,46), (22,23,48),
  (22,31,56), (23,23,49), (23,23,51), (23,27,53), (23,31,57), (24,27,54),
  (24,31,58)]

theorem remaining_exact25b :
    remaining25.filter (fun k => decide (k ∉ selected25b)) = remaining25b := by decide +kernel

theorem selected_exact25b :
    selected25b.filter (fun k => decide (k ∈ remaining25)) = selected25b ∧
      selected25b.Nodup := by decide +kernel

theorem remaining_count25b :
    selected25b.length = 26 ∧ remaining25b.length = 19 := by decide +kernel

theorem selected_grid25b : GridOn selected25b := by
  intro a b c h
  rcases List.mem_append.mp h with hm|h
  · exact sound25bBlock0 a b c hm
  rcases List.mem_append.mp h with hm|h
  · exact sound25bBlock1 a b c hm
  exact sound25bBlock2 a b c h

theorem remaining_from_25 : GridOn remaining25 ↔ GridOn remaining25b := by
  rw [← remaining_exact25b]
  constructor
  · intro h a b c hm
    exact h a b c (List.mem_filter.mp hm).1
  intro h a b c hm
  by_cases hs : (a,b,c) ∈ selected25b
  · exact selected_grid25b a b c hs
  exact h a b c (List.mem_filter.mpr ⟨hm,decide_eq_true hs⟩)

theorem remaining_iff25b : GridOn prior ↔ GridOn remaining25b :=
  remaining_iff25.trans remaining_from_25

#print axioms selected_exact25b
#print axioms remaining_exact25b
#print axioms remaining_count25b
#print axioms selected_grid25b
#print axioms remaining_iff25b
end RectangularH3.Packet.Zone

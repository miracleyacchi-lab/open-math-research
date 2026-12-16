import MidCropDone
import MidAllMaskClipResidual

namespace RectangularH3.Packet.Crop
open SplitClip AllMaskClip

set_option maxHeartbeats 4800000
set_option maxRecDepth 6500

def selected23 : List (Nat × Nat × Nat) := [
  (13,37,87), (13,43,100), (15,26,72), (15,49,116), (16,31,84), (16,44,110),
  (17,31,85), (17,34,78), (17,35,84), (17,55,132), (18,23,60), (19,48,122),
  (19,49,126), (19,61,148), (19,64,147), (20,31,73), (20,42,112), (20,43,115),
  (20,48,122), (23,55,145), (24,51,126)]

def remaining23 : List (Nat × Nat × Nat) := [
  (13,16,34), (13,21,42), (13,22,39), (13,38,54), (13,53,70), (13,54,72),
  (13,61,81), (13,62,81), (13,63,81), (13,63,83), (14,15,32), (14,19,36),
  (14,19,54), (14,20,42), (14,24,42), (14,24,51), (15,15,33), (15,15,39),
  (15,19,54), (15,26,45), (15,61,82), (15,62,81), (16,16,46), (16,20,40),
  (16,20,41), (16,26,54), (16,28,48), (16,46,68), (16,63,83), (16,64,84),
  (17,17,37), (17,17,38), (17,19,45), (17,19,56), (17,22,64), (17,29,65),
  (17,52,72), (17,64,85), (18,18,43), (18,20,46), (18,21,42), (18,22,45),
  (18,24,66), (18,25,46), (18,32,54), (19,21,43), (19,23,46), (19,23,56),
  (19,23,61), (19,24,52), (19,25,47), (19,25,67), (19,28,56), (19,34,57),
  (19,34,65), (19,58,80), (19,60,82), (19,61,84), (19,62,86), (20,20,53),
  (20,20,69), (20,21,44), (20,21,53), (20,22,45), (20,23,47), (20,26,79),
  (20,28,60), (20,29,71), (20,36,60), (20,58,84), (20,62,85), (21,21,46),
  (21,24,50), (21,26,52), (21,27,57), (21,28,52), (21,30,73), (21,38,63),
  (22,22,47), (22,23,48), (22,23,52), (22,24,50), (22,25,68), (22,27,56),
  (22,27,66), (22,28,55), (22,31,56), (22,31,57), (22,33,82), (22,38,66),
  (22,40,66), (23,23,49), (23,23,51), (23,23,55), (23,25,67), (23,25,68),
  (23,25,70), (23,26,54), (23,27,53), (23,27,54), (23,28,54), (23,28,67),
  (23,30,60), (23,31,57), (23,31,58), (23,31,59), (23,31,79), (23,32,77),
  (23,35,62), (23,42,69), (23,43,73), (24,24,63), (24,25,57), (24,25,59),
  (24,25,64), (24,25,70), (24,26,65), (24,27,54), (24,27,62), (24,28,57),
  (24,28,58), (24,30,59), (24,31,58), (24,31,64), (24,31,78), (24,32,76),
  (24,35,70), (24,42,69), (24,44,72)]

theorem remaining_exact23 :
    remainingClip22.filter (fun k => decide (k ∉ selected23)) = remaining23 := by decide +kernel

theorem selected_exact23 :
    selected23.filter (fun k => decide (k ∈ remainingClip22)) = selected23 ∧
      selected23.Nodup := by decide +kernel

theorem remaining_count23 :
    selected23.length = 21 ∧ remaining23.length = 129 := by decide +kernel

theorem selected_grid23 : GridOn selected23 := by
  intro a b c h
  simp only [selected23,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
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
    ⟨rfl,rfl,rfl⟩ |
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
  · exact grid_13_37_87
  · exact grid_13_43_100
  · exact grid_15_26_72
  · exact grid_15_49_116
  · exact grid_16_31_84
  · exact grid_16_44_110
  · exact grid_17_31_85
  · exact grid_17_34_78
  · exact grid_17_35_84
  · exact grid_17_55_132
  · exact grid_18_23_60
  · exact grid_19_48_122
  · exact grid_19_49_126
  · exact grid_19_61_148
  · exact grid_19_64_147
  · exact grid_20_31_73
  · exact grid_20_42_112
  · exact grid_20_43_115
  · exact grid_20_48_122
  · exact grid_23_55_145
  · exact grid_24_51_126

theorem remaining_from_clip22 : GridOn remainingClip22 ↔ GridOn remaining23 := by
  rw [← remaining_exact23]
  constructor
  · intro h a b c hm
    exact h a b c (List.mem_filter.mp hm).1
  intro h a b c hm
  by_cases hs : (a,b,c) ∈ selected23
  · exact selected_grid23 a b c hs
  exact h a b c (List.mem_filter.mpr ⟨hm,decide_eq_true hs⟩)

theorem remaining_iff23 : GridOn prior ↔ GridOn remaining23 :=
  remaining_iff_clip22.trans remaining_from_clip22

#print axioms selected_exact23
#print axioms remaining_exact23
#print axioms remaining_count23
#print axioms selected_grid23
#print axioms remaining_iff23
end RectangularH3.Packet.Crop

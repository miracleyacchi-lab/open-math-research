import MidAllMaskClipDone
import MidAllMaskResidualNext

namespace RectangularH3.Packet.AllMaskClip
open SplitClip AllMask

set_option maxHeartbeats 4800000
set_option maxRecDepth 6500

def selectedClip22 : List (Nat × Nat × Nat) := [
  (19,26,79), (21,23,78), (21,27,72), (21,27,77), (21,31,94), (24,26,90)]

def remainingClip22 : List (Nat × Nat × Nat) := [
  (13,16,34), (13,21,42), (13,22,39), (13,37,87), (13,38,54), (13,43,100),
  (13,53,70), (13,54,72), (13,61,81), (13,62,81), (13,63,81), (13,63,83),
  (14,15,32), (14,19,36), (14,19,54), (14,20,42), (14,24,42), (14,24,51),
  (15,15,33), (15,15,39), (15,19,54), (15,26,45), (15,26,72), (15,49,116),
  (15,61,82), (15,62,81), (16,16,46), (16,20,40), (16,20,41), (16,26,54),
  (16,28,48), (16,31,84), (16,44,110), (16,46,68), (16,63,83), (16,64,84),
  (17,17,37), (17,17,38), (17,19,45), (17,19,56), (17,22,64), (17,29,65),
  (17,31,85), (17,34,78), (17,35,84), (17,52,72), (17,55,132), (17,64,85),
  (18,18,43), (18,20,46), (18,21,42), (18,22,45), (18,23,60), (18,24,66),
  (18,25,46), (18,32,54), (19,21,43), (19,23,46), (19,23,56), (19,23,61),
  (19,24,52), (19,25,47), (19,25,67), (19,28,56), (19,34,57), (19,34,65),
  (19,48,122), (19,49,126), (19,58,80), (19,60,82), (19,61,84), (19,61,148),
  (19,62,86), (19,64,147), (20,20,53), (20,20,69), (20,21,44), (20,21,53),
  (20,22,45), (20,23,47), (20,26,79), (20,28,60), (20,29,71), (20,31,73),
  (20,36,60), (20,42,112), (20,43,115), (20,48,122), (20,58,84), (20,62,85),
  (21,21,46), (21,24,50), (21,26,52), (21,27,57), (21,28,52), (21,30,73),
  (21,38,63), (22,22,47), (22,23,48), (22,23,52), (22,24,50), (22,25,68),
  (22,27,56), (22,27,66), (22,28,55), (22,31,56), (22,31,57), (22,33,82),
  (22,38,66), (22,40,66), (23,23,49), (23,23,51), (23,23,55), (23,25,67),
  (23,25,68), (23,25,70), (23,26,54), (23,27,53), (23,27,54), (23,28,54),
  (23,28,67), (23,30,60), (23,31,57), (23,31,58), (23,31,59), (23,31,79),
  (23,32,77), (23,35,62), (23,42,69), (23,43,73), (23,55,145), (24,24,63),
  (24,25,57), (24,25,59), (24,25,64), (24,25,70), (24,26,65), (24,27,54),
  (24,27,62), (24,28,57), (24,28,58), (24,30,59), (24,31,58), (24,31,64),
  (24,31,78), (24,32,76), (24,35,70), (24,42,69), (24,44,72), (24,51,126)]

theorem remaining_exact_clip22 :
    remaining22.filter (fun k => decide (k ∉ selectedClip22)) = remainingClip22 := by decide +kernel

theorem remaining_count_clip22 :
    selectedClip22.length = 6 ∧ remainingClip22.length = 150 := by decide +kernel

theorem selected_grid_clip22 : GridOn selectedClip22 := by
  intro a b c h
  simp only [selectedClip22,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩
  · exact gridclip_19_26_79
  · exact gridclip_21_23_78
  · exact gridclip_21_27_72
  · exact gridclip_21_27_77
  · exact gridclip_21_31_94
  · exact gridclip_24_26_90

theorem remaining_iff_clip22 : GridOn prior ↔ GridOn remainingClip22 := by
  rw [remaining_iff22,← remaining_exact_clip22]
  constructor
  · intro h a b c hm
    exact h a b c (List.mem_filter.mp hm).1
  intro h a b c hm
  by_cases hs : (a,b,c) ∈ selectedClip22
  · exact selected_grid_clip22 a b c hs
  exact h a b c (List.mem_filter.mpr ⟨hm,decide_eq_true hs⟩)

#print axioms remaining_count_clip22
#print axioms remaining_exact_clip22
#print axioms selected_grid_clip22
#print axioms remaining_iff_clip22
end RectangularH3.Packet.AllMaskClip

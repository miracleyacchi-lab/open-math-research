import MidColorDone0
import MidColorDone1
import MidColorDone2
import MidColorDone3


namespace RectangularH3.Packet.Color
open SplitClip Crop

set_option maxHeartbeats 10000000
set_option maxRecDepth 9000

abbrev selected24 : List (Nat × Nat × Nat) :=
  selected24Block0 ++ (selected24Block1 ++ (selected24Block2 ++ (selected24Block3)))

def remaining24 : List (Nat × Nat × Nat) := [
  (13,16,34), (13,22,39), (13,38,54), (13,53,70), (13,54,72), (13,61,81),
  (13,62,81), (13,63,81), (13,63,83), (14,15,32), (14,19,36), (14,24,42),
  (15,15,33), (15,15,39), (15,26,45), (15,61,82), (15,62,81), (16,20,40),
  (16,20,41), (16,28,48), (16,46,68), (16,63,83), (16,64,84), (17,17,37),
  (17,17,38), (17,52,72), (17,64,85), (18,18,43), (18,20,46), (18,21,42),
  (18,22,45), (18,25,46), (18,32,54), (19,21,43), (19,23,46), (19,25,47),
  (19,28,56), (19,34,57), (19,58,80), (19,60,82), (19,61,84), (19,62,86),
  (20,21,44), (20,22,45), (20,23,47), (20,36,60), (20,58,84), (20,62,85),
  (21,21,46), (21,24,50), (21,26,52), (21,27,57), (21,28,52), (21,38,63),
  (22,22,47), (22,23,48), (22,23,52), (22,24,50), (22,27,56), (22,28,55),
  (22,31,56), (22,31,57), (22,38,66), (22,40,66), (23,23,49), (23,23,51),
  (23,23,55), (23,26,54), (23,27,53), (23,27,54), (23,28,54), (23,30,60),
  (23,31,57), (23,31,58), (23,31,59), (23,35,62), (23,42,69), (23,43,73),
  (24,25,59), (24,27,54), (24,28,57), (24,28,58), (24,30,59), (24,31,58),
  (24,31,64), (24,42,69), (24,44,72)]

theorem remaining_exact24 :
    remaining23.filter (fun k => decide (k ∉ selected24)) = remaining24 := by decide +kernel

theorem selected_exact24 :
    selected24.filter (fun k => decide (k ∈ remaining23)) = selected24 ∧
      selected24.Nodup := by decide +kernel

theorem remaining_count24 :
    selected24.length = 42 ∧ remaining24.length = 87 := by decide +kernel

theorem selected_grid24 : GridOn selected24 := by
  intro a b c h
  rcases List.mem_append.mp h with hm|h
  · exact sound24Block0 a b c hm
  rcases List.mem_append.mp h with hm|h
  · exact sound24Block1 a b c hm
  rcases List.mem_append.mp h with hm|h
  · exact sound24Block2 a b c hm
  exact sound24Block3 a b c h

theorem remaining_from_23 : GridOn remaining23 ↔ GridOn remaining24 := by
  rw [← remaining_exact24]
  constructor
  · intro h a b c hm
    exact h a b c (List.mem_filter.mp hm).1
  intro h a b c hm
  by_cases hs : (a,b,c) ∈ selected24
  · exact selected_grid24 a b c hs
  exact h a b c (List.mem_filter.mpr ⟨hm,decide_eq_true hs⟩)

theorem remaining_iff24 : GridOn prior ↔ GridOn remaining24 :=
  remaining_iff23.trans remaining_from_23

#print axioms selected_exact24
#print axioms remaining_exact24
#print axioms remaining_count24
#print axioms selected_grid24
#print axioms remaining_iff24
end RectangularH3.Packet.Color

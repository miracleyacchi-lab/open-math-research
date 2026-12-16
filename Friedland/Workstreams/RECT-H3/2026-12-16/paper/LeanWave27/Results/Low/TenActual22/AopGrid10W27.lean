import AopRoute10W27
import SplitFin26
import SplitGridBridge26
import SplitLeaf26

namespace RectangularH3.SubmissionWave27
open Split26 SplitRoute26
set_option maxRecDepth 4096
set_option maxHeartbeats 64000000

theorem grid_10_11_12 : GridSpan 10 11 12 43 :=
  grid_of_realized (route_sound small_realized route_10_11_12)

theorem grid_10_11_14 : GridSpan 10 11 14 47 :=
  grid_of_realized (route_sound small_realized route_10_11_14)

theorem grid_10_11_15 : GridSpan 10 11 15 49 :=
  grid_of_realized (route_sound small_realized route_10_11_15)

theorem grid_10_14_15 : GridSpan 10 14 15 57 :=
  grid_of_realized (route_sound small_realized route_10_14_15)

theorem grid_10_15_17 : GridSpan 10 15 17 64 :=
  grid_of_realized (route_sound small_realized route_10_15_17)

theorem grid_10_15_18 : GridSpan 10 15 18 66 :=
  grid_of_realized (route_sound small_realized route_10_15_18)

theorem grid_10_15_19 : GridSpan 10 15 19 68 :=
  grid_of_realized (route_sound small_realized route_10_15_19)

theorem grid_10_16_19 : GridSpan 10 16 19 71 :=
  grid_of_realized (route_sound small_realized route_10_16_19)

theorem grid_10_19_20 : GridSpan 10 19 20 81 :=
  grid_of_realized (route_sound small_realized route_10_19_20)

theorem grid_10_21_23 : GridSpan 10 21 23 93 :=
  grid_of_realized (route_sound small_realized route_10_21_23)

theorem grid_10_27_32 : GridSpan 10 27 32 129 :=
  grid_of_realized (route_sound small_realized route_10_27_32)

theorem grid_10_33_35 : GridSpan 10 33 35 152 :=
  grid_of_realized (route_sound small_realized route_10_33_35)

theorem grid_10_34_36 : GridSpan 10 34 36 157 :=
  grid_of_realized (route_sound small_realized route_10_34_36)

theorem grid_10_41_44 : GridSpan 10 41 44 194 :=
  grid_of_realized (route_sound small_realized route_10_41_44)

theorem grid_10_42_45 : GridSpan 10 42 45 199 :=
  grid_of_realized (route_sound small_realized route_10_42_45)

theorem grid_10_48_49 : GridSpan 10 48 49 224 :=
  grid_of_realized (route_sound small_realized route_10_48_49)

theorem grid_10_49_50 : GridSpan 10 49 50 229 :=
  grid_of_realized (route_sound small_realized route_10_49_50)

theorem grid_10_55_59 : GridSpan 10 55 59 266 :=
  grid_of_realized (route_sound small_realized route_10_55_59)

theorem grid_10_70_72 : GridSpan 10 70 72 336 :=
  grid_of_realized (route_sound small_realized route_10_70_72)

theorem grid_10_91_96 : GridSpan 10 91 96 448 :=
  grid_of_realized (route_sound small_realized route_10_91_96)

theorem grid_10_132_135 : GridSpan 10 132 135 648 :=
  grid_of_realized (route_sound small_realized route_10_132_135)

theorem grid_10_153_154 : GridSpan 10 153 154 748 :=
  grid_of_realized (route_sound small_realized route_10_153_154)

theorem grid_7_70_72 : GridSpan 7 70 72 240 :=
  grid_of_realized (route_sound small_realized route_7_70_72)

theorem grid_7_39_40 : GridSpan 7 39 40 130 :=
  grid_of_realized (route_sound small_realized route_7_39_40)

def tenChecked27 : List (ℕ × ℕ) := [(11, 1), (11, 3), (11, 4), (14, 1), (15, 2), (15, 3), (15, 4), (16, 3), (19, 1), (21, 2), (27, 5), (33, 2), (34, 2), (41, 3), (42, 3), (48, 1), (49, 1), (55, 4), (70, 2), (91, 5), (132, 3), (153, 1)]
theorem ten_checked27 (b d : ℕ) (h : (b,d) ∈ tenChecked27) :
    GridSpan 10 b (b+d) (expected 10 b (b+d)) := by
  simp only [tenChecked27, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact grid_10_11_12
  · exact grid_10_11_14
  · exact grid_10_11_15
  · exact grid_10_14_15
  · exact grid_10_15_17
  · exact grid_10_15_18
  · exact grid_10_15_19
  · exact grid_10_16_19
  · exact grid_10_19_20
  · exact grid_10_21_23
  · exact grid_10_27_32
  · exact grid_10_33_35
  · exact grid_10_34_36
  · exact grid_10_41_44
  · exact grid_10_42_45
  · exact grid_10_48_49
  · exact grid_10_49_50
  · exact grid_10_55_59
  · exact grid_10_70_72
  · exact grid_10_91_96
  · exact grid_10_132_135
  · exact grid_10_153_154

#print axioms grid_7_70_72
#print axioms grid_7_39_40
#print axioms ten_checked27
end RectangularH3.SubmissionWave27

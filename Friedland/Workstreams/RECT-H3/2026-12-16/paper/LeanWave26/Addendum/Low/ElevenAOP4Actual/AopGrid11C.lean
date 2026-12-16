import AopRoute11C
import SplitFin26
import SplitGridBridge26
import SplitLeaf26

namespace RectangularH3.SubmissionWave26
open Split26 SplitRoute26
set_option maxRecDepth 4096
set_option maxHeartbeats 64000000
theorem eleven_grid_106_107 : GridSpan 11 106 107 562 :=
  grid_of_realized (route_sound small_realized route_11_106_107)

theorem eleven_grid_147_152 : GridSpan 11 147 152 798 :=
  grid_of_realized (route_sound small_realized route_11_147_152)

theorem eleven_grid_192_195 : GridSpan 11 192 195 1040 :=
  grid_of_realized (route_sound small_realized route_11_192_195)

theorem eleven_grid_215_216 : GridSpan 11 215 216 1161 :=
  grid_of_realized (route_sound small_realized route_11_215_216)

def elevenCheckedC : List (ℕ × ℕ) := [(106, 1), (147, 5), (192, 3), (215, 1)]
theorem eleven_checkedC (b d : ℕ) (h : (b,d) ∈ elevenCheckedC) :
    GridSpan 11 b (b+d) (expected 11 b (b+d)) := by
  simp only [elevenCheckedC, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact eleven_grid_106_107
  · exact eleven_grid_147_152
  · exact eleven_grid_192_195
  · exact eleven_grid_215_216

#print axioms eleven_checkedC
end RectangularH3.SubmissionWave26

import AopRoute11D27
import SplitFin26
import SplitGridBridge26
import SplitLeaf26

namespace RectangularH3.SubmissionWave26
open Split26 SplitRoute26
set_option maxRecDepth 4096
set_option maxHeartbeats 64000000
theorem eleven_grid_80_82 : GridSpan 11 80 82 422 :=
  grid_of_realized (route_sound small_realized route_11_80_82)

theorem eleven_grid_114_118 : GridSpan 11 114 118 614 :=
  grid_of_realized (route_sound small_realized route_11_114_118)

theorem eleven_grid_137_139 : GridSpan 11 137 139 735 :=
  grid_of_realized (route_sound small_realized route_11_137_139)

theorem eleven_grid_240_246 : GridSpan 11 240 246 1312 :=
  grid_of_realized (route_sound small_realized route_11_240_246)

theorem eleven_grid_351_355 : GridSpan 11 351 355 1917 :=
  grid_of_realized (route_sound small_realized route_11_351_355)

theorem eleven_grid_418_420 : GridSpan 11 418 420 2280 :=
  grid_of_realized (route_sound small_realized route_11_418_420)

def elevenCheckedD27 : List (ℕ × ℕ) := [(80, 2), (114, 4), (137, 2), (240, 6), (351, 4), (418, 2)]
theorem eleven_checkedD27 (b d : ℕ) (h : (b,d) ∈ elevenCheckedD27) :
    GridSpan 11 b (b+d) (expected 11 b (b+d)) := by
  simp only [elevenCheckedD27, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact eleven_grid_80_82
  · exact eleven_grid_114_118
  · exact eleven_grid_137_139
  · exact eleven_grid_240_246
  · exact eleven_grid_351_355
  · exact eleven_grid_418_420

#print axioms eleven_checkedD27
end RectangularH3.SubmissionWave26

import Edge907_48_48_184
import Edge907_49_49_172
import Edge907_49_49_171
import Edge907_48_55_186
import Edge907_51_52_219
import Edge907_52_53_198
import Edge907_54_54_211
import Edge907_55_56_226
import Edge907_56_57_236
import Edge907_56_57_235
import Edge907_54_57_196
import Edge907_49_67_214
import Edge907_48_52_179
import Edge907_50_50_182
import Edge907_55_55_221
import Edge907_57_59_222
import Read908
namespace RectangularH3.Upper.Ridge.Fine
open Route906
set_option Elab.async false
set_option maxHeartbeats 38000000
set_option maxRecDepth 155000
set_option exponentiation.threshold 32000000
def hits909 : List (ℕ×ℕ×ℕ) := [(48,48,184),(49,49,172),(49,49,171),(48,55,186),(51,52,219),(52,53,198),(54,54,211),(55,56,226),(56,57,236),(56,57,235),(54,57,196),(49,67,214),(48,52,179),(50,50,182),(55,55,221),(57,59,222)]
theorem all909 : ∀x∈hits909,GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  simp only [hits909,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Read908.grid (z:=p48_48_184) (y:=f48_48_184) val48_48_184
  · exact Read908.grid (z:=p49_49_172) (y:=f49_49_172) val49_49_172
  · exact Read908.grid (z:=p49_49_171) (y:=f49_49_171) val49_49_171
  · exact Read908.grid (z:=p48_55_186) (y:=f48_55_186) val48_55_186
  · exact Read908.grid (z:=p51_52_219) (y:=f51_52_219) val51_52_219
  · exact Read908.grid (z:=p52_53_198) (y:=f52_53_198) val52_53_198
  · exact Read908.grid (z:=p54_54_211) (y:=f54_54_211) val54_54_211
  · exact Read908.grid (z:=p55_56_226) (y:=f55_56_226) val55_56_226
  · exact Read908.grid (z:=p56_57_236) (y:=f56_57_236) val56_57_236
  · exact Read908.grid (z:=p56_57_235) (y:=f56_57_235) val56_57_235
  · exact Read908.grid (z:=p54_57_196) (y:=f54_57_196) val54_57_196
  · exact Read908.grid (z:=p49_67_214) (y:=f49_67_214) val49_67_214
  · exact Read908.grid (z:=p48_52_179) (y:=f48_52_179) val48_52_179
  · exact Read908.grid (z:=p50_50_182) (y:=f50_50_182) val50_50_182
  · exact Read908.grid (z:=p55_55_221) (y:=f55_55_221) val55_55_221
  · exact Read908.grid (z:=p57_59_222) (y:=f57_59_222) val57_59_222
#print axioms all909
end RectangularH3.Upper.Ridge.Fine

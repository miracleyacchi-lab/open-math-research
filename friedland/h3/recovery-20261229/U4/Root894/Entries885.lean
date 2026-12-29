import Point884
import Tight883_0
import Tight883_14
import Tight883_28
namespace RectangularH3.Upper.Ridge.Fine
set_option Elab.async false
set_option maxHeartbeats 680000000
set_option maxRecDepth 169000
def hits885 : List (ℕ×ℕ×ℕ) := [(48,48,163),(48,49,168),(48,49,167),(48,50,172),(48,50,171),(49,50,176),(49,51,203),(50,50,180),(50,53,218),(50,54,195),(51,53,196),(52,52,196),(48,57,198),(50,56,204),(50,56,203),(50,56,202),(53,53,203),(53,56,217),(56,56,231),(56,58,240),(48,50,162),(51,57,185),(57,62,233),(60,63,223),(61,62,223),(59,65,227),(58,68,235),(62,64,237),(63,63,237),(58,69,239),(59,68,240),(60,67,241),(62,65,242),(63,64,242),(63,65,247),(64,64,247),(59,70,249),(60,69,250),(62,67,251),(60,71,259),(63,68,261),(64,67,261)]
theorem all885 : ∀ x∈hits885,GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  simp only [hits885,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact point884 Mini.Stair.fit48_48_163
  · exact point884 Mini.Stair.fit48_49_168
  · exact point884 Mini.Stair.fit48_49_167
  · exact point884 Mini.Stair.fit48_50_172
  · exact point884 Mini.Stair.fit48_50_171
  · exact point884 Mini.Stair.fit49_50_176
  · exact point884 Mini.Stair.fit49_51_203
  · exact point884 Mini.Stair.fit50_50_180
  · exact Eight.swap730 (point884 Mini.Stair.fit50_53_218)
  · exact point884 Mini.Stair.fit50_54_195
  · exact point884 Mini.Stair.fit51_53_196
  · exact point884 Mini.Stair.fit52_52_196
  · exact point884 Mini.Stair.fit48_57_198
  · exact point884 Mini.Stair.fit50_56_204
  · exact point884 Mini.Stair.fit50_56_203
  · exact point884 Mini.Stair.fit50_56_202
  · exact point884 Mini.Stair.fit53_53_203
  · exact point884 Mini.Stair.fit53_56_217
  · exact point884 Mini.Stair.fit56_56_231
  · exact point884 Mini.Stair.fit56_58_240
  · exact Eight.swap730 (point884 Mini.Stair.fit48_50_162)
  · exact point884 Mini.Stair.fit51_57_185
  · exact point884 Mini.Stair.fit57_62_233
  · exact point884 Mini.Stair.fit60_63_223
  · exact point884 Mini.Stair.fit61_62_223
  · exact point884 Mini.Stair.fit59_65_227
  · exact point884 Mini.Stair.fit58_68_235
  · exact point884 Mini.Stair.fit62_64_237
  · exact point884 Mini.Stair.fit63_63_237
  · exact point884 Mini.Stair.fit58_69_239
  · exact point884 Mini.Stair.fit59_68_240
  · exact point884 Mini.Stair.fit60_67_241
  · exact point884 Mini.Stair.fit62_65_242
  · exact point884 Mini.Stair.fit63_64_242
  · exact point884 Mini.Stair.fit63_65_247
  · exact point884 Mini.Stair.fit64_64_247
  · exact point884 Mini.Stair.fit59_70_249
  · exact point884 Mini.Stair.fit60_69_250
  · exact point884 Mini.Stair.fit62_67_251
  · exact point884 Mini.Stair.fit60_71_259
  · exact point884 Mini.Stair.fit63_68_261
  · exact point884 Mini.Stair.fit64_67_261
#print axioms all885
end RectangularH3.Upper.Ridge.Fine

import Far886_0
import Far886_10
import Far886_20
import CircularBridge
namespace RectangularH3.Upper.Ridge.Fine
open Ring870
set_option Elab.async false
set_option maxHeartbeats 540000000
set_option maxRecDepth 166000
set_option exponentiation.threshold 32000000
def hits887 : List (ℕ×ℕ×ℕ) := [(48,49,166),(48,50,170),(49,51,179),(48,53,183),(49,52,156),(49,54,164),(49,55,168),(48,57,171),(52,53,173),(51,55,177),(48,59,179),(49,58,180),(51,56,181),(53,54,182),(52,56,186),(53,55,186),(54,54,186),(48,62,190),(55,55,195),(48,64,198),(49,64,204),(53,61,211),(57,57,212),(48,67,208),(52,63,214),(53,62,215),(57,58,217),(63,65,246)]
theorem all887 : ∀ x∈hits887,GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  simp only [hits887,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact CircularBridge.fromCheck (s:=14) (z:=d48_49_166) k48_49_166
  · exact CircularBridge.fromCheck (s:=5) (z:=d48_50_170) k48_50_170
  · exact CircularBridge.fromCheck (s:=7) (z:=d49_51_179) k49_51_179
  · exact CircularBridge.fromCheck (s:=8) (z:=d48_53_183) k48_53_183
  · exact CircularBridge.fromCheck (s:=17) (z:=d49_52_156) k49_52_156
  · exact CircularBridge.fromCheck (s:=5) (z:=d49_54_164) k49_54_164
  · exact CircularBridge.fromCheck (s:=5) (z:=d49_55_168) k49_55_168
  · exact CircularBridge.fromCheck (s:=6) (z:=d48_57_171) k48_57_171
  · exact CircularBridge.fromCheck (s:=6) (z:=d52_53_173) k52_53_173
  · exact CircularBridge.fromCheck (s:=6) (z:=d51_55_177) k51_55_177
  · exact CircularBridge.fromCheck (s:=5) (z:=d48_59_179) k48_59_179
  · exact CircularBridge.fromCheck (s:=5) (z:=d49_58_180) k49_58_180
  · exact CircularBridge.fromCheck (s:=7) (z:=d51_56_181) k51_56_181
  · exact CircularBridge.fromCheck (s:=5) (z:=d53_54_182) k53_54_182
  · exact CircularBridge.fromCheck (s:=5) (z:=d52_56_186) k52_56_186
  · exact CircularBridge.fromCheck (s:=7) (z:=d53_55_186) k53_55_186
  · exact CircularBridge.fromCheck (s:=7) (z:=d54_54_186) k54_54_186
  · exact CircularBridge.fromCheck (s:=8) (z:=d48_62_190) k48_62_190
  · exact CircularBridge.fromCheck (s:=8) (z:=d55_55_195) k55_55_195
  · exact CircularBridge.fromCheck (s:=7) (z:=d48_64_198) k48_64_198
  · exact CircularBridge.fromCheck (s:=5) (z:=d49_64_204) k49_64_204
  · exact CircularBridge.fromCheck (s:=21) (z:=d53_61_211) k53_61_211
  · exact CircularBridge.fromCheck (s:=5) (z:=d57_57_212) k57_57_212
  · exact CircularBridge.fromCheck (s:=5) (z:=d48_67_208) k48_67_208
  · exact CircularBridge.fromCheck (s:=7) (z:=d52_63_214) k52_63_214
  · exact CircularBridge.fromCheck (s:=7) (z:=d53_62_215) k53_62_215
  · exact CircularBridge.fromCheck (s:=8) (z:=d57_58_217) k57_58_217
  · exact CircularBridge.fromCheck (s:=20) (z:=d63_65_246) k63_65_246
#print axioms all887
end RectangularH3.Upper.Ridge.Fine

import New899_0
import New899_9
import New899_18
import New899_27
import Swap896
namespace RectangularH3.Upper.Ridge.Fine
open Arrange
set_option Elab.async false
set_option maxHeartbeats 500000000
set_option maxRecDepth 165000
set_option exponentiation.threshold 32000000
def hits899 : List (ℕ×ℕ×ℕ) := [(50,57,206),(48,50,193),(49,49,193),(49,49,168),(48,51,171),(50,51,179),(48,54,185),(48,54,182),(50,52,186),(51,51,186),(51,51,183),(50,53,188),(49,56,197),(51,54,198),(52,53,197),(48,58,201),(52,54,203),(51,56,206),(53,54,208),(48,56,167),(52,54,177),(48,61,186),(51,58,189),(53,56,190),(54,56,193),(49,62,195),(52,59,198),(55,63,229),(59,59,230)]
theorem all899 : ∀ x∈hits899,GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  simp only [hits899,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Swap895Bridge.fromCheck (s:=s50_57_206) (z:=z50_57_206) w50_57_206
  · exact Swap895Bridge.fromCheck (s:=s48_50_193) (z:=z48_50_193) w48_50_193
  · exact Swap895Bridge.fromCheck (s:=s49_49_193) (z:=z49_49_193) w49_49_193
  · exact Swap895Bridge.fromCheck (s:=s49_49_168) (z:=z49_49_168) w49_49_168
  · exact Swap895Bridge.fromCheck (s:=s48_51_171) (z:=z48_51_171) w48_51_171
  · exact Swap895Bridge.fromCheck (s:=s50_51_179) (z:=z50_51_179) w50_51_179
  · exact Swap895Bridge.fromCheck (s:=s48_54_185) (z:=z48_54_185) w48_54_185
  · exact Swap895Bridge.fromCheck (s:=s48_54_182) (z:=z48_54_182) w48_54_182
  · exact Swap895Bridge.fromCheck (s:=s50_52_186) (z:=z50_52_186) w50_52_186
  · exact Swap895Bridge.fromCheck (s:=s51_51_186) (z:=z51_51_186) w51_51_186
  · exact Swap895Bridge.fromCheck (s:=s51_51_183) (z:=z51_51_183) w51_51_183
  · exact Swap895Bridge.fromCheck (s:=s50_53_188) (z:=z50_53_188) w50_53_188
  · exact Swap895Bridge.fromCheck (s:=s49_56_197) (z:=z49_56_197) w49_56_197
  · exact Swap895Bridge.fromCheck (s:=s51_54_198) (z:=z51_54_198) w51_54_198
  · exact Swap895Bridge.fromCheck (s:=s52_53_197) (z:=z52_53_197) w52_53_197
  · exact Swap895Bridge.fromCheck (s:=s48_58_201) (z:=z48_58_201) w48_58_201
  · exact Swap895Bridge.fromCheck (s:=s52_54_203) (z:=z52_54_203) w52_54_203
  · exact Swap895Bridge.fromCheck (s:=s51_56_206) (z:=z51_56_206) w51_56_206
  · exact Swap895Bridge.fromCheck (s:=s53_54_208) (z:=z53_54_208) w53_54_208
  · exact Swap895Bridge.fromCheck (s:=s48_56_167) (z:=z48_56_167) w48_56_167
  · exact Swap895Bridge.fromCheck (s:=s52_54_177) (z:=z52_54_177) w52_54_177
  · exact Swap895Bridge.fromCheck (s:=s48_61_186) (z:=z48_61_186) w48_61_186
  · exact Swap895Bridge.fromCheck (s:=s51_58_189) (z:=z51_58_189) w51_58_189
  · exact Swap895Bridge.fromCheck (s:=s53_56_190) (z:=z53_56_190) w53_56_190
  · exact Swap895Bridge.fromCheck (s:=s54_56_193) (z:=z54_56_193) w54_56_193
  · exact Swap895Bridge.fromCheck (s:=s49_62_195) (z:=z49_62_195) w49_62_195
  · exact Swap895Bridge.fromCheck (s:=s52_59_198) (z:=z52_59_198) w52_59_198
  · exact Swap895Bridge.fromCheck (s:=s55_63_229) (z:=z55_63_229) w55_63_229
  · exact Swap895Bridge.fromCheck (s:=s59_59_230) (z:=z59_59_230) w59_59_230
#print axioms all899
end RectangularH3.Upper.Ridge.Fine

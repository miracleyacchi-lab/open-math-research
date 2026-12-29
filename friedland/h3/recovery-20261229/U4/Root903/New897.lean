import New897_0
import New897_9
import New897_18
import New897_27
import Swap896
namespace RectangularH3.Upper.Ridge.Fine
open Arrange
set_option Elab.async false
set_option maxHeartbeats 500000000
set_option maxRecDepth 165000
set_option exponentiation.threshold 32000000
def hits897 : List (ℕ×ℕ×ℕ) := [(48,49,171),(48,49,163),(48,50,166),(49,50,173),(49,50,170),(49,51,175),(49,51,172),(50,50,204),(50,50,175),(48,53,182),(49,52,180),(50,52,184),(48,55,190),(51,52,187),(48,56,194),(50,54,193),(51,53,194),(52,52,191),(48,57,197),(49,56,195),(50,55,198),(51,54,199),(54,54,209),(50,53,171),(48,56,173),(53,53,181),(51,57,190),(48,61,188),(52,58,195),(53,60,205),(55,58,206),(53,63,219),(58,58,218),(57,61,229),(53,66,231)]
theorem all897 : ∀ x∈hits897,GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  simp only [hits897,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Swap895Bridge.fromCheck (s:=s48_49_171) (z:=z48_49_171) w48_49_171
  · exact Swap895Bridge.fromCheck (s:=s48_49_163) (z:=z48_49_163) w48_49_163
  · exact Swap895Bridge.fromCheck (s:=s48_50_166) (z:=z48_50_166) w48_50_166
  · exact Swap895Bridge.fromCheck (s:=s49_50_173) (z:=z49_50_173) w49_50_173
  · exact Swap895Bridge.fromCheck (s:=s49_50_170) (z:=z49_50_170) w49_50_170
  · exact Swap895Bridge.fromCheck (s:=s49_51_175) (z:=z49_51_175) w49_51_175
  · exact Swap895Bridge.fromCheck (s:=s49_51_172) (z:=z49_51_172) w49_51_172
  · exact Swap895Bridge.fromCheck (s:=s50_50_204) (z:=z50_50_204) w50_50_204
  · exact Swap895Bridge.fromCheck (s:=s50_50_175) (z:=z50_50_175) w50_50_175
  · exact Swap895Bridge.fromCheck (s:=s48_53_182) (z:=z48_53_182) w48_53_182
  · exact Swap895Bridge.fromCheck (s:=s49_52_180) (z:=z49_52_180) w49_52_180
  · exact Swap895Bridge.fromCheck (s:=s50_52_184) (z:=z50_52_184) w50_52_184
  · exact Swap895Bridge.fromCheck (s:=s48_55_190) (z:=z48_55_190) w48_55_190
  · exact Swap895Bridge.fromCheck (s:=s51_52_187) (z:=z51_52_187) w51_52_187
  · exact Swap895Bridge.fromCheck (s:=s48_56_194) (z:=z48_56_194) w48_56_194
  · exact Swap895Bridge.fromCheck (s:=s50_54_193) (z:=z50_54_193) w50_54_193
  · exact Swap895Bridge.fromCheck (s:=s51_53_194) (z:=z51_53_194) w51_53_194
  · exact Swap895Bridge.fromCheck (s:=s52_52_191) (z:=z52_52_191) w52_52_191
  · exact Swap895Bridge.fromCheck (s:=s48_57_197) (z:=z48_57_197) w48_57_197
  · exact Swap895Bridge.fromCheck (s:=s49_56_195) (z:=z49_56_195) w49_56_195
  · exact Swap895Bridge.fromCheck (s:=s50_55_198) (z:=z50_55_198) w50_55_198
  · exact Swap895Bridge.fromCheck (s:=s51_54_199) (z:=z51_54_199) w51_54_199
  · exact Swap895Bridge.fromCheck (s:=s54_54_209) (z:=z54_54_209) w54_54_209
  · exact Swap895Bridge.fromCheck (s:=s50_53_171) (z:=z50_53_171) w50_53_171
  · exact Swap895Bridge.fromCheck (s:=s48_56_173) (z:=z48_56_173) w48_56_173
  · exact Swap895Bridge.fromCheck (s:=s53_53_181) (z:=z53_53_181) w53_53_181
  · exact Swap895Bridge.fromCheck (s:=s51_57_190) (z:=z51_57_190) w51_57_190
  · exact Swap895Bridge.fromCheck (s:=s48_61_188) (z:=z48_61_188) w48_61_188
  · exact Swap895Bridge.fromCheck (s:=s52_58_195) (z:=z52_58_195) w52_58_195
  · exact Swap895Bridge.fromCheck (s:=s53_60_205) (z:=z53_60_205) w53_60_205
  · exact Swap895Bridge.fromCheck (s:=s55_58_206) (z:=z55_58_206) w55_58_206
  · exact Swap895Bridge.fromCheck (s:=s53_63_219) (z:=z53_63_219) w53_63_219
  · exact Swap895Bridge.fromCheck (s:=s58_58_218) (z:=z58_58_218) w58_58_218
  · exact Swap895Bridge.fromCheck (s:=s57_61_229) (z:=z57_61_229) w57_61_229
  · exact Swap895Bridge.fromCheck (s:=s53_66_231) (z:=z53_66_231) w53_66_231
#print axioms all897
end RectangularH3.Upper.Ridge.Fine

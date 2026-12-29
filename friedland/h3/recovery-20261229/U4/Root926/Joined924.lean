import Case919_48_49_191
import Case919_48_50_199
import Case919_48_50_196
import Case919_50_51_184
import Case919_48_54_187
import Case919_51_51_188
import Case919_48_55_192
import Case919_49_54_192
import Case919_51_52_192
import Case919_48_56_195
import Case919_50_54_197
import Case919_51_53_198
import Case919_48_57_200
import Case919_51_54_200
import Case919_48_58_205
import Case919_48_58_203
import Case919_49_57_204
import Case919_51_55_206
import Case919_51_55_204
import Case919_52_54_207
import Case919_52_54_205
import Case919_48_59_208
import Case919_48_59_206
import Case919_50_57_208
import Case919_51_56_208
import Case919_48_60_211
import Case919_52_58_222
import Case919_55_55_223
import Count923
namespace RectangularH3.Upper.Ridge.Fine
open Mix918
set_option Elab.async false
set_option maxHeartbeats 62000000
set_option maxRecDepth 177000
set_option exponentiation.threshold 32000000
def hits924 : List (ℕ×ℕ×ℕ) := [(48,49,191),(48,50,199),(48,50,196),(50,51,184),(48,54,187),(51,51,188),(48,55,192),(49,54,192),(51,52,192),(48,56,195),(50,54,197),(51,53,198),(48,57,200),(51,54,200),(48,58,205),(48,58,203),(49,57,204),(51,55,206),(51,55,204),(52,54,207),(52,54,205),(48,59,208),(48,59,206),(50,57,208),(51,56,208),(48,60,211),(52,58,222),(55,55,223)]
theorem all924 : ∀x∈hits924,GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  simp only [hits924,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Join914.fromCheck (z:=p48_49_191) (y:=f48_49_191) val48_49_191
  · exact Join914.fromCheck (z:=p48_50_199) (y:=f48_50_199) val48_50_199
  · exact Join914.fromCheck (z:=p48_50_196) (y:=f48_50_196) val48_50_196
  · exact Join914.fromCheck (z:=p50_51_184) (y:=f50_51_184) val50_51_184
  · exact Join914.fromCheck (z:=p48_54_187) (y:=f48_54_187) val48_54_187
  · exact Join914.fromCheck (z:=p51_51_188) (y:=f51_51_188) val51_51_188
  · exact Join914.fromCheck (z:=p48_55_192) (y:=f48_55_192) val48_55_192
  · exact Join914.fromCheck (z:=p49_54_192) (y:=f49_54_192) val49_54_192
  · exact Join914.fromCheck (z:=p51_52_192) (y:=f51_52_192) val51_52_192
  · exact Join914.fromCheck (z:=p48_56_195) (y:=f48_56_195) val48_56_195
  · exact Join914.fromCheck (z:=p50_54_197) (y:=f50_54_197) val50_54_197
  · exact Join914.fromCheck (z:=p51_53_198) (y:=f51_53_198) val51_53_198
  · exact Join914.fromCheck (z:=p48_57_200) (y:=f48_57_200) val48_57_200
  · exact Join914.fromCheck (z:=p51_54_200) (y:=f51_54_200) val51_54_200
  · exact Join914.fromCheck (z:=p48_58_205) (y:=f48_58_205) val48_58_205
  · exact Join914.fromCheck (z:=p48_58_203) (y:=f48_58_203) val48_58_203
  · exact Join914.fromCheck (z:=p49_57_204) (y:=f49_57_204) val49_57_204
  · exact Join914.fromCheck (z:=p51_55_206) (y:=f51_55_206) val51_55_206
  · exact Join914.fromCheck (z:=p51_55_204) (y:=f51_55_204) val51_55_204
  · exact Join914.fromCheck (z:=p52_54_207) (y:=f52_54_207) val52_54_207
  · exact Join914.fromCheck (z:=p52_54_205) (y:=f52_54_205) val52_54_205
  · exact Join914.fromCheck (z:=p48_59_208) (y:=f48_59_208) val48_59_208
  · exact Join914.fromCheck (z:=p48_59_206) (y:=f48_59_206) val48_59_206
  · exact Join914.fromCheck (z:=p50_57_208) (y:=f50_57_208) val50_57_208
  · exact Join914.fromCheck (z:=p51_56_208) (y:=f51_56_208) val51_56_208
  · exact Join914.fromCheck (z:=p48_60_211) (y:=f48_60_211) val48_60_211
  · exact Join914.fromCheck (z:=p52_58_222) (y:=f52_58_222) val52_58_222
  · exact Join914.fromCheck (z:=p55_55_223) (y:=f55_55_223) val55_55_223
#print axioms all924
end RectangularH3.Upper.Ridge.Fine

import Map871
import CircularBridge
import Round870_10_0
import Round870_10_10
import Round870_10_20
import Round870_10_30
import Round870_10_40
import Round870_10_50
import Round870_10_60
import Round870_10_70
import Round870_10_80
import Round870_10_90
import Round870_10_100
import Round870_10_110
import Round870_10_120
import Round870_10_130
import Round870_10_140
import Round870_10_150
import Round870_10_160
import Round870_10_170
namespace RectangularH3.Upper.Ridge.Fine
open Ring870
set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 160000
set_option exponentiation.threshold 32000000
theorem line10_94 : ∀x∈Mini.Pool.left 10 94,x∈Mini.Pool.keep 10 94 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(48,48,155),(48,48,154),(48,48,153)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_48_155) v48_48_155)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_48_154) v48_48_154)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_48_153) v48_48_153)
theorem line10_95 : ∀x∈Mini.Pool.left 10 95,x∈Mini.Pool.keep 10 95 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(48,49,159),(48,49,158),(48,49,157)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_49_159) v48_49_159)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_49_158) v48_49_158)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_49_157) v48_49_157)
theorem line10_96 : ∀x∈Mini.Pool.left 10 96,x∈Mini.Pool.keep 10 96 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(48,50,163),(48,50,162),(49,49,163)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_50_163) v48_50_163)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z49_49_163) v49_49_163)
theorem line10_99 : ∀x∈Mini.Pool.left 10 99,x∈Mini.Pool.keep 10 99 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(48,53,160),(48,53,159),(49,52,164),(49,52,161),(49,52,158),(49,52,157),(49,52,156),(50,51,162),(50,51,159),(50,51,158),(50,51,157)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_53_160) v48_53_160)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_53_159) v48_53_159)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z49_52_164) v49_52_164)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z49_52_161) v49_52_161)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z49_52_158) v49_52_158)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z49_52_157) v49_52_157)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z50_51_162) v50_51_162)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z50_51_159) v50_51_159)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z50_51_158) v50_51_158)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z50_51_157) v50_51_157)
theorem line10_100 : ∀x∈Mini.Pool.left 10 100,x∈Mini.Pool.keep 10 100 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(48,54,165),(48,54,163),(48,54,162),(48,54,161),(48,54,160),(49,53,168),(49,53,166),(49,53,163),(49,53,162),(49,53,161),(49,53,160),(50,52,165),(50,52,162),(50,52,161),(51,51,167),(51,51,165),(51,51,164),(51,51,163),(51,51,162),(51,51,161)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_54_165) v48_54_165)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_54_163) v48_54_163)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_54_162) v48_54_162)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z48_54_161) v48_54_161)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z48_54_160) v48_54_160)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z49_53_168) v49_53_168)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z49_53_166) v49_53_166)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z49_53_163) v49_53_163)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z49_53_162) v49_53_162)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z49_53_161) v49_53_161)
  · exact .inr (CircularBridge.fromCheck (s:=4) (z:=z49_53_160) v49_53_160)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z50_52_165) v50_52_165)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z50_52_162) v50_52_162)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z50_52_161) v50_52_161)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z51_51_167) v51_51_167)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z51_51_165) v51_51_165)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z51_51_164) v51_51_164)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z51_51_163) v51_51_163)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z51_51_162) v51_51_162)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z51_51_161) v51_51_161)
theorem line10_101 : ∀x∈Mini.Pool.left 10 101,x∈Mini.Pool.keep 10 101 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(48,55,168),(48,55,166),(48,55,165),(48,55,164),(49,54,170),(49,54,168),(49,54,167),(49,54,166),(49,54,165),(49,54,164),(49,54,161),(50,53,171),(50,53,169),(50,53,167),(50,53,166),(50,53,165),(51,52,169),(51,52,167),(51,52,166),(51,52,165)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_55_168) v48_55_168)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_55_166) v48_55_166)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_55_165) v48_55_165)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z48_55_164) v48_55_164)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z49_54_170) v49_54_170)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z49_54_168) v49_54_168)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z49_54_167) v49_54_167)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z49_54_166) v49_54_166)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z49_54_165) v49_54_165)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z49_54_161) v49_54_161)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z50_53_169) v50_53_169)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z50_53_167) v50_53_167)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z50_53_166) v50_53_166)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z50_53_165) v50_53_165)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z51_52_169) v51_52_169)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z51_52_167) v51_52_167)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z51_52_166) v51_52_166)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z51_52_165) v51_52_165)
theorem line10_102 : ∀x∈Mini.Pool.left 10 102,x∈Mini.Pool.keep 10 102 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(48,56,173),(48,56,171),(48,56,169),(48,56,168),(48,56,167),(49,55,172),(49,55,170),(49,55,169),(49,55,168),(50,54,172),(50,54,170),(50,54,169),(51,53,172),(51,53,170),(51,53,169),(52,52,171),(52,52,170),(52,52,169)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_56_171) v48_56_171)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_56_169) v48_56_169)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z48_56_168) v48_56_168)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z49_55_172) v49_55_172)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z49_55_170) v49_55_170)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z49_55_169) v49_55_169)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z50_54_172) v50_54_172)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z50_54_170) v50_54_170)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z50_54_169) v50_54_169)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z51_53_172) v51_53_172)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z51_53_170) v51_53_170)
  · exact .inr (CircularBridge.fromCheck (s:=4) (z:=z51_53_169) v51_53_169)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z52_52_171) v52_52_171)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z52_52_170) v52_52_170)
  · exact .inr (CircularBridge.fromCheck (s:=4) (z:=z52_52_169) v52_52_169)
theorem line10_103 : ∀x∈Mini.Pool.left 10 103,x∈Mini.Pool.keep 10 103 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(48,57,176),(48,57,174),(48,57,173),(48,57,172),(48,57,171),(49,56,176),(49,56,174),(49,56,173),(49,56,172),(50,55,178),(50,55,176),(50,55,174),(50,55,173),(50,55,167),(51,54,177),(51,54,174),(51,54,173),(51,54,170),(52,53,175),(52,53,174),(52,53,173),(52,53,171)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_57_176) v48_57_176)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_57_174) v48_57_174)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_57_173) v48_57_173)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z48_57_172) v48_57_172)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z49_56_176) v49_56_176)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z49_56_174) v49_56_174)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z49_56_173) v49_56_173)
  · exact .inr (CircularBridge.fromCheck (s:=4) (z:=z49_56_172) v49_56_172)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z50_55_176) v50_55_176)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z50_55_174) v50_55_174)
  · exact .inr (CircularBridge.fromCheck (s:=3) (z:=z50_55_173) v50_55_173)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z50_55_167) v50_55_167)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z51_54_177) v51_54_177)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z51_54_174) v51_54_174)
  · exact .inr (CircularBridge.fromCheck (s:=4) (z:=z51_54_173) v51_54_173)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z51_54_170) v51_54_170)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z52_53_175) v52_53_175)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z52_53_174) v52_53_174)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=3) (z:=z52_53_171) v52_53_171)
theorem line10_104 : ∀x∈Mini.Pool.left 10 104,x∈Mini.Pool.keep 10 104 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(48,58,179),(48,58,177),(48,58,176),(48,58,175),(48,58,172),(49,57,178),(49,57,177),(49,57,176),(50,56,177),(50,56,172),(51,55,180),(51,55,178),(51,55,177),(51,55,173),(52,54,184),(52,54,182),(52,54,180),(52,54,178),(52,54,177),(53,53,181),(53,53,179),(53,53,178),(53,53,175)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_58_179) v48_58_179)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_58_177) v48_58_177)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z48_58_176) v48_58_176)
  · exact .inr (CircularBridge.fromCheck (s:=4) (z:=z48_58_175) v48_58_175)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_58_172) v48_58_172)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z49_57_178) v49_57_178)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z49_57_177) v49_57_177)
  · exact .inr (CircularBridge.fromCheck (s:=4) (z:=z49_57_176) v49_57_176)
  · exact .inr (CircularBridge.fromCheck (s:=3) (z:=z50_56_177) v50_56_177)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z50_56_172) v50_56_172)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z51_55_180) v51_55_180)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z51_55_178) v51_55_178)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z51_55_173) v51_55_173)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z52_54_184) v52_54_184)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z52_54_182) v52_54_182)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z52_54_180) v52_54_180)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z52_54_178) v52_54_178)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z53_53_179) v53_53_179)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z53_53_178) v53_53_178)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z53_53_175) v53_53_175)
theorem line10_105 : ∀x∈Mini.Pool.left 10 105,x∈Mini.Pool.keep 10 105 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(48,59,182),(48,59,180),(48,59,179),(49,58,183),(49,58,181),(49,58,180),(50,57,183),(50,57,181),(51,56,185),(51,56,183),(51,56,181),(51,56,177),(52,55,184),(52,55,182),(52,55,178),(53,54,183),(53,54,182),(53,54,179),(53,54,176),(53,54,175)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_59_182) v48_59_182)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z48_59_180) v48_59_180)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z49_58_183) v49_58_183)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z49_58_181) v49_58_181)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z50_57_183) v50_57_183)
  · exact .inr (CircularBridge.fromCheck (s:=3) (z:=z50_57_181) v50_57_181)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z51_56_185) v51_56_185)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z51_56_183) v51_56_183)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z51_56_177) v51_56_177)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z52_55_184) v52_55_184)
  · exact .inr (CircularBridge.fromCheck (s:=3) (z:=z52_55_182) v52_55_182)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z52_55_178) v52_55_178)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z53_54_183) v53_54_183)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z53_54_179) v53_54_179)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z53_54_176) v53_54_176)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z53_54_175) v53_54_175)
theorem line10_106 : ∀x∈Mini.Pool.left 10 106,x∈Mini.Pool.keep 10 106 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(48,60,185),(49,59,185),(50,58,189),(50,58,187),(50,58,185),(51,57,190),(51,57,188),(51,57,186),(51,57,185),(52,56,186),(53,55,186),(53,55,183),(54,54,186),(54,54,182)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z48_60_185) v48_60_185)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z49_59_185) v49_59_185)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z50_58_189) v50_58_189)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z50_58_187) v50_58_187)
  · exact .inr (CircularBridge.fromCheck (s:=3) (z:=z50_58_185) v50_58_185)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z51_57_188) v51_57_188)
  · exact .inr (CircularBridge.fromCheck (s:=3) (z:=z51_57_186) v51_57_186)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z53_55_183) v53_55_183)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z54_54_182) v54_54_182)
theorem line10_107 : ∀x∈Mini.Pool.left 10 107,x∈Mini.Pool.keep 10 107 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(48,61,188),(48,61,186),(49,60,190),(49,60,188),(50,59,189),(50,59,186),(51,58,193),(51,58,191),(51,58,189),(52,57,191),(52,57,188),(53,56,192),(53,56,190),(54,55,188)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z49_60_190) v49_60_190)
  · exact .inr (CircularBridge.fromCheck (s:=4) (z:=z49_60_188) v49_60_188)
  · exact .inr (CircularBridge.fromCheck (s:=4) (z:=z50_59_189) v50_59_189)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z50_59_186) v50_59_186)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z51_58_193) v51_58_193)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z51_58_191) v51_58_191)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z52_57_191) v52_57_191)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z52_57_188) v52_57_188)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z53_56_192) v53_56_192)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z54_55_188) v54_55_188)
theorem line10_108 : ∀x∈Mini.Pool.left 10 108,x∈Mini.Pool.keep 10 108 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(48,62,190),(49,61,192),(50,60,190),(51,59,194),(52,58,195),(52,58,190),(53,57,191),(54,56,193),(55,55,195),(55,55,192)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=4) (z:=z49_61_192) v49_61_192)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z50_60_190) v50_60_190)
  · exact .inr (CircularBridge.fromCheck (s:=4) (z:=z51_59_194) v51_59_194)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z52_58_190) v52_58_190)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z53_57_191) v53_57_191)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z55_55_192) v55_55_192)
theorem line10_109 : ∀x∈Mini.Pool.left 10 109,x∈Mini.Pool.keep 10 109 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(48,63,195),(49,62,197),(49,62,195),(50,61,194),(51,60,195),(52,59,198),(54,57,196),(55,56,197)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inr (CircularBridge.fromCheck (s:=3) (z:=z48_63_195) v48_63_195)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z49_62_197) v49_62_197)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z50_61_194) v50_61_194)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z51_60_195) v51_60_195)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z55_56_197) v55_56_197)
theorem line10_110 : ∀x∈Mini.Pool.left 10 110,x∈Mini.Pool.keep 10 110 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(48,64,200),(48,64,198),(50,62,198),(52,60,200),(54,58,200),(55,57,202),(56,56,201)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_64_200) v48_64_200)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z50_62_198) v50_62_198)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z52_60_200) v52_60_200)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z54_58_200) v54_58_200)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z55_57_202) v55_57_202)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z56_56_201) v56_56_201)
theorem line10_111 : ∀x∈Mini.Pool.left 10 111,x∈Mini.Pool.keep 10 111 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(49,64,204),(53,60,205),(54,59,205),(55,58,206),(56,57,205)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z54_59_205) v54_59_205)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z56_57_205) v56_57_205)
theorem line10_112 : ∀x∈Mini.Pool.left 10 112,x∈Mini.Pool.keep 10 112 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(50,64,210),(53,61,211),(55,59,211),(56,58,209),(57,57,212),(57,57,209),(57,57,208)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inr (CircularBridge.fromCheck (s:=3) (z:=z50_64_210) v50_64_210)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=3) (z:=z55_59_211) v55_59_211)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z56_58_209) v56_58_209)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z57_57_209) v57_57_209)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z57_57_208) v57_57_208)
theorem line10_113 : ∀x∈Mini.Pool.left 10 113,x∈Mini.Pool.keep 10 113 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(48,67,208),(52,63,214),(53,62,215),(57,58,217),(57,58,212)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z57_58_212) v57_58_212)
theorem line10_114 : ∀x∈Mini.Pool.left 10 114,x∈Mini.Pool.keep 10 114 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(49,67,214),(53,63,219),(55,61,220),(57,59,222),(57,59,219),(58,58,219),(58,58,218)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=3) (z:=z55_61_220) v55_61_220)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z57_59_219) v57_59_219)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z58_58_219) v58_58_219)
  · exact .inl (by decide +kernel)
theorem line10_115 : ∀x∈Mini.Pool.left 10 115,x∈Mini.Pool.keep 10 115 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(53,64,223),(53,64,222),(54,63,224),(56,61,226)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact .inr (CircularBridge.fromCheck (s:=4) (z:=z53_64_223) v53_64_223)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z53_64_222) v53_64_222)
  · exact .inr (CircularBridge.fromCheck (s:=4) (z:=z54_63_224) v54_63_224)
  · exact .inl (by decide +kernel)
theorem line10_116 : ∀x∈Mini.Pool.left 10 116,x∈Mini.Pool.keep 10 116 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(55,63,229),(56,62,230),(57,61,229),(59,59,230),(59,59,227)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
theorem line10_117 : ∀x∈Mini.Pool.left 10 117,x∈Mini.Pool.keep 10 117 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(53,66,231),(57,62,233)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
theorem line10_118 : ∀x∈Mini.Pool.left 10 118,x∈Mini.Pool.keep 10 118 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(57,63,237),(60,60,238)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z57_63_237) v57_63_237)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z60_60_238) v60_60_238)
theorem pack10 (l:ℕ) (lp:94≤l) (lt:l<125) : ∀x∈Mini.Pool.left 10 l,x∈Mini.Pool.keep 10 l ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  by_cases e94:l=94
  · rw [e94]
    exact line10_94
  by_cases e95:l=95
  · rw [e95]
    exact line10_95
  by_cases e96:l=96
  · rw [e96]
    exact line10_96
  by_cases e97:l=97
  · rw [e97]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e98:l=98
  · rw [e98]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e99:l=99
  · rw [e99]
    exact line10_99
  by_cases e100:l=100
  · rw [e100]
    exact line10_100
  by_cases e101:l=101
  · rw [e101]
    exact line10_101
  by_cases e102:l=102
  · rw [e102]
    exact line10_102
  by_cases e103:l=103
  · rw [e103]
    exact line10_103
  by_cases e104:l=104
  · rw [e104]
    exact line10_104
  by_cases e105:l=105
  · rw [e105]
    exact line10_105
  by_cases e106:l=106
  · rw [e106]
    exact line10_106
  by_cases e107:l=107
  · rw [e107]
    exact line10_107
  by_cases e108:l=108
  · rw [e108]
    exact line10_108
  by_cases e109:l=109
  · rw [e109]
    exact line10_109
  by_cases e110:l=110
  · rw [e110]
    exact line10_110
  by_cases e111:l=111
  · rw [e111]
    exact line10_111
  by_cases e112:l=112
  · rw [e112]
    exact line10_112
  by_cases e113:l=113
  · rw [e113]
    exact line10_113
  by_cases e114:l=114
  · rw [e114]
    exact line10_114
  by_cases e115:l=115
  · rw [e115]
    exact line10_115
  by_cases e116:l=116
  · rw [e116]
    exact line10_116
  by_cases e117:l=117
  · rw [e117]
    exact line10_117
  by_cases e118:l=118
  · rw [e118]
    exact line10_118
  by_cases e119:l=119
  · rw [e119]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e120:l=120
  · rw [e120]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e121:l=121
  · rw [e121]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e122:l=122
  · rw [e122]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e123:l=123
  · rw [e123]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e124:l=124
  · rw [e124]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  omega
#print axioms pack10
end RectangularH3.Upper.Ridge.Fine

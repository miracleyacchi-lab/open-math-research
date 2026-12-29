import Map871
import CircularBridge
import Round870_9_0
import Round870_9_10
import Round870_9_20
import Round870_9_30
import Round870_9_40
import Round870_9_50
namespace RectangularH3.Upper.Ridge.Fine
open Ring870
set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 160000
set_option exponentiation.threshold 32000000
theorem line9_94 : ∀x∈Mini.Pool.left 9 94,x∈Mini.Pool.keep 9 94 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(48,48,184),(48,48,165),(48,48,164),(48,48,163),(48,48,161),(48,48,158),(48,48,157),(48,48,156)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z48_48_165) v48_48_165)
  · exact .inr (CircularBridge.fromCheck (s:=3) (z:=z48_48_164) v48_48_164)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z48_48_161) v48_48_161)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_48_158) v48_48_158)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_48_157) v48_48_157)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_48_156) v48_48_156)
theorem line9_95 : ∀x∈Mini.Pool.left 9 95,x∈Mini.Pool.keep 9 95 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(48,49,171),(48,49,168),(48,49,167),(48,49,166),(48,49,165),(48,49,163),(48,49,162),(48,49,161),(48,49,160)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_49_165) v48_49_165)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_49_162) v48_49_162)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_49_161) v48_49_161)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_49_160) v48_49_160)
theorem line9_96 : ∀x∈Mini.Pool.left 9 96,x∈Mini.Pool.keep 9 96 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(48,50,193),(48,50,172),(48,50,171),(48,50,170),(48,50,169),(48,50,166),(49,49,193),(49,49,172),(49,49,171),(49,49,168),(49,49,165),(49,49,164)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_50_169) v48_50_169)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z49_49_165) v49_49_165)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z49_49_164) v49_49_164)
theorem line9_97 : ∀x∈Mini.Pool.left 9 97,x∈Mini.Pool.keep 9 97 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(48,51,174),(48,51,173),(48,51,171),(49,50,176),(49,50,173),(49,50,170)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inr (CircularBridge.fromCheck (s:=4) (z:=z48_51_174) v48_51_174)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_51_173) v48_51_173)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
theorem line9_98 : ∀x∈Mini.Pool.left 9 98,x∈Mini.Pool.keep 9 98 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(48,52,179),(48,52,178),(48,52,177),(48,52,174),(49,51,203),(49,51,179),(49,51,178),(49,51,175),(49,51,172),(50,50,204),(50,50,182),(50,50,180),(50,50,178),(50,50,175),(50,50,172)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=3) (z:=z48_52_178) v48_52_178)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_52_177) v48_52_177)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_52_174) v48_52_174)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z49_51_178) v49_51_178)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z50_50_178) v50_50_178)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z50_50_172) v50_50_172)
theorem line9_99 : ∀x∈Mini.Pool.left 9 99,x∈Mini.Pool.keep 9 99 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(48,53,183),(48,53,182),(48,53,181),(49,52,182),(49,52,180),(50,51,184),(50,51,183),(50,51,182),(50,51,179)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_53_181) v48_53_181)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z49_52_182) v49_52_182)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=3) (z:=z50_51_183) v50_51_183)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z50_51_182) v50_51_182)
  · exact .inl (by decide +kernel)
theorem line9_100 : ∀x∈Mini.Pool.left 9 100,x∈Mini.Pool.keep 9 100 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(48,54,187),(48,54,186),(48,54,185),(48,54,182),(49,53,186),(49,53,185),(50,52,186),(50,52,184),(50,52,181),(51,51,188),(51,51,187),(51,51,186),(51,51,183),(51,51,181)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z48_54_186) v48_54_186)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z49_53_185) v49_53_185)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z50_52_181) v50_52_181)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z51_51_187) v51_51_187)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z51_51_181) v51_51_181)
theorem line9_101 : ∀x∈Mini.Pool.left 9 101,x∈Mini.Pool.keep 9 101 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(48,55,192),(48,55,191),(48,55,190),(48,55,189),(48,55,186),(49,54,192),(49,54,191),(50,53,218),(50,53,192),(50,53,191),(50,53,190),(50,53,188),(51,52,219),(51,52,193),(51,52,192),(51,52,191),(51,52,190),(51,52,187)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_55_189) v48_55_189)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z49_54_191) v49_54_191)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z50_53_192) v50_53_192)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z50_53_191) v50_53_191)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z50_53_190) v50_53_190)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z51_52_191) v51_52_191)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z51_52_190) v51_52_190)
  · exact .inl (by decide +kernel)
theorem line9_102 : ∀x∈Mini.Pool.left 9 102,x∈Mini.Pool.keep 9 102 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(48,56,196),(48,56,195),(48,56,194),(48,56,193),(49,55,195),(49,55,194),(50,54,197),(50,54,196),(50,54,195),(50,54,193),(51,53,198),(51,53,197),(51,53,196),(51,53,195),(51,53,194),(52,52,196),(52,52,195),(52,52,191)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_56_193) v48_56_193)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z49_55_195) v49_55_195)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z49_55_194) v49_55_194)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z51_53_195) v51_53_195)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z52_52_195) v52_52_195)
  · exact .inl (by decide +kernel)
theorem line9_103 : ∀x∈Mini.Pool.left 9 103,x∈Mini.Pool.keep 9 103 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(48,57,200),(48,57,198),(48,57,197),(49,56,199),(49,56,198),(49,56,197),(49,56,195),(50,55,199),(50,55,198),(50,55,197),(51,54,200),(51,54,199),(51,54,198),(52,53,199),(52,53,198),(52,53,197)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z49_56_199) v49_56_199)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z49_56_198) v49_56_198)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z50_55_199) v50_55_199)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z50_55_197) v50_55_197)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z52_53_199) v52_53_199)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
theorem line9_104 : ∀x∈Mini.Pool.left 9 104,x∈Mini.Pool.keep 9 104 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(48,58,205),(48,58,203),(48,58,202),(48,58,201),(49,57,204),(49,57,203),(50,56,204),(50,56,203),(50,56,202),(51,55,206),(51,55,205),(51,55,204),(51,55,202),(52,54,207),(52,54,206),(52,54,205),(52,54,204),(52,54,203),(53,53,204),(53,53,203)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z51_55_202) v51_55_202)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
theorem line9_105 : ∀x∈Mini.Pool.left 9 105,x∈Mini.Pool.keep 9 105 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(48,59,208),(48,59,207),(48,59,206),(49,58,207),(50,57,209),(50,57,208),(50,57,207),(50,57,206),(51,56,209),(51,56,208),(51,56,206),(52,55,208),(52,55,207),(53,54,209),(53,54,208),(53,54,206)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z49_58_207) v49_58_207)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z52_55_207) v52_55_207)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z53_54_206) v53_54_206)
theorem line9_106 : ∀x∈Mini.Pool.left 9 106,x∈Mini.Pool.keep 9 106 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(48,60,211),(48,60,210),(54,54,211),(54,54,209)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
theorem line9_107 : ∀x∈Mini.Pool.left 9 107,x∈Mini.Pool.keep 9 107 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(53,56,217)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact .inl (by decide +kernel)
theorem line9_108 : ∀x∈Mini.Pool.left 9 108,x∈Mini.Pool.keep 9 108 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(52,58,222),(55,55,223),(55,55,221)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
theorem line9_109 : ∀x∈Mini.Pool.left 9 109,x∈Mini.Pool.keep 9 109 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(55,56,226)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact .inl (by decide +kernel)
theorem line9_110 : ∀x∈Mini.Pool.left 9 110,x∈Mini.Pool.keep 9 110 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(56,56,231)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact .inl (by decide +kernel)
theorem line9_111 : ∀x∈Mini.Pool.left 9 111,x∈Mini.Pool.keep 9 111 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(56,57,236),(56,57,235)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
theorem line9_112 : ∀x∈Mini.Pool.left 9 112,x∈Mini.Pool.keep 9 112 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(56,58,240)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact .inl (by decide +kernel)
theorem pack9 (l:ℕ) (lp:94≤l) (lt:l<117) : ∀x∈Mini.Pool.left 9 l,x∈Mini.Pool.keep 9 l ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  by_cases e94:l=94
  · rw [e94]
    exact line9_94
  by_cases e95:l=95
  · rw [e95]
    exact line9_95
  by_cases e96:l=96
  · rw [e96]
    exact line9_96
  by_cases e97:l=97
  · rw [e97]
    exact line9_97
  by_cases e98:l=98
  · rw [e98]
    exact line9_98
  by_cases e99:l=99
  · rw [e99]
    exact line9_99
  by_cases e100:l=100
  · rw [e100]
    exact line9_100
  by_cases e101:l=101
  · rw [e101]
    exact line9_101
  by_cases e102:l=102
  · rw [e102]
    exact line9_102
  by_cases e103:l=103
  · rw [e103]
    exact line9_103
  by_cases e104:l=104
  · rw [e104]
    exact line9_104
  by_cases e105:l=105
  · rw [e105]
    exact line9_105
  by_cases e106:l=106
  · rw [e106]
    exact line9_106
  by_cases e107:l=107
  · rw [e107]
    exact line9_107
  by_cases e108:l=108
  · rw [e108]
    exact line9_108
  by_cases e109:l=109
  · rw [e109]
    exact line9_109
  by_cases e110:l=110
  · rw [e110]
    exact line9_110
  by_cases e111:l=111
  · rw [e111]
    exact line9_111
  by_cases e112:l=112
  · rw [e112]
    exact line9_112
  by_cases e113:l=113
  · rw [e113]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e114:l=114
  · rw [e114]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e115:l=115
  · rw [e115]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e116:l=116
  · rw [e116]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  omega
#print axioms pack9
end RectangularH3.Upper.Ridge.Fine

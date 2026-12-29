import Map871
import CircularBridge
import Round870_11_0
import Round870_11_10
import Round870_11_20
import Round870_11_30
import Round870_11_40
import Round870_11_50
import Round870_11_60
import Round870_11_70
import Round870_11_80
import Round870_11_90
import Round870_11_100
import Round870_11_110
import Round870_11_120
import Round870_11_130
import Round870_11_140
import Round870_11_150
namespace RectangularH3.Upper.Ridge.Fine
open Ring870
set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 160000
set_option exponentiation.threshold 32000000
theorem line11_102 : ∀x∈Mini.Pool.left 11 102,x∈Mini.Pool.keep 11 102 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(48,56,154)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_56_154) v48_56_154)
theorem line11_104 : ∀x∈Mini.Pool.left 11 104,x∈Mini.Pool.keep 11 104 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(49,57,162)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z49_57_162) v49_57_162)
theorem line11_121 : ∀x∈Mini.Pool.left 11 121,x∈Mini.Pool.keep 11 121 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(48,75,212),(48,75,211),(49,74,211),(50,73,214),(51,72,217),(51,72,216),(53,70,220),(53,70,219),(53,70,218),(54,69,222),(54,69,221),(54,69,220),(55,68,223),(55,68,222),(55,68,221),(56,67,225),(56,67,221),(57,66,224),(57,66,223),(57,66,222),(58,65,225),(58,65,224),(58,65,223),(59,64,225),(59,64,224),(59,64,223),(60,63,227),(60,63,226),(60,63,223),(61,62,227),(61,62,224),(61,62,223)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_75_212) v48_75_212)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_75_211) v48_75_211)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z49_74_211) v49_74_211)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z50_73_214) v50_73_214)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z51_72_217) v51_72_217)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z51_72_216) v51_72_216)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z53_70_220) v53_70_220)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z53_70_219) v53_70_219)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z53_70_218) v53_70_218)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z54_69_222) v54_69_222)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z54_69_221) v54_69_221)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z54_69_220) v54_69_220)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z55_68_223) v55_68_223)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z55_68_222) v55_68_222)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z55_68_221) v55_68_221)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z56_67_225) v56_67_225)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z56_67_221) v56_67_221)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z57_66_224) v57_66_224)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z57_66_223) v57_66_223)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z57_66_222) v57_66_222)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z58_65_225) v58_65_225)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z58_65_224) v58_65_224)
  · exact .inr (CircularBridge.fromCheck (s:=3) (z:=z58_65_223) v58_65_223)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z59_64_225) v59_64_225)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z59_64_224) v59_64_224)
  · exact .inr (CircularBridge.fromCheck (s:=3) (z:=z59_64_223) v59_64_223)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z60_63_227) v60_63_227)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z60_63_226) v60_63_226)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z61_62_227) v61_62_227)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z61_62_224) v61_62_224)
  · exact .inl (by decide +kernel)
theorem line11_122 : ∀x∈Mini.Pool.left 11 122,x∈Mini.Pool.keep 11 122 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(48,76,214),(49,75,217),(50,74,219),(50,74,218),(50,74,217),(51,73,221),(51,73,220),(52,72,222),(53,71,224),(54,70,226),(54,70,225),(54,70,224),(55,69,227),(55,69,226),(55,69,225),(56,68,228),(56,68,227),(57,67,229),(57,67,228),(57,67,227),(57,67,226),(58,66,230),(58,66,229),(58,66,227),(59,65,230),(59,65,229),(59,65,228),(59,65,227),(60,64,231),(60,64,230),(60,64,229),(60,64,228),(61,63,231),(61,63,230),(61,63,229),(61,63,228),(62,62,231),(62,62,230),(62,62,229),(62,62,228)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z48_76_214) v48_76_214)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z49_75_217) v49_75_217)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z50_74_219) v50_74_219)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z50_74_218) v50_74_218)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z50_74_217) v50_74_217)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z51_73_221) v51_73_221)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z51_73_220) v51_73_220)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z52_72_222) v52_72_222)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z53_71_224) v53_71_224)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z54_70_226) v54_70_226)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z54_70_225) v54_70_225)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z54_70_224) v54_70_224)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z55_69_227) v55_69_227)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z55_69_226) v55_69_226)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z55_69_225) v55_69_225)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z56_68_228) v56_68_228)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z56_68_227) v56_68_227)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z57_67_229) v57_67_229)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z57_67_228) v57_67_228)
  · exact .inr (CircularBridge.fromCheck (s:=3) (z:=z57_67_227) v57_67_227)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z57_67_226) v57_67_226)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z58_66_230) v58_66_230)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z58_66_229) v58_66_229)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z58_66_227) v58_66_227)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z59_65_230) v59_65_230)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z59_65_229) v59_65_229)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z59_65_228) v59_65_228)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z60_64_231) v60_64_231)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z60_64_230) v60_64_230)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z60_64_229) v60_64_229)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z60_64_228) v60_64_228)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z61_63_231) v61_63_231)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z61_63_230) v61_63_230)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z61_63_229) v61_63_229)
  · exact .inr (CircularBridge.fromCheck (s:=4) (z:=z61_63_228) v61_63_228)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z62_62_231) v62_62_231)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z62_62_230) v62_62_230)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z62_62_229) v62_62_229)
  · exact .inr (CircularBridge.fromCheck (s:=4) (z:=z62_62_228) v62_62_228)
theorem line11_123 : ∀x∈Mini.Pool.left 11 123,x∈Mini.Pool.keep 11 123 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(50,75,221),(51,74,224),(51,74,223),(52,73,226),(53,72,228),(54,71,229),(54,71,228),(55,70,230),(55,70,229),(56,69,232),(56,69,231),(57,68,233),(57,68,232),(57,68,230),(58,67,233),(58,67,232),(58,67,231),(59,66,234),(59,66,233),(59,66,232),(60,65,235),(60,65,234),(60,65,233),(61,64,235),(61,64,234),(61,64,233),(62,63,235),(62,63,234),(62,63,233)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z50_75_221) v50_75_221)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z51_74_224) v51_74_224)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z51_74_223) v51_74_223)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z52_73_226) v52_73_226)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z53_72_228) v53_72_228)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z54_71_229) v54_71_229)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z54_71_228) v54_71_228)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z55_70_230) v55_70_230)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z55_70_229) v55_70_229)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z56_69_232) v56_69_232)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z56_69_231) v56_69_231)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z57_68_233) v57_68_233)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z57_68_232) v57_68_232)
  · exact .inr (CircularBridge.fromCheck (s:=4) (z:=z57_68_230) v57_68_230)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z58_67_233) v58_67_233)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z58_67_232) v58_67_232)
  · exact .inr (CircularBridge.fromCheck (s:=4) (z:=z58_67_231) v58_67_231)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z59_66_234) v59_66_234)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z59_66_233) v59_66_233)
  · exact .inr (CircularBridge.fromCheck (s:=3) (z:=z59_66_232) v59_66_232)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z60_65_235) v60_65_235)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z60_65_234) v60_65_234)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z60_65_233) v60_65_233)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z61_64_235) v61_64_235)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z61_64_234) v61_64_234)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z61_64_233) v61_64_233)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z62_63_235) v62_63_235)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z62_63_234) v62_63_234)
  · exact .inr (CircularBridge.fromCheck (s:=3) (z:=z62_63_233) v62_63_233)
theorem line11_124 : ∀x∈Mini.Pool.left 11 124,x∈Mini.Pool.keep 11 124 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(51,75,227),(54,72,231),(55,71,234),(55,71,233),(56,70,235),(57,69,236),(58,68,237),(58,68,236),(58,68,235),(59,67,238),(59,67,236),(60,66,239),(60,66,238),(60,66,237),(61,65,239),(61,65,238),(61,65,237),(62,64,239),(62,64,238),(62,64,237),(63,63,240),(63,63,239),(63,63,238),(63,63,237)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z51_75_227) v51_75_227)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z54_72_231) v54_72_231)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z55_71_234) v55_71_234)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z55_71_233) v55_71_233)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z56_70_235) v56_70_235)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z57_69_236) v57_69_236)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z58_68_237) v58_68_237)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z58_68_236) v58_68_236)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z59_67_238) v59_67_238)
  · exact .inr (CircularBridge.fromCheck (s:=4) (z:=z59_67_236) v59_67_236)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z60_66_239) v60_66_239)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z60_66_238) v60_66_238)
  · exact .inr (CircularBridge.fromCheck (s:=3) (z:=z60_66_237) v60_66_237)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z61_65_239) v61_65_239)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z61_65_238) v61_65_238)
  · exact .inr (CircularBridge.fromCheck (s:=4) (z:=z61_65_237) v61_65_237)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z62_64_239) v62_64_239)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z62_64_238) v62_64_238)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z63_63_240) v63_63_240)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z63_63_239) v63_63_239)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z63_63_238) v63_63_238)
  · exact .inl (by decide +kernel)
theorem line11_125 : ∀x∈Mini.Pool.left 11 125,x∈Mini.Pool.keep 11 125 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(55,72,238),(55,72,237),(56,71,239),(58,69,240),(58,69,239),(59,68,242),(59,68,241),(59,68,240),(60,67,243),(60,67,242),(60,67,241),(61,66,243),(61,66,242),(62,65,243),(62,65,242),(63,64,244),(63,64,243),(63,64,242)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z55_72_238) v55_72_238)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z55_72_237) v55_72_237)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z56_71_239) v56_71_239)
  · exact .inr (CircularBridge.fromCheck (s:=3) (z:=z58_69_240) v58_69_240)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z59_68_242) v59_68_242)
  · exact .inr (CircularBridge.fromCheck (s:=3) (z:=z59_68_241) v59_68_241)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z60_67_243) v60_67_243)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z60_67_242) v60_67_242)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z61_66_243) v61_66_243)
  · exact .inr (CircularBridge.fromCheck (s:=3) (z:=z61_66_242) v61_66_242)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z62_65_243) v62_65_243)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z63_64_244) v63_64_244)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z63_64_243) v63_64_243)
  · exact .inl (by decide +kernel)
theorem line11_126 : ∀x∈Mini.Pool.left 11 126,x∈Mini.Pool.keep 11 126 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(51,77,234),(55,73,241),(56,72,243),(59,69,246),(59,69,245),(60,68,247),(60,68,246),(61,67,247),(62,66,248),(62,66,247),(63,65,248),(63,65,247),(63,65,246),(64,64,248),(64,64,247)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z51_77_234) v51_77_234)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z55_73_241) v55_73_241)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z56_72_243) v56_72_243)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z59_69_246) v59_69_246)
  · exact .inr (CircularBridge.fromCheck (s:=3) (z:=z59_69_245) v59_69_245)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z60_68_247) v60_68_247)
  · exact .inr (CircularBridge.fromCheck (s:=3) (z:=z60_68_246) v60_68_246)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z61_67_247) v61_67_247)
  · exact .inr (CircularBridge.fromCheck (s:=1) (z:=z62_66_248) v62_66_248)
  · exact .inr (CircularBridge.fromCheck (s:=3) (z:=z62_66_247) v62_66_247)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z63_65_248) v63_65_248)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z64_64_248) v64_64_248)
  · exact .inl (by decide +kernel)
theorem line11_127 : ∀x∈Mini.Pool.left 11 127,x∈Mini.Pool.keep 11 127 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(59,70,250),(59,70,249),(60,69,250),(61,68,251),(62,67,252),(62,67,251),(63,66,252),(64,65,252)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z59_70_250) v59_70_250)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=4) (z:=z61_68_251) v61_68_251)
  · exact .inr (CircularBridge.fromCheck (s:=2) (z:=z62_67_252) v62_67_252)
  · exact .inl (by decide +kernel)
  · exact .inr (CircularBridge.fromCheck (s:=4) (z:=z63_66_252) v63_66_252)
  · exact .inr (CircularBridge.fromCheck (s:=4) (z:=z64_65_252) v64_65_252)
theorem line11_128 : ∀x∈Mini.Pool.left 11 128,x∈Mini.Pool.keep 11 128 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(60,70,255),(64,66,257),(65,65,257)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact .inr (CircularBridge.fromCheck (s:=3) (z:=z60_70_255) v60_70_255)
  · exact .inr (CircularBridge.fromCheck (s:=4) (z:=z64_66_257) v64_66_257)
  · exact .inr (CircularBridge.fromCheck (s:=4) (z:=z65_65_257) v65_65_257)
theorem line11_129 : ∀x∈Mini.Pool.left 11 129,x∈Mini.Pool.keep 11 129 ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  intro x h
  change x∈[(60,71,259),(63,68,261),(64,67,261)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
  · exact .inl (by decide +kernel)
theorem pack11 (l:ℕ) (lp:94≤l) (lt:l<137) : ∀x∈Mini.Pool.left 11 l,x∈Mini.Pool.keep 11 l ∨ GridSpan x.1 x.2.1 x.2.2 (expected x.1 x.2.1 x.2.2) := by
  by_cases e94:l=94
  · rw [e94]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e95:l=95
  · rw [e95]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e96:l=96
  · rw [e96]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e97:l=97
  · rw [e97]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e98:l=98
  · rw [e98]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e99:l=99
  · rw [e99]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e100:l=100
  · rw [e100]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e101:l=101
  · rw [e101]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e102:l=102
  · rw [e102]
    exact line11_102
  by_cases e103:l=103
  · rw [e103]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e104:l=104
  · rw [e104]
    exact line11_104
  by_cases e105:l=105
  · rw [e105]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e106:l=106
  · rw [e106]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e107:l=107
  · rw [e107]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e108:l=108
  · rw [e108]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e109:l=109
  · rw [e109]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e110:l=110
  · rw [e110]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e111:l=111
  · rw [e111]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e112:l=112
  · rw [e112]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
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
  by_cases e117:l=117
  · rw [e117]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e118:l=118
  · rw [e118]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e119:l=119
  · rw [e119]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e120:l=120
  · rw [e120]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e121:l=121
  · rw [e121]
    exact line11_121
  by_cases e122:l=122
  · rw [e122]
    exact line11_122
  by_cases e123:l=123
  · rw [e123]
    exact line11_123
  by_cases e124:l=124
  · rw [e124]
    exact line11_124
  by_cases e125:l=125
  · rw [e125]
    exact line11_125
  by_cases e126:l=126
  · rw [e126]
    exact line11_126
  by_cases e127:l=127
  · rw [e127]
    exact line11_127
  by_cases e128:l=128
  · rw [e128]
    exact line11_128
  by_cases e129:l=129
  · rw [e129]
    exact line11_129
  by_cases e130:l=130
  · rw [e130]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e131:l=131
  · rw [e131]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e132:l=132
  · rw [e132]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e133:l=133
  · rw [e133]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e134:l=134
  · rw [e134]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e135:l=135
  · rw [e135]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  by_cases e136:l=136
  · rw [e136]
    intro x h; change x∈([]:List (ℕ×ℕ×ℕ)) at h;exact (List.not_mem_nil h).elim
  omega
#print axioms pack11
end RectangularH3.Upper.Ridge.Fine

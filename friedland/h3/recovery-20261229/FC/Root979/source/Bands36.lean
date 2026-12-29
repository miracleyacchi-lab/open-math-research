import Join965
import UP36
import LO36
import DP36_144
import DP36_175
import DP36_203
import DP36_231
import DP36_263
import DP36_301
import UP37
import LO37
import DP37_148
import DP37_176
import DP37_203
import DP37_231
import DP37_263
import DP37_304
import UP38
import LO38
import DP38_152
import DP38_191
import DP38_220
import DP38_250
import DP38_285
import DP38_331
import UP39
import LO39
import DP39_156
import DP39_203
import DP39_231
import DP39_262
import DP39_301
import DP39_366
import UP40
import LO40
import DP40_160
import DP40_211
import DP40_242
import DP40_277
import DP40_318
import UP41
import LO41
import DP41_164
import DP41_235
import DP41_267
import DP41_305
import DP41_363
namespace RectangularH3.Upper.Ridge.FC
open Move Link Backwards107 Backwards107.YearEnd CrossRange PaperPencil V24U2
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 165000
set_option exponentiation.threshold 32000000
variable {a b c r l x y e j d u z : ℕ}

open FCCheck
theorem band36 : Window 36 144 296 :=
    (combine (a:=36) (b:=144) (p:=5) (q:=291) (batch dx36_144 up36_144 lo36_144)
    (combine (a:=36) (b:=149) (p:=5) (q:=286) (batch dx36_149 up36_149 lo36_149)
    (combine (a:=36) (b:=154) (p:=4) (q:=282) (batch dx36_154 up36_154 lo36_154)
    (combine (a:=36) (b:=158) (p:=5) (q:=277) (batch dx36_158 up36_158 lo36_158)
    (combine (a:=36) (b:=163) (p:=4) (q:=273) (batch dx36_163 up36_163 lo36_163)
    (combine (a:=36) (b:=167) (p:=4) (q:=269) (batch dx36_167 up36_167 lo36_167)
    (combine (a:=36) (b:=171) (p:=4) (q:=265) (batch dx36_171 up36_171 lo36_171)
    (combine (a:=36) (b:=175) (p:=4) (q:=261) (batch dx36_175 up36_175 lo36_175)
    (combine (a:=36) (b:=179) (p:=4) (q:=257) (batch dx36_179 up36_179 lo36_179)
    (combine (a:=36) (b:=183) (p:=4) (q:=253) (batch dx36_183 up36_183 lo36_183)
    (combine (a:=36) (b:=187) (p:=4) (q:=249) (batch dx36_187 up36_187 lo36_187)
    (combine (a:=36) (b:=191) (p:=4) (q:=245) (batch dx36_191 up36_191 lo36_191)
    (combine (a:=36) (b:=195) (p:=4) (q:=241) (batch dx36_195 up36_195 lo36_195)
    (combine (a:=36) (b:=199) (p:=4) (q:=237) (batch dx36_199 up36_199 lo36_199)
    (combine (a:=36) (b:=203) (p:=4) (q:=233) (batch dx36_203 up36_203 lo36_203)
    (combine (a:=36) (b:=207) (p:=4) (q:=229) (batch dx36_207 up36_207 lo36_207)
    (combine (a:=36) (b:=211) (p:=4) (q:=225) (batch dx36_211 up36_211 lo36_211)
    (combine (a:=36) (b:=215) (p:=4) (q:=221) (batch dx36_215 up36_215 lo36_215)
    (combine (a:=36) (b:=219) (p:=4) (q:=217) (batch dx36_219 up36_219 lo36_219)
    (combine (a:=36) (b:=223) (p:=4) (q:=213) (batch dx36_223 up36_223 lo36_223)
    (combine (a:=36) (b:=227) (p:=4) (q:=209) (batch dx36_227 up36_227 lo36_227)
    (combine (a:=36) (b:=231) (p:=4) (q:=205) (batch dx36_231 up36_231 lo36_231)
    (combine (a:=36) (b:=235) (p:=4) (q:=201) (batch dx36_235 up36_235 lo36_235)
    (combine (a:=36) (b:=239) (p:=4) (q:=197) (batch dx36_239 up36_239 lo36_239)
    (combine (a:=36) (b:=243) (p:=5) (q:=192) (batch dx36_243 up36_243 lo36_243)
    (combine (a:=36) (b:=248) (p:=5) (q:=187) (batch dx36_248 up36_248 lo36_248)
    (combine (a:=36) (b:=253) (p:=5) (q:=182) (batch dx36_253 up36_253 lo36_253)
    (combine (a:=36) (b:=258) (p:=5) (q:=177) (batch dx36_258 up36_258 lo36_258)
    (combine (a:=36) (b:=263) (p:=5) (q:=172) (batch dx36_263 up36_263 lo36_263)
    (combine (a:=36) (b:=268) (p:=5) (q:=167) (batch dx36_268 up36_268 lo36_268)
    (combine (a:=36) (b:=273) (p:=6) (q:=161) (batch dx36_273 up36_273 lo36_273)
    (combine (a:=36) (b:=279) (p:=5) (q:=156) (batch dx36_279 up36_279 lo36_279)
    (combine (a:=36) (b:=284) (p:=5) (q:=151) (batch dx36_284 up36_284 lo36_284)
    (combine (a:=36) (b:=289) (p:=6) (q:=145) (batch dx36_289 up36_289 lo36_289)
    (combine (a:=36) (b:=295) (p:=6) (q:=139) (batch dx36_295 up36_295 lo36_295)
    (combine (a:=36) (b:=301) (p:=6) (q:=133) (batch dx36_301 up36_301 lo36_301)
    (combine (a:=36) (b:=307) (p:=7) (q:=126) (batch dx36_307 up36_307 lo36_307)
    (combine (a:=36) (b:=314) (p:=7) (q:=119) (batch dx36_314 up36_314 lo36_314)
    (combine (a:=36) (b:=321) (p:=13) (q:=106) (batch dx36_321 up36_321 lo36_321)
    (combine (a:=36) (b:=334) (p:=18) (q:=88) (batch dx36_334 up36_334 lo36_334)
    (combine (a:=36) (b:=352) (p:=18) (q:=70) (batch dx36_352 up36_352 lo36_352)
    (combine (a:=36) (b:=370) (p:=18) (q:=52) (batch dx36_370 up36_370 lo36_370)
    (combine (a:=36) (b:=388) (p:=18) (q:=34) (batch dx36_388 up36_388 lo36_388)
    (combine (a:=36) (b:=406) (p:=18) (q:=16) (batch dx36_406 up36_406 lo36_406)
    (batch dx36_424 up36_424 lo36_424)))))))))))))))))))))))))))))))))))))))))))))
#print axioms band36
theorem band37 : Window 37 148 292 :=
    (combine (a:=37) (b:=148) (p:=4) (q:=288) (batch dx37_148 up37_148 lo37_148)
    (combine (a:=37) (b:=152) (p:=4) (q:=284) (batch dx37_152 up37_152 lo37_152)
    (combine (a:=37) (b:=156) (p:=4) (q:=280) (batch dx37_156 up37_156 lo37_156)
    (combine (a:=37) (b:=160) (p:=4) (q:=276) (batch dx37_160 up37_160 lo37_160)
    (combine (a:=37) (b:=164) (p:=3) (q:=273) (batch dx37_164 up37_164 lo37_164)
    (combine (a:=37) (b:=167) (p:=3) (q:=270) (batch dx37_167 up37_167 lo37_167)
    (combine (a:=37) (b:=170) (p:=3) (q:=267) (batch dx37_170 up37_170 lo37_170)
    (combine (a:=37) (b:=173) (p:=3) (q:=264) (batch dx37_173 up37_173 lo37_173)
    (combine (a:=37) (b:=176) (p:=3) (q:=261) (batch dx37_176 up37_176 lo37_176)
    (combine (a:=37) (b:=179) (p:=3) (q:=258) (batch dx37_179 up37_179 lo37_179)
    (combine (a:=37) (b:=182) (p:=3) (q:=255) (batch dx37_182 up37_182 lo37_182)
    (combine (a:=37) (b:=185) (p:=3) (q:=252) (batch dx37_185 up37_185 lo37_185)
    (combine (a:=37) (b:=188) (p:=3) (q:=249) (batch dx37_188 up37_188 lo37_188)
    (combine (a:=37) (b:=191) (p:=4) (q:=245) (batch dx37_191 up37_191 lo37_191)
    (combine (a:=37) (b:=195) (p:=4) (q:=241) (batch dx37_195 up37_195 lo37_195)
    (combine (a:=37) (b:=199) (p:=4) (q:=237) (batch dx37_199 up37_199 lo37_199)
    (combine (a:=37) (b:=203) (p:=4) (q:=233) (batch dx37_203 up37_203 lo37_203)
    (combine (a:=37) (b:=207) (p:=4) (q:=229) (batch dx37_207 up37_207 lo37_207)
    (combine (a:=37) (b:=211) (p:=4) (q:=225) (batch dx37_211 up37_211 lo37_211)
    (combine (a:=37) (b:=215) (p:=4) (q:=221) (batch dx37_215 up37_215 lo37_215)
    (combine (a:=37) (b:=219) (p:=4) (q:=217) (batch dx37_219 up37_219 lo37_219)
    (combine (a:=37) (b:=223) (p:=4) (q:=213) (batch dx37_223 up37_223 lo37_223)
    (combine (a:=37) (b:=227) (p:=4) (q:=209) (batch dx37_227 up37_227 lo37_227)
    (combine (a:=37) (b:=231) (p:=4) (q:=205) (batch dx37_231 up37_231 lo37_231)
    (combine (a:=37) (b:=235) (p:=4) (q:=201) (batch dx37_235 up37_235 lo37_235)
    (combine (a:=37) (b:=239) (p:=4) (q:=197) (batch dx37_239 up37_239 lo37_239)
    (combine (a:=37) (b:=243) (p:=5) (q:=192) (batch dx37_243 up37_243 lo37_243)
    (combine (a:=37) (b:=248) (p:=5) (q:=187) (batch dx37_248 up37_248 lo37_248)
    (combine (a:=37) (b:=253) (p:=5) (q:=182) (batch dx37_253 up37_253 lo37_253)
    (combine (a:=37) (b:=258) (p:=5) (q:=177) (batch dx37_258 up37_258 lo37_258)
    (combine (a:=37) (b:=263) (p:=5) (q:=172) (batch dx37_263 up37_263 lo37_263)
    (combine (a:=37) (b:=268) (p:=6) (q:=166) (batch dx37_268 up37_268 lo37_268)
    (combine (a:=37) (b:=274) (p:=5) (q:=161) (batch dx37_274 up37_274 lo37_274)
    (combine (a:=37) (b:=279) (p:=6) (q:=155) (batch dx37_279 up37_279 lo37_279)
    (combine (a:=37) (b:=285) (p:=6) (q:=149) (batch dx37_285 up37_285 lo37_285)
    (combine (a:=37) (b:=291) (p:=6) (q:=143) (batch dx37_291 up37_291 lo37_291)
    (combine (a:=37) (b:=297) (p:=7) (q:=136) (batch dx37_297 up37_297 lo37_297)
    (combine (a:=37) (b:=304) (p:=6) (q:=130) (batch dx37_304 up37_304 lo37_304)
    (combine (a:=37) (b:=310) (p:=7) (q:=123) (batch dx37_310 up37_310 lo37_310)
    (combine (a:=37) (b:=317) (p:=8) (q:=115) (batch dx37_317 up37_317 lo37_317)
    (combine (a:=37) (b:=325) (p:=11) (q:=104) (batch dx37_325 up37_325 lo37_325)
    (combine (a:=37) (b:=336) (p:=18) (q:=86) (batch dx37_336 up37_336 lo37_336)
    (combine (a:=37) (b:=354) (p:=18) (q:=68) (batch dx37_354 up37_354 lo37_354)
    (combine (a:=37) (b:=372) (p:=18) (q:=50) (batch dx37_372 up37_372 lo37_372)
    (combine (a:=37) (b:=390) (p:=18) (q:=32) (batch dx37_390 up37_390 lo37_390)
    (combine (a:=37) (b:=408) (p:=18) (q:=14) (batch dx37_408 up37_408 lo37_408)
    (batch dx37_426 up37_426 lo37_426)))))))))))))))))))))))))))))))))))))))))))))))
#print axioms band37
theorem band38 : Window 38 152 288 :=
    (combine (a:=38) (b:=152) (p:=7) (q:=281) (batch dx38_152 up38_152 lo38_152)
    (combine (a:=38) (b:=159) (p:=7) (q:=274) (batch dx38_159 up38_159 lo38_159)
    (combine (a:=38) (b:=166) (p:=5) (q:=269) (batch dx38_166 up38_166 lo38_166)
    (combine (a:=38) (b:=171) (p:=5) (q:=264) (batch dx38_171 up38_171 lo38_171)
    (combine (a:=38) (b:=176) (p:=5) (q:=259) (batch dx38_176 up38_176 lo38_176)
    (combine (a:=38) (b:=181) (p:=5) (q:=254) (batch dx38_181 up38_181 lo38_181)
    (combine (a:=38) (b:=186) (p:=5) (q:=249) (batch dx38_186 up38_186 lo38_186)
    (combine (a:=38) (b:=191) (p:=5) (q:=244) (batch dx38_191 up38_191 lo38_191)
    (combine (a:=38) (b:=196) (p:=4) (q:=240) (batch dx38_196 up38_196 lo38_196)
    (combine (a:=38) (b:=200) (p:=4) (q:=236) (batch dx38_200 up38_200 lo38_200)
    (combine (a:=38) (b:=204) (p:=4) (q:=232) (batch dx38_204 up38_204 lo38_204)
    (combine (a:=38) (b:=208) (p:=4) (q:=228) (batch dx38_208 up38_208 lo38_208)
    (combine (a:=38) (b:=212) (p:=4) (q:=224) (batch dx38_212 up38_212 lo38_212)
    (combine (a:=38) (b:=216) (p:=4) (q:=220) (batch dx38_216 up38_216 lo38_216)
    (combine (a:=38) (b:=220) (p:=4) (q:=216) (batch dx38_220 up38_220 lo38_220)
    (combine (a:=38) (b:=224) (p:=4) (q:=212) (batch dx38_224 up38_224 lo38_224)
    (combine (a:=38) (b:=228) (p:=4) (q:=208) (batch dx38_228 up38_228 lo38_228)
    (combine (a:=38) (b:=232) (p:=4) (q:=204) (batch dx38_232 up38_232 lo38_232)
    (combine (a:=38) (b:=236) (p:=4) (q:=200) (batch dx38_236 up38_236 lo38_236)
    (combine (a:=38) (b:=240) (p:=5) (q:=195) (batch dx38_240 up38_240 lo38_240)
    (combine (a:=38) (b:=245) (p:=5) (q:=190) (batch dx38_245 up38_245 lo38_245)
    (combine (a:=38) (b:=250) (p:=5) (q:=185) (batch dx38_250 up38_250 lo38_250)
    (combine (a:=38) (b:=255) (p:=5) (q:=180) (batch dx38_255 up38_255 lo38_255)
    (combine (a:=38) (b:=260) (p:=5) (q:=175) (batch dx38_260 up38_260 lo38_260)
    (combine (a:=38) (b:=265) (p:=5) (q:=170) (batch dx38_265 up38_265 lo38_265)
    (combine (a:=38) (b:=270) (p:=5) (q:=165) (batch dx38_270 up38_270 lo38_270)
    (combine (a:=38) (b:=275) (p:=5) (q:=160) (batch dx38_275 up38_275 lo38_275)
    (combine (a:=38) (b:=280) (p:=5) (q:=155) (batch dx38_280 up38_280 lo38_280)
    (combine (a:=38) (b:=285) (p:=5) (q:=150) (batch dx38_285 up38_285 lo38_285)
    (combine (a:=38) (b:=290) (p:=6) (q:=144) (batch dx38_290 up38_290 lo38_290)
    (combine (a:=38) (b:=296) (p:=7) (q:=137) (batch dx38_296 up38_296 lo38_296)
    (combine (a:=38) (b:=303) (p:=6) (q:=131) (batch dx38_303 up38_303 lo38_303)
    (combine (a:=38) (b:=309) (p:=7) (q:=124) (batch dx38_309 up38_309 lo38_309)
    (combine (a:=38) (b:=316) (p:=7) (q:=117) (batch dx38_316 up38_316 lo38_316)
    (combine (a:=38) (b:=323) (p:=8) (q:=109) (batch dx38_323 up38_323 lo38_323)
    (combine (a:=38) (b:=331) (p:=10) (q:=99) (batch dx38_331 up38_331 lo38_331)
    (combine (a:=38) (b:=341) (p:=18) (q:=81) (batch dx38_341 up38_341 lo38_341)
    (combine (a:=38) (b:=359) (p:=18) (q:=63) (batch dx38_359 up38_359 lo38_359)
    (combine (a:=38) (b:=377) (p:=18) (q:=45) (batch dx38_377 up38_377 lo38_377)
    (combine (a:=38) (b:=395) (p:=18) (q:=27) (batch dx38_395 up38_395 lo38_395)
    (combine (a:=38) (b:=413) (p:=18) (q:=9) (batch dx38_413 up38_413 lo38_413)
    (batch dx38_431 up38_431 lo38_431))))))))))))))))))))))))))))))))))))))))))
#print axioms band38
theorem band39 : Window 39 156 284 :=
    (combine (a:=39) (b:=156) (p:=12) (q:=272) (batch dx39_156 up39_156 lo39_156)
    (combine (a:=39) (b:=168) (p:=6) (q:=266) (batch dx39_168 up39_168 lo39_168)
    (combine (a:=39) (b:=174) (p:=7) (q:=259) (batch dx39_174 up39_174 lo39_174)
    (combine (a:=39) (b:=181) (p:=7) (q:=252) (batch dx39_181 up39_181 lo39_181)
    (combine (a:=39) (b:=188) (p:=6) (q:=246) (batch dx39_188 up39_188 lo39_188)
    (combine (a:=39) (b:=194) (p:=5) (q:=241) (batch dx39_194 up39_194 lo39_194)
    (combine (a:=39) (b:=199) (p:=4) (q:=237) (batch dx39_199 up39_199 lo39_199)
    (combine (a:=39) (b:=203) (p:=4) (q:=233) (batch dx39_203 up39_203 lo39_203)
    (combine (a:=39) (b:=207) (p:=4) (q:=229) (batch dx39_207 up39_207 lo39_207)
    (combine (a:=39) (b:=211) (p:=4) (q:=225) (batch dx39_211 up39_211 lo39_211)
    (combine (a:=39) (b:=215) (p:=4) (q:=221) (batch dx39_215 up39_215 lo39_215)
    (combine (a:=39) (b:=219) (p:=4) (q:=217) (batch dx39_219 up39_219 lo39_219)
    (combine (a:=39) (b:=223) (p:=4) (q:=213) (batch dx39_223 up39_223 lo39_223)
    (combine (a:=39) (b:=227) (p:=4) (q:=209) (batch dx39_227 up39_227 lo39_227)
    (combine (a:=39) (b:=231) (p:=4) (q:=205) (batch dx39_231 up39_231 lo39_231)
    (combine (a:=39) (b:=235) (p:=4) (q:=201) (batch dx39_235 up39_235 lo39_235)
    (combine (a:=39) (b:=239) (p:=4) (q:=197) (batch dx39_239 up39_239 lo39_239)
    (combine (a:=39) (b:=243) (p:=5) (q:=192) (batch dx39_243 up39_243 lo39_243)
    (combine (a:=39) (b:=248) (p:=5) (q:=187) (batch dx39_248 up39_248 lo39_248)
    (combine (a:=39) (b:=253) (p:=4) (q:=183) (batch dx39_253 up39_253 lo39_253)
    (combine (a:=39) (b:=257) (p:=5) (q:=178) (batch dx39_257 up39_257 lo39_257)
    (combine (a:=39) (b:=262) (p:=5) (q:=173) (batch dx39_262 up39_262 lo39_262)
    (combine (a:=39) (b:=267) (p:=5) (q:=168) (batch dx39_267 up39_267 lo39_267)
    (combine (a:=39) (b:=272) (p:=5) (q:=163) (batch dx39_272 up39_272 lo39_272)
    (combine (a:=39) (b:=277) (p:=5) (q:=158) (batch dx39_277 up39_277 lo39_277)
    (combine (a:=39) (b:=282) (p:=6) (q:=152) (batch dx39_282 up39_282 lo39_282)
    (combine (a:=39) (b:=288) (p:=6) (q:=146) (batch dx39_288 up39_288 lo39_288)
    (combine (a:=39) (b:=294) (p:=7) (q:=139) (batch dx39_294 up39_294 lo39_294)
    (combine (a:=39) (b:=301) (p:=6) (q:=133) (batch dx39_301 up39_301 lo39_301)
    (combine (a:=39) (b:=307) (p:=7) (q:=126) (batch dx39_307 up39_307 lo39_307)
    (combine (a:=39) (b:=314) (p:=7) (q:=119) (batch dx39_314 up39_314 lo39_314)
    (combine (a:=39) (b:=321) (p:=8) (q:=111) (batch dx39_321 up39_321 lo39_321)
    (combine (a:=39) (b:=329) (p:=8) (q:=103) (batch dx39_329 up39_329 lo39_329)
    (combine (a:=39) (b:=337) (p:=11) (q:=92) (batch dx39_337 up39_337 lo39_337)
    (combine (a:=39) (b:=348) (p:=18) (q:=74) (batch dx39_348 up39_348 lo39_348)
    (combine (a:=39) (b:=366) (p:=18) (q:=56) (batch dx39_366 up39_366 lo39_366)
    (combine (a:=39) (b:=384) (p:=18) (q:=38) (batch dx39_384 up39_384 lo39_384)
    (combine (a:=39) (b:=402) (p:=18) (q:=20) (batch dx39_402 up39_402 lo39_402)
    (combine (a:=39) (b:=420) (p:=18) (q:=2) (batch dx39_420 up39_420 lo39_420)
    (batch dx39_438 up39_438 lo39_438))))))))))))))))))))))))))))))))))))))))
#print axioms band39
theorem band40 : Window 40 160 280 :=
    (combine (a:=40) (b:=160) (p:=12) (q:=268) (batch dx40_160 up40_160 lo40_160)
    (combine (a:=40) (b:=172) (p:=9) (q:=259) (batch dx40_172 up40_172 lo40_172)
    (combine (a:=40) (b:=181) (p:=12) (q:=247) (batch dx40_181 up40_181 lo40_181)
    (combine (a:=40) (b:=193) (p:=5) (q:=242) (batch dx40_193 up40_193 lo40_193)
    (combine (a:=40) (b:=198) (p:=5) (q:=237) (batch dx40_198 up40_198 lo40_198)
    (combine (a:=40) (b:=203) (p:=4) (q:=233) (batch dx40_203 up40_203 lo40_203)
    (combine (a:=40) (b:=207) (p:=4) (q:=229) (batch dx40_207 up40_207 lo40_207)
    (combine (a:=40) (b:=211) (p:=4) (q:=225) (batch dx40_211 up40_211 lo40_211)
    (combine (a:=40) (b:=215) (p:=5) (q:=220) (batch dx40_215 up40_215 lo40_215)
    (combine (a:=40) (b:=220) (p:=6) (q:=214) (batch dx40_220 up40_220 lo40_220)
    (combine (a:=40) (b:=226) (p:=4) (q:=210) (batch dx40_226 up40_226 lo40_226)
    (combine (a:=40) (b:=230) (p:=4) (q:=206) (batch dx40_230 up40_230 lo40_230)
    (combine (a:=40) (b:=234) (p:=4) (q:=202) (batch dx40_234 up40_234 lo40_234)
    (combine (a:=40) (b:=238) (p:=4) (q:=198) (batch dx40_238 up40_238 lo40_238)
    (combine (a:=40) (b:=242) (p:=5) (q:=193) (batch dx40_242 up40_242 lo40_242)
    (combine (a:=40) (b:=247) (p:=5) (q:=188) (batch dx40_247 up40_247 lo40_247)
    (combine (a:=40) (b:=252) (p:=4) (q:=184) (batch dx40_252 up40_252 lo40_252)
    (combine (a:=40) (b:=256) (p:=5) (q:=179) (batch dx40_256 up40_256 lo40_256)
    (combine (a:=40) (b:=261) (p:=5) (q:=174) (batch dx40_261 up40_261 lo40_261)
    (combine (a:=40) (b:=266) (p:=5) (q:=169) (batch dx40_266 up40_266 lo40_266)
    (combine (a:=40) (b:=271) (p:=6) (q:=163) (batch dx40_271 up40_271 lo40_271)
    (combine (a:=40) (b:=277) (p:=5) (q:=158) (batch dx40_277 up40_277 lo40_277)
    (combine (a:=40) (b:=282) (p:=6) (q:=152) (batch dx40_282 up40_282 lo40_282)
    (combine (a:=40) (b:=288) (p:=6) (q:=146) (batch dx40_288 up40_288 lo40_288)
    (combine (a:=40) (b:=294) (p:=6) (q:=140) (batch dx40_294 up40_294 lo40_294)
    (combine (a:=40) (b:=300) (p:=6) (q:=134) (batch dx40_300 up40_300 lo40_300)
    (combine (a:=40) (b:=306) (p:=6) (q:=128) (batch dx40_306 up40_306 lo40_306)
    (combine (a:=40) (b:=312) (p:=6) (q:=122) (batch dx40_312 up40_312 lo40_312)
    (combine (a:=40) (b:=318) (p:=7) (q:=115) (batch dx40_318 up40_318 lo40_318)
    (combine (a:=40) (b:=325) (p:=7) (q:=108) (batch dx40_325 up40_325 lo40_325)
    (combine (a:=40) (b:=332) (p:=7) (q:=101) (batch dx40_332 up40_332 lo40_332)
    (combine (a:=40) (b:=339) (p:=9) (q:=92) (batch dx40_339 up40_339 lo40_339)
    (combine (a:=40) (b:=348) (p:=18) (q:=74) (batch dx40_348 up40_348 lo40_348)
    (combine (a:=40) (b:=366) (p:=18) (q:=56) (batch dx40_366 up40_366 lo40_366)
    (combine (a:=40) (b:=384) (p:=18) (q:=38) (batch dx40_384 up40_384 lo40_384)
    (combine (a:=40) (b:=402) (p:=18) (q:=20) (batch dx40_402 up40_402 lo40_402)
    (combine (a:=40) (b:=420) (p:=18) (q:=2) (batch dx40_420 up40_420 lo40_420)
    (batch dx40_438 up40_438 lo40_438))))))))))))))))))))))))))))))))))))))
#print axioms band40
theorem band41 : Window 41 164 276 :=
    (combine (a:=41) (b:=164) (p:=18) (q:=258) (batch dx41_164 up41_164 lo41_164)
    (combine (a:=41) (b:=182) (p:=17) (q:=241) (batch dx41_182 up41_182 lo41_182)
    (combine (a:=41) (b:=199) (p:=8) (q:=233) (batch dx41_199 up41_199 lo41_199)
    (combine (a:=41) (b:=207) (p:=8) (q:=225) (batch dx41_207 up41_207 lo41_207)
    (combine (a:=41) (b:=215) (p:=10) (q:=215) (batch dx41_215 up41_215 lo41_215)
    (combine (a:=41) (b:=225) (p:=5) (q:=210) (batch dx41_225 up41_225 lo41_225)
    (combine (a:=41) (b:=230) (p:=5) (q:=205) (batch dx41_230 up41_230 lo41_230)
    (combine (a:=41) (b:=235) (p:=4) (q:=201) (batch dx41_235 up41_235 lo41_235)
    (combine (a:=41) (b:=239) (p:=4) (q:=197) (batch dx41_239 up41_239 lo41_239)
    (combine (a:=41) (b:=243) (p:=5) (q:=192) (batch dx41_243 up41_243 lo41_243)
    (combine (a:=41) (b:=248) (p:=5) (q:=187) (batch dx41_248 up41_248 lo41_248)
    (combine (a:=41) (b:=253) (p:=4) (q:=183) (batch dx41_253 up41_253 lo41_253)
    (combine (a:=41) (b:=257) (p:=5) (q:=178) (batch dx41_257 up41_257 lo41_257)
    (combine (a:=41) (b:=262) (p:=5) (q:=173) (batch dx41_262 up41_262 lo41_262)
    (combine (a:=41) (b:=267) (p:=5) (q:=168) (batch dx41_267 up41_267 lo41_267)
    (combine (a:=41) (b:=272) (p:=5) (q:=163) (batch dx41_272 up41_272 lo41_272)
    (combine (a:=41) (b:=277) (p:=5) (q:=158) (batch dx41_277 up41_277 lo41_277)
    (combine (a:=41) (b:=282) (p:=5) (q:=153) (batch dx41_282 up41_282 lo41_282)
    (combine (a:=41) (b:=287) (p:=6) (q:=147) (batch dx41_287 up41_287 lo41_287)
    (combine (a:=41) (b:=293) (p:=6) (q:=141) (batch dx41_293 up41_293 lo41_293)
    (combine (a:=41) (b:=299) (p:=6) (q:=135) (batch dx41_299 up41_299 lo41_299)
    (combine (a:=41) (b:=305) (p:=6) (q:=129) (batch dx41_305 up41_305 lo41_305)
    (combine (a:=41) (b:=311) (p:=7) (q:=122) (batch dx41_311 up41_311 lo41_311)
    (combine (a:=41) (b:=318) (p:=7) (q:=115) (batch dx41_318 up41_318 lo41_318)
    (combine (a:=41) (b:=325) (p:=7) (q:=108) (batch dx41_325 up41_325 lo41_325)
    (combine (a:=41) (b:=332) (p:=8) (q:=100) (batch dx41_332 up41_332 lo41_332)
    (combine (a:=41) (b:=340) (p:=9) (q:=91) (batch dx41_340 up41_340 lo41_340)
    (combine (a:=41) (b:=349) (p:=14) (q:=77) (batch dx41_349 up41_349 lo41_349)
    (combine (a:=41) (b:=363) (p:=18) (q:=59) (batch dx41_363 up41_363 lo41_363)
    (combine (a:=41) (b:=381) (p:=18) (q:=41) (batch dx41_381 up41_381 lo41_381)
    (combine (a:=41) (b:=399) (p:=18) (q:=23) (batch dx41_399 up41_399 lo41_399)
    (combine (a:=41) (b:=417) (p:=18) (q:=5) (batch dx41_417 up41_417 lo41_417)
    (batch dx41_435 up41_435 lo41_435)))))))))))))))))))))))))))))))))
#print axioms band41
end RectangularH3.Upper.Ridge.FC

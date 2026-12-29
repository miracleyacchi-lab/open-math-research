import Join965
import UP42
import LO42
import DP42_168
import DP42_254
import DP42_292
import DP42_338
import UP43
import LO43
import DP43_172
import DP43_280
import DP43_323
import UP44
import LO44
import DP44_176
import DP44_297
import DP44_347
import UP45
import LO45
import DP45_180
import DP45_323
import DP45_387
import UP46
import LO46
import DP46_184
import DP46_344
import UP47
import LO47
import DP47_188
import DP47_380
namespace RectangularH3.Upper.Ridge.FC
open Move Link Backwards107 Backwards107.YearEnd CrossRange PaperPencil V24U2
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 165000
set_option exponentiation.threshold 32000000
variable {a b c r l x y e j d u z : ℕ}

open FCCheck
theorem band42 : Window 42 168 272 :=
    (combine (a:=42) (b:=168) (p:=18) (q:=254) (batch dx42_168 up42_168 lo42_168)
    (combine (a:=42) (b:=186) (p:=18) (q:=236) (batch dx42_186 up42_186 lo42_186)
    (combine (a:=42) (b:=204) (p:=18) (q:=218) (batch dx42_204 up42_204 lo42_204)
    (combine (a:=42) (b:=222) (p:=7) (q:=211) (batch dx42_222 up42_222 lo42_222)
    (combine (a:=42) (b:=229) (p:=5) (q:=206) (batch dx42_229 up42_229 lo42_229)
    (combine (a:=42) (b:=234) (p:=6) (q:=200) (batch dx42_234 up42_234 lo42_234)
    (combine (a:=42) (b:=240) (p:=7) (q:=193) (batch dx42_240 up42_240 lo42_240)
    (combine (a:=42) (b:=247) (p:=7) (q:=186) (batch dx42_247 up42_247 lo42_247)
    (combine (a:=42) (b:=254) (p:=6) (q:=180) (batch dx42_254 up42_254 lo42_254)
    (combine (a:=42) (b:=260) (p:=5) (q:=175) (batch dx42_260 up42_260 lo42_260)
    (combine (a:=42) (b:=265) (p:=5) (q:=170) (batch dx42_265 up42_265 lo42_265)
    (combine (a:=42) (b:=270) (p:=5) (q:=165) (batch dx42_270 up42_270 lo42_270)
    (combine (a:=42) (b:=275) (p:=5) (q:=160) (batch dx42_275 up42_275 lo42_275)
    (combine (a:=42) (b:=280) (p:=6) (q:=154) (batch dx42_280 up42_280 lo42_280)
    (combine (a:=42) (b:=286) (p:=6) (q:=148) (batch dx42_286 up42_286 lo42_286)
    (combine (a:=42) (b:=292) (p:=6) (q:=142) (batch dx42_292 up42_292 lo42_292)
    (combine (a:=42) (b:=298) (p:=6) (q:=136) (batch dx42_298 up42_298 lo42_298)
    (combine (a:=42) (b:=304) (p:=6) (q:=130) (batch dx42_304 up42_304 lo42_304)
    (combine (a:=42) (b:=310) (p:=7) (q:=123) (batch dx42_310 up42_310 lo42_310)
    (combine (a:=42) (b:=317) (p:=7) (q:=116) (batch dx42_317 up42_317 lo42_317)
    (combine (a:=42) (b:=324) (p:=7) (q:=109) (batch dx42_324 up42_324 lo42_324)
    (combine (a:=42) (b:=331) (p:=7) (q:=102) (batch dx42_331 up42_331 lo42_331)
    (combine (a:=42) (b:=338) (p:=8) (q:=94) (batch dx42_338 up42_338 lo42_338)
    (combine (a:=42) (b:=346) (p:=10) (q:=84) (batch dx42_346 up42_346 lo42_346)
    (combine (a:=42) (b:=356) (p:=12) (q:=72) (batch dx42_356 up42_356 lo42_356)
    (combine (a:=42) (b:=368) (p:=18) (q:=54) (batch dx42_368 up42_368 lo42_368)
    (combine (a:=42) (b:=386) (p:=18) (q:=36) (batch dx42_386 up42_386 lo42_386)
    (combine (a:=42) (b:=404) (p:=18) (q:=18) (batch dx42_404 up42_404 lo42_404)
    (batch dx42_422 up42_422 lo42_422)))))))))))))))))))))))))))))
#print axioms band42
theorem band43 : Window 43 172 268 :=
    (combine (a:=43) (b:=172) (p:=18) (q:=250) (batch dx43_172 up43_172 lo43_172)
    (combine (a:=43) (b:=190) (p:=18) (q:=232) (batch dx43_190 up43_190 lo43_190)
    (combine (a:=43) (b:=208) (p:=18) (q:=214) (batch dx43_208 up43_208 lo43_208)
    (combine (a:=43) (b:=226) (p:=9) (q:=205) (batch dx43_226 up43_226 lo43_226)
    (combine (a:=43) (b:=235) (p:=12) (q:=193) (batch dx43_235 up43_235 lo43_235)
    (combine (a:=43) (b:=247) (p:=11) (q:=182) (batch dx43_247 up43_247 lo43_247)
    (combine (a:=43) (b:=258) (p:=6) (q:=176) (batch dx43_258 up43_258 lo43_258)
    (combine (a:=43) (b:=264) (p:=5) (q:=171) (batch dx43_264 up43_264 lo43_264)
    (combine (a:=43) (b:=269) (p:=6) (q:=165) (batch dx43_269 up43_269 lo43_269)
    (combine (a:=43) (b:=275) (p:=5) (q:=160) (batch dx43_275 up43_275 lo43_275)
    (combine (a:=43) (b:=280) (p:=5) (q:=155) (batch dx43_280 up43_280 lo43_280)
    (combine (a:=43) (b:=285) (p:=6) (q:=149) (batch dx43_285 up43_285 lo43_285)
    (combine (a:=43) (b:=291) (p:=6) (q:=143) (batch dx43_291 up43_291 lo43_291)
    (combine (a:=43) (b:=297) (p:=6) (q:=137) (batch dx43_297 up43_297 lo43_297)
    (combine (a:=43) (b:=303) (p:=6) (q:=131) (batch dx43_303 up43_303 lo43_303)
    (combine (a:=43) (b:=309) (p:=7) (q:=124) (batch dx43_309 up43_309 lo43_309)
    (combine (a:=43) (b:=316) (p:=7) (q:=117) (batch dx43_316 up43_316 lo43_316)
    (combine (a:=43) (b:=323) (p:=7) (q:=110) (batch dx43_323 up43_323 lo43_323)
    (combine (a:=43) (b:=330) (p:=7) (q:=103) (batch dx43_330 up43_330 lo43_330)
    (combine (a:=43) (b:=337) (p:=8) (q:=95) (batch dx43_337 up43_337 lo43_337)
    (combine (a:=43) (b:=345) (p:=9) (q:=86) (batch dx43_345 up43_345 lo43_345)
    (combine (a:=43) (b:=354) (p:=9) (q:=77) (batch dx43_354 up43_354 lo43_354)
    (combine (a:=43) (b:=363) (p:=18) (q:=59) (batch dx43_363 up43_363 lo43_363)
    (combine (a:=43) (b:=381) (p:=18) (q:=41) (batch dx43_381 up43_381 lo43_381)
    (combine (a:=43) (b:=399) (p:=18) (q:=23) (batch dx43_399 up43_399 lo43_399)
    (combine (a:=43) (b:=417) (p:=18) (q:=5) (batch dx43_417 up43_417 lo43_417)
    (batch dx43_435 up43_435 lo43_435)))))))))))))))))))))))))))
#print axioms band43
theorem band44 : Window 44 176 264 :=
    (combine (a:=44) (b:=176) (p:=18) (q:=246) (batch dx44_176 up44_176 lo44_176)
    (combine (a:=44) (b:=194) (p:=18) (q:=228) (batch dx44_194 up44_194 lo44_194)
    (combine (a:=44) (b:=212) (p:=18) (q:=210) (batch dx44_212 up44_212 lo44_212)
    (combine (a:=44) (b:=230) (p:=18) (q:=192) (batch dx44_230 up44_230 lo44_230)
    (combine (a:=44) (b:=248) (p:=13) (q:=179) (batch dx44_248 up44_248 lo44_248)
    (combine (a:=44) (b:=261) (p:=7) (q:=172) (batch dx44_261 up44_261 lo44_261)
    (combine (a:=44) (b:=268) (p:=7) (q:=165) (batch dx44_268 up44_268 lo44_268)
    (combine (a:=44) (b:=275) (p:=8) (q:=157) (batch dx44_275 up44_275 lo44_275)
    (combine (a:=44) (b:=283) (p:=8) (q:=149) (batch dx44_283 up44_283 lo44_283)
    (combine (a:=44) (b:=291) (p:=6) (q:=143) (batch dx44_291 up44_291 lo44_291)
    (combine (a:=44) (b:=297) (p:=6) (q:=137) (batch dx44_297 up44_297 lo44_297)
    (combine (a:=44) (b:=303) (p:=6) (q:=131) (batch dx44_303 up44_303 lo44_303)
    (combine (a:=44) (b:=309) (p:=7) (q:=124) (batch dx44_309 up44_309 lo44_309)
    (combine (a:=44) (b:=316) (p:=7) (q:=117) (batch dx44_316 up44_316 lo44_316)
    (combine (a:=44) (b:=323) (p:=8) (q:=109) (batch dx44_323 up44_323 lo44_323)
    (combine (a:=44) (b:=331) (p:=8) (q:=101) (batch dx44_331 up44_331 lo44_331)
    (combine (a:=44) (b:=339) (p:=8) (q:=93) (batch dx44_339 up44_339 lo44_339)
    (combine (a:=44) (b:=347) (p:=9) (q:=84) (batch dx44_347 up44_347 lo44_347)
    (combine (a:=44) (b:=356) (p:=9) (q:=75) (batch dx44_356 up44_356 lo44_356)
    (combine (a:=44) (b:=365) (p:=13) (q:=62) (batch dx44_365 up44_365 lo44_365)
    (combine (a:=44) (b:=378) (p:=18) (q:=44) (batch dx44_378 up44_378 lo44_378)
    (combine (a:=44) (b:=396) (p:=18) (q:=26) (batch dx44_396 up44_396 lo44_396)
    (combine (a:=44) (b:=414) (p:=18) (q:=8) (batch dx44_414 up44_414 lo44_414)
    (batch dx44_432 up44_432 lo44_432))))))))))))))))))))))))
#print axioms band44
theorem band45 : Window 45 180 260 :=
    (combine (a:=45) (b:=180) (p:=18) (q:=242) (batch dx45_180 up45_180 lo45_180)
    (combine (a:=45) (b:=198) (p:=18) (q:=224) (batch dx45_198 up45_198 lo45_198)
    (combine (a:=45) (b:=216) (p:=18) (q:=206) (batch dx45_216 up45_216 lo45_216)
    (combine (a:=45) (b:=234) (p:=18) (q:=188) (batch dx45_234 up45_234 lo45_234)
    (combine (a:=45) (b:=252) (p:=18) (q:=170) (batch dx45_252 up45_252 lo45_252)
    (combine (a:=45) (b:=270) (p:=18) (q:=152) (batch dx45_270 up45_270 lo45_270)
    (combine (a:=45) (b:=288) (p:=8) (q:=144) (batch dx45_288 up45_288 lo45_288)
    (combine (a:=45) (b:=296) (p:=7) (q:=137) (batch dx45_296 up45_296 lo45_296)
    (combine (a:=45) (b:=303) (p:=6) (q:=131) (batch dx45_303 up45_303 lo45_303)
    (combine (a:=45) (b:=309) (p:=7) (q:=124) (batch dx45_309 up45_309 lo45_309)
    (combine (a:=45) (b:=316) (p:=7) (q:=117) (batch dx45_316 up45_316 lo45_316)
    (combine (a:=45) (b:=323) (p:=7) (q:=110) (batch dx45_323 up45_323 lo45_323)
    (combine (a:=45) (b:=330) (p:=7) (q:=103) (batch dx45_330 up45_330 lo45_330)
    (combine (a:=45) (b:=337) (p:=8) (q:=95) (batch dx45_337 up45_337 lo45_337)
    (combine (a:=45) (b:=345) (p:=9) (q:=86) (batch dx45_345 up45_345 lo45_345)
    (combine (a:=45) (b:=354) (p:=8) (q:=78) (batch dx45_354 up45_354 lo45_354)
    (combine (a:=45) (b:=362) (p:=10) (q:=68) (batch dx45_362 up45_362 lo45_362)
    (combine (a:=45) (b:=372) (p:=15) (q:=53) (batch dx45_372 up45_372 lo45_372)
    (combine (a:=45) (b:=387) (p:=18) (q:=35) (batch dx45_387 up45_387 lo45_387)
    (combine (a:=45) (b:=405) (p:=18) (q:=17) (batch dx45_405 up45_405 lo45_405)
    (batch dx45_423 up45_423 lo45_423)))))))))))))))))))))
#print axioms band45
theorem band46 : Window 46 184 256 :=
    (combine (a:=46) (b:=184) (p:=18) (q:=238) (batch dx46_184 up46_184 lo46_184)
    (combine (a:=46) (b:=202) (p:=18) (q:=220) (batch dx46_202 up46_202 lo46_202)
    (combine (a:=46) (b:=220) (p:=18) (q:=202) (batch dx46_220 up46_220 lo46_220)
    (combine (a:=46) (b:=238) (p:=18) (q:=184) (batch dx46_238 up46_238 lo46_238)
    (combine (a:=46) (b:=256) (p:=18) (q:=166) (batch dx46_256 up46_256 lo46_256)
    (combine (a:=46) (b:=274) (p:=18) (q:=148) (batch dx46_274 up46_274 lo46_274)
    (combine (a:=46) (b:=292) (p:=8) (q:=140) (batch dx46_292 up46_292 lo46_292)
    (combine (a:=46) (b:=300) (p:=7) (q:=133) (batch dx46_300 up46_300 lo46_300)
    (combine (a:=46) (b:=307) (p:=10) (q:=123) (batch dx46_307 up46_307 lo46_307)
    (combine (a:=46) (b:=317) (p:=12) (q:=111) (batch dx46_317 up46_317 lo46_317)
    (combine (a:=46) (b:=329) (p:=7) (q:=104) (batch dx46_329 up46_329 lo46_329)
    (combine (a:=46) (b:=336) (p:=8) (q:=96) (batch dx46_336 up46_336 lo46_336)
    (combine (a:=46) (b:=344) (p:=9) (q:=87) (batch dx46_344 up46_344 lo46_344)
    (combine (a:=46) (b:=353) (p:=8) (q:=79) (batch dx46_353 up46_353 lo46_353)
    (combine (a:=46) (b:=361) (p:=11) (q:=68) (batch dx46_361 up46_361 lo46_361)
    (combine (a:=46) (b:=372) (p:=13) (q:=55) (batch dx46_372 up46_372 lo46_372)
    (combine (a:=46) (b:=385) (p:=18) (q:=37) (batch dx46_385 up46_385 lo46_385)
    (combine (a:=46) (b:=403) (p:=18) (q:=19) (batch dx46_403 up46_403 lo46_403)
    (combine (a:=46) (b:=421) (p:=18) (q:=1) (batch dx46_421 up46_421 lo46_421)
    (batch dx46_439 up46_439 lo46_439))))))))))))))))))))
#print axioms band46
theorem band47 : Window 47 188 252 :=
    (combine (a:=47) (b:=188) (p:=18) (q:=234) (batch dx47_188 up47_188 lo47_188)
    (combine (a:=47) (b:=206) (p:=18) (q:=216) (batch dx47_206 up47_206 lo47_206)
    (combine (a:=47) (b:=224) (p:=18) (q:=198) (batch dx47_224 up47_224 lo47_224)
    (combine (a:=47) (b:=242) (p:=18) (q:=180) (batch dx47_242 up47_242 lo47_242)
    (combine (a:=47) (b:=260) (p:=18) (q:=162) (batch dx47_260 up47_260 lo47_260)
    (combine (a:=47) (b:=278) (p:=18) (q:=144) (batch dx47_278 up47_278 lo47_278)
    (combine (a:=47) (b:=296) (p:=18) (q:=126) (batch dx47_296 up47_296 lo47_296)
    (combine (a:=47) (b:=314) (p:=17) (q:=109) (batch dx47_314 up47_314 lo47_314)
    (combine (a:=47) (b:=331) (p:=10) (q:=99) (batch dx47_331 up47_331 lo47_331)
    (combine (a:=47) (b:=341) (p:=9) (q:=90) (batch dx47_341 up47_341 lo47_341)
    (combine (a:=47) (b:=350) (p:=9) (q:=81) (batch dx47_350 up47_350 lo47_350)
    (combine (a:=47) (b:=359) (p:=10) (q:=71) (batch dx47_359 up47_359 lo47_359)
    (combine (a:=47) (b:=369) (p:=11) (q:=60) (batch dx47_369 up47_369 lo47_369)
    (combine (a:=47) (b:=380) (p:=12) (q:=48) (batch dx47_380 up47_380 lo47_380)
    (combine (a:=47) (b:=392) (p:=18) (q:=30) (batch dx47_392 up47_392 lo47_392)
    (combine (a:=47) (b:=410) (p:=18) (q:=12) (batch dx47_410 up47_410 lo47_410)
    (batch dx47_428 up47_428 lo47_428)))))))))))))))))
#print axioms band47
end RectangularH3.Upper.Ridge.FC

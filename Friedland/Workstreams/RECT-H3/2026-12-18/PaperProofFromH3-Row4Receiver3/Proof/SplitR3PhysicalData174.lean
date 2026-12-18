import SplitR3Recognize174

namespace RectangularH3.SmallWide.Split174
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split168
noncomputable section

inductive R3Desc where
  | unit (middle third : ℕ)
  | combo (owner offset frame third : ℕ)
  deriving Inhabited
def r3PhysicalRows (s : Fin 39) : List R3Desc :=
  match s.val with
  | 0 => [.unit 158 158,.unit 159 159,.unit 160 160,.unit 161 161,.unit 162 162,.unit 163 163,.unit 164 164,.unit 165 165,.unit 166 166,.unit 167 167,.unit 168 168,.unit 39 39,.unit 40 39,.unit 41 39,.unit 42 39,.unit 43 39,.unit 44 39,.unit 45 39,.unit 46 39,.unit 47 39,.unit 48 39,.unit 49 39,.unit 50 39,.unit 51 39,.unit 52 39,.unit 5 5]
  | 1 => [.unit 169 169,.unit 170 170,.unit 171 171,.unit 172 172,.unit 173 173,.unit 174 174,.unit 175 175,.unit 176 176,.unit 177 177,.unit 178 178,.unit 179 179,.unit 40 40,.unit 39 40,.unit 41 40,.unit 42 40,.unit 43 40,.unit 44 40,.unit 45 40,.unit 46 40,.unit 47 40,.unit 48 40,.unit 49 40,.unit 50 40,.unit 51 40,.unit 52 40,.unit 6 6]
  | 2 => [.unit 180 180,.unit 181 181,.unit 182 182,.unit 183 183,.unit 184 184,.unit 185 185,.unit 186 186,.unit 187 187,.unit 188 188,.unit 189 189,.unit 190 190,.unit 41 41,.unit 39 41,.unit 40 41,.unit 42 41,.unit 43 41,.unit 44 41,.unit 45 41,.unit 46 41,.unit 47 41,.unit 48 41,.unit 49 41,.unit 50 41,.unit 51 41,.unit 52 41,.unit 7 7]
  | 3 => [.unit 191 191,.unit 192 192,.unit 193 193,.unit 194 194,.unit 195 195,.unit 196 196,.unit 197 197,.unit 198 198,.unit 199 199,.unit 200 200,.unit 201 201,.unit 42 42,.unit 39 42,.unit 40 42,.unit 41 42,.unit 43 42,.unit 44 42,.unit 45 42,.unit 46 42,.unit 47 42,.unit 48 42,.unit 49 42,.unit 50 42,.unit 51 42,.unit 52 42,.unit 8 8]
  | 4 => [.unit 202 202,.unit 203 203,.unit 204 204,.unit 205 205,.unit 206 206,.unit 207 207,.unit 208 208,.unit 209 209,.unit 210 210,.unit 211 211,.unit 212 212,.unit 43 43,.unit 39 43,.unit 40 43,.unit 41 43,.unit 42 43,.unit 44 43,.unit 45 43,.unit 46 43,.unit 47 43,.unit 48 43,.unit 49 43,.unit 50 43,.unit 51 43,.unit 52 43,.unit 9 9]
  | 5 => [.unit 213 213,.unit 214 214,.unit 215 215,.unit 216 216,.unit 217 217,.unit 218 218,.unit 219 219,.unit 220 220,.unit 221 221,.unit 222 222,.unit 223 223,.unit 44 44,.unit 39 44,.unit 40 44,.unit 41 44,.unit 42 44,.unit 43 44,.unit 45 44,.unit 46 44,.unit 47 44,.unit 48 44,.unit 49 44,.unit 50 44,.unit 51 44,.unit 52 44,.unit 10 10]
  | 6 => [.unit 224 224,.unit 225 225,.unit 226 226,.unit 227 227,.unit 228 228,.unit 229 229,.unit 230 230,.unit 231 231,.unit 232 232,.unit 233 233,.unit 234 234,.unit 45 45,.unit 39 45,.unit 40 45,.unit 41 45,.unit 42 45,.unit 43 45,.unit 44 45,.unit 46 45,.unit 47 45,.unit 48 45,.unit 49 45,.unit 50 45,.unit 51 45,.unit 52 45,.unit 11 11]
  | 7 => [.unit 235 235,.unit 236 236,.unit 237 237,.unit 238 238,.unit 239 239,.unit 240 240,.unit 241 241,.unit 242 242,.unit 243 243,.unit 244 244,.unit 245 245,.unit 53 53,.combo 1 0 0 53,.combo 1 0 1 53,.combo 1 0 2 53,.combo 1 0 3 53,.combo 1 0 4 53,.combo 1 0 5 53,.combo 1 0 6 53,.combo 1 0 7 53,.combo 1 0 8 53,.combo 1 0 9 53,.combo 1 0 10 53,.combo 1 0 11 53,.combo 1 0 12 53,.unit 26 26]
  | 8 => [.unit 246 246,.unit 247 247,.unit 248 248,.unit 249 249,.unit 250 250,.unit 251 251,.unit 252 252,.unit 253 253,.unit 254 254,.unit 255 255,.unit 256 256,.unit 54 54,.unit 53 54,.combo 1 1 1 54,.combo 1 1 2 54,.combo 1 1 3 54,.combo 1 1 4 54,.combo 1 1 5 54,.combo 1 1 6 54,.combo 1 1 7 54,.combo 1 1 8 54,.combo 1 1 9 54,.combo 1 1 10 54,.combo 1 1 11 54,.combo 1 1 12 54,.unit 27 27]
  | 9 => [.unit 257 257,.unit 258 258,.unit 259 259,.unit 260 260,.unit 261 261,.unit 262 262,.unit 263 263,.unit 264 264,.unit 265 265,.unit 266 266,.unit 267 267,.unit 55 55,.unit 53 55,.unit 54 55,.combo 1 2 2 55,.combo 1 2 3 55,.combo 1 2 4 55,.combo 1 2 5 55,.combo 1 2 6 55,.combo 1 2 7 55,.combo 1 2 8 55,.combo 1 2 9 55,.combo 1 2 10 55,.combo 1 2 11 55,.combo 1 2 12 55,.unit 28 28]
  | 10 => [.unit 268 268,.unit 269 269,.unit 270 270,.unit 271 271,.unit 272 272,.unit 273 273,.unit 274 274,.unit 275 275,.unit 276 276,.unit 277 277,.unit 278 278,.unit 56 56,.unit 53 56,.unit 54 56,.unit 55 56,.combo 1 3 3 56,.combo 1 3 4 56,.combo 1 3 5 56,.combo 1 3 6 56,.combo 1 3 7 56,.combo 1 3 8 56,.combo 1 3 9 56,.combo 1 3 10 56,.combo 1 3 11 56,.combo 1 3 12 56,.unit 29 29]
  | 11 => [.unit 279 279,.unit 280 280,.unit 281 281,.unit 282 282,.unit 283 283,.unit 284 284,.unit 285 285,.unit 286 286,.unit 287 287,.unit 288 288,.unit 289 289,.unit 57 57,.unit 53 57,.unit 54 57,.unit 55 57,.unit 56 57,.combo 1 4 4 57,.combo 1 4 5 57,.combo 1 4 6 57,.combo 1 4 7 57,.combo 1 4 8 57,.combo 1 4 9 57,.combo 1 4 10 57,.combo 1 4 11 57,.combo 1 4 12 57,.unit 30 30]
  | 12 => [.unit 290 290,.unit 291 291,.unit 292 292,.unit 293 293,.unit 294 294,.unit 295 295,.unit 296 296,.unit 297 297,.unit 298 298,.unit 299 299,.unit 300 300,.unit 58 58,.unit 53 58,.unit 54 58,.unit 55 58,.unit 56 58,.unit 57 58,.combo 1 5 5 58,.combo 1 5 6 58,.combo 1 5 7 58,.combo 1 5 8 58,.combo 1 5 9 58,.combo 1 5 10 58,.combo 1 5 11 58,.combo 1 5 12 58,.unit 31 31]
  | 13 => [.unit 301 301,.unit 302 302,.unit 303 303,.unit 304 304,.unit 305 305,.unit 306 306,.unit 307 307,.unit 308 308,.unit 309 309,.unit 310 310,.unit 311 311,.unit 312 312,.unit 313 313,.unit 314 314,.unit 315 315,.unit 63 63,.unit 53 63,.unit 54 63,.unit 55 63,.unit 56 63,.unit 57 63,.unit 58 63,.combo 1 10 10 63,.combo 1 10 11 63,.combo 1 10 12 63,.unit 4 4]
  | 14 => [.unit 316 316,.unit 317 317,.unit 318 318,.unit 319 319,.unit 320 320,.unit 321 321,.unit 322 322,.unit 323 323,.unit 324 324,.unit 325 325,.unit 326 326,.unit 327 327,.unit 328 328,.unit 329 329,.unit 330 330,.unit 331 331,.unit 46 46,.unit 39 46,.unit 40 46,.unit 41 46,.unit 42 46,.unit 43 46,.unit 44 46,.unit 45 46,.unit 22 22,.unit 12 22]
  | 15 => [.unit 332 332,.unit 333 333,.unit 334 334,.unit 335 335,.unit 336 336,.unit 337 337,.unit 338 338,.unit 339 339,.unit 340 340,.unit 341 341,.unit 342 342,.unit 343 343,.unit 344 344,.unit 345 345,.unit 346 346,.unit 347 347,.unit 47 47,.unit 39 47,.unit 40 47,.unit 41 47,.unit 42 47,.unit 43 47,.unit 44 47,.unit 45 47,.unit 23 23,.unit 12 23]
  | 16 => [.unit 348 348,.unit 349 349,.unit 350 350,.unit 351 351,.unit 352 352,.unit 353 353,.unit 354 354,.unit 355 355,.unit 356 356,.unit 357 357,.unit 358 358,.unit 359 359,.unit 360 360,.unit 361 361,.unit 362 362,.unit 363 363,.unit 48 48,.unit 39 48,.unit 40 48,.unit 41 48,.unit 42 48,.unit 43 48,.unit 44 48,.unit 45 48,.unit 24 24,.unit 12 24]
  | 17 => [.unit 364 364,.unit 365 365,.unit 366 366,.unit 367 367,.unit 368 368,.unit 369 369,.unit 370 370,.unit 371 371,.unit 372 372,.unit 373 373,.unit 374 374,.unit 375 375,.unit 376 376,.unit 377 377,.unit 378 378,.unit 379 379,.unit 49 49,.unit 39 49,.unit 40 49,.unit 41 49,.unit 42 49,.unit 43 49,.unit 44 49,.unit 45 49,.unit 25 25,.unit 12 25]
  | 18 => [.unit 380 380,.unit 381 381,.unit 382 382,.unit 50 50,.unit 39 50,.unit 40 50,.unit 41 50,.unit 42 50,.unit 43 50,.unit 44 50,.unit 45 50,.unit 0 0,.unit 78 78,.unit 65 78,.unit 66 78,.unit 67 78,.unit 68 78,.unit 69 78,.unit 70 78,.unit 71 78,.unit 72 78,.unit 73 78,.unit 74 78,.unit 75 78,.unit 76 78,.unit 77 78]
  | 19 => [.unit 383 383,.unit 384 384,.unit 385 385,.unit 386 386,.unit 387 387,.unit 388 388,.unit 389 389,.unit 390 390,.unit 391 391,.unit 392 392,.unit 393 393,.unit 394 394,.unit 395 395,.unit 396 396,.unit 397 397,.unit 398 398,.unit 399 399,.unit 51 51,.unit 39 51,.unit 40 51,.unit 41 51,.unit 42 51,.unit 43 51,.unit 44 51,.unit 45 51,.unit 1 1]
  | 20 => [.unit 400 400,.unit 401 401,.unit 402 402,.unit 403 403,.unit 404 404,.unit 405 405,.unit 406 406,.unit 407 407,.unit 408 408,.unit 409 409,.unit 410 410,.unit 411 411,.unit 412 412,.unit 413 413,.unit 414 414,.unit 415 415,.unit 416 416,.unit 52 52,.unit 39 52,.unit 40 52,.unit 41 52,.unit 42 52,.unit 43 52,.unit 44 52,.unit 45 52,.unit 2 2]
  | 21 => [.unit 417 417,.unit 418 418,.unit 419 419,.unit 420 420,.unit 421 421,.unit 422 422,.unit 423 423,.unit 424 424,.unit 425 425,.unit 426 426,.unit 427 427,.unit 428 428,.unit 429 429,.unit 430 430,.unit 431 431,.unit 432 432,.unit 433 433,.unit 64 64,.unit 53 64,.unit 54 64,.unit 55 64,.unit 56 64,.unit 57 64,.unit 58 64,.unit 63 64,.unit 3 3]
  | 22 => [.unit 434 434,.unit 435 435,.unit 436 436,.unit 437 437,.unit 438 438,.unit 439 439,.unit 440 440,.unit 441 441,.unit 442 442,.unit 443 443,.unit 444 444,.unit 445 445,.unit 446 446,.unit 447 447,.unit 448 448,.unit 449 449,.unit 450 450,.unit 59 59,.unit 53 59,.unit 54 59,.unit 55 59,.unit 56 59,.unit 57 59,.unit 58 59,.unit 18 18,.unit 12 18]
  | 23 => [.unit 451 451,.unit 452 452,.unit 453 453,.unit 454 454,.unit 455 455,.unit 456 456,.unit 457 457,.unit 458 458,.unit 459 459,.unit 460 460,.unit 461 461,.unit 462 462,.unit 463 463,.unit 464 464,.unit 465 465,.unit 466 466,.unit 467 467,.unit 60 60,.unit 53 60,.unit 54 60,.unit 55 60,.unit 56 60,.unit 57 60,.unit 58 60,.unit 19 19,.unit 12 19]
  | 24 => [.unit 468 468,.unit 469 469,.unit 470 470,.unit 471 471,.unit 472 472,.unit 473 473,.unit 474 474,.unit 475 475,.unit 476 476,.unit 477 477,.unit 478 478,.unit 479 479,.unit 480 480,.unit 481 481,.unit 482 482,.unit 483 483,.unit 484 484,.unit 61 61,.unit 53 61,.unit 54 61,.unit 55 61,.unit 56 61,.unit 57 61,.unit 58 61,.unit 20 20,.unit 12 20]
  | 25 => [.unit 485 485,.unit 486 486,.unit 487 487,.unit 488 488,.unit 489 489,.unit 490 490,.unit 491 491,.unit 492 492,.unit 493 493,.unit 494 494,.unit 495 495,.unit 496 496,.unit 497 497,.unit 498 498,.unit 499 499,.unit 500 500,.unit 501 501,.unit 62 62,.unit 53 62,.unit 54 62,.unit 55 62,.unit 56 62,.unit 57 62,.unit 58 62,.unit 21 21,.unit 12 21]
  | 26 => [.unit 502 502,.unit 503 503,.unit 504 504,.unit 505 505,.unit 32 32,.combo 0 6 6 32,.combo 0 6 7 32,.combo 0 6 8 32,.combo 0 6 9 32,.combo 0 6 10 32,.combo 0 6 11 32,.combo 0 6 12 32,.unit 73 73,.unit 65 73,.unit 66 73,.unit 67 73,.unit 68 73,.unit 69 73,.unit 70 73,.unit 71 73,.unit 72 73,.unit 74 73,.unit 75 73,.unit 76 73,.unit 77 73,.unit 78 73]
  | 27 => [.unit 506 506,.unit 507 507,.unit 508 508,.unit 509 509,.unit 33 33,.unit 32 33,.combo 0 7 7 33,.combo 0 7 8 33,.combo 0 7 9 33,.combo 0 7 10 33,.combo 0 7 11 33,.combo 0 7 12 33,.unit 74 74,.unit 65 74,.unit 66 74,.unit 67 74,.unit 68 74,.unit 69 74,.unit 70 74,.unit 71 74,.unit 72 74,.unit 73 74,.unit 75 74,.unit 76 74,.unit 77 74,.unit 78 74]
  | 28 => [.unit 510 510,.unit 511 511,.unit 512 512,.unit 513 513,.unit 34 34,.unit 32 34,.unit 33 34,.combo 0 8 8 34,.combo 0 8 9 34,.combo 0 8 10 34,.combo 0 8 11 34,.combo 0 8 12 34,.unit 75 75,.unit 65 75,.unit 66 75,.unit 67 75,.unit 68 75,.unit 69 75,.unit 70 75,.unit 71 75,.unit 72 75,.unit 73 75,.unit 74 75,.unit 76 75,.unit 77 75,.unit 78 75]
  | 29 => [.unit 514 514,.unit 515 515,.unit 516 516,.unit 517 517,.unit 35 35,.unit 32 35,.unit 33 35,.unit 34 35,.combo 0 9 9 35,.combo 0 9 10 35,.combo 0 9 11 35,.combo 0 9 12 35,.unit 76 76,.unit 65 76,.unit 66 76,.unit 67 76,.unit 68 76,.unit 69 76,.unit 70 76,.unit 71 76,.unit 72 76,.unit 73 76,.unit 74 76,.unit 75 76,.unit 77 76,.unit 78 76]
  | 30 => [.unit 518 518,.unit 519 519,.unit 520 520,.unit 521 521,.unit 36 36,.unit 32 36,.unit 33 36,.unit 34 36,.unit 35 36,.combo 0 10 10 36,.combo 0 10 11 36,.combo 0 10 12 36,.unit 77 77,.unit 65 77,.unit 66 77,.unit 67 77,.unit 68 77,.unit 69 77,.unit 70 77,.unit 71 77,.unit 72 77,.unit 73 77,.unit 74 77,.unit 75 77,.unit 76 77,.unit 78 77]
  | 31 => [.unit 522 522,.unit 523 523,.unit 524 524,.unit 525 525,.unit 526 526,.unit 38 38,.unit 32 38,.unit 33 38,.unit 34 38,.unit 35 38,.unit 36 38,.combo 0 12 12 38,.unit 72 72,.unit 65 72,.unit 66 72,.unit 67 72,.unit 68 72,.unit 69 72,.unit 70 72,.unit 71 72,.unit 73 72,.unit 74 72,.unit 75 72,.unit 76 72,.unit 77 72,.unit 78 72]
  | 32 => [.unit 527 527,.unit 528 528,.unit 529 529,.unit 530 530,.unit 531 531,.unit 532 532,.unit 37 37,.unit 32 37,.unit 33 37,.unit 34 37,.unit 35 37,.unit 36 37,.unit 71 71,.unit 65 71,.unit 66 71,.unit 67 71,.unit 68 71,.unit 69 71,.unit 70 71,.unit 72 71,.unit 73 71,.unit 74 71,.unit 75 71,.unit 76 71,.unit 77 71,.unit 78 71]
  | 33 => [.unit 533 533,.unit 534 534,.unit 535 535,.unit 536 536,.unit 537 537,.unit 538 538,.unit 539 539,.unit 540 540,.unit 541 541,.unit 542 542,.unit 12 12,.unit 13 12,.unit 65 65,.unit 66 65,.unit 67 65,.unit 68 65,.unit 69 65,.unit 70 65,.unit 71 65,.unit 72 65,.unit 73 65,.unit 74 65,.unit 75 65,.unit 76 65,.unit 77 65,.unit 78 65]
  | 34 => [.unit 543 543,.unit 544 544,.unit 545 545,.unit 546 546,.unit 547 547,.unit 548 548,.unit 549 549,.unit 550 550,.unit 551 551,.unit 552 552,.unit 13 13,.unit 12 13,.unit 66 66,.unit 65 66,.unit 67 66,.unit 68 66,.unit 69 66,.unit 70 66,.unit 71 66,.unit 72 66,.unit 73 66,.unit 74 66,.unit 75 66,.unit 76 66,.unit 77 66,.unit 78 66]
  | 35 => [.unit 553 553,.unit 554 554,.unit 555 555,.unit 556 556,.unit 557 557,.unit 558 558,.unit 559 559,.unit 560 560,.unit 561 561,.unit 562 562,.unit 14 14,.unit 12 14,.unit 67 67,.unit 65 67,.unit 66 67,.unit 68 67,.unit 69 67,.unit 70 67,.unit 71 67,.unit 72 67,.unit 73 67,.unit 74 67,.unit 75 67,.unit 76 67,.unit 77 67,.unit 78 67]
  | 36 => [.unit 563 563,.unit 564 564,.unit 565 565,.unit 566 566,.unit 567 567,.unit 568 568,.unit 569 569,.unit 570 570,.unit 571 571,.unit 572 572,.unit 15 15,.unit 12 15,.unit 68 68,.unit 65 68,.unit 66 68,.unit 67 68,.unit 69 68,.unit 70 68,.unit 71 68,.unit 72 68,.unit 73 68,.unit 74 68,.unit 75 68,.unit 76 68,.unit 77 68,.unit 78 68]
  | 37 => [.unit 573 573,.unit 574 574,.unit 575 575,.unit 576 576,.unit 577 577,.unit 578 578,.unit 579 579,.unit 580 580,.unit 581 581,.unit 582 582,.unit 16 16,.unit 12 16,.unit 69 69,.unit 65 69,.unit 66 69,.unit 67 69,.unit 68 69,.unit 70 69,.unit 71 69,.unit 72 69,.unit 73 69,.unit 74 69,.unit 75 69,.unit 76 69,.unit 77 69,.unit 78 69]
  | 38 => [.unit 583 583,.unit 584 584,.unit 585 585,.unit 586 586,.unit 587 587,.unit 588 588,.unit 589 589,.unit 590 590,.unit 591 591,.unit 592 592,.unit 17 17,.unit 12 17,.unit 70 70,.unit 65 70,.unit 66 70,.unit 67 70,.unit 68 70,.unit 69 70,.unit 71 70,.unit 72 70,.unit 73 70,.unit 74 70,.unit 75 70,.unit 76 70,.unit 77 70,.unit 78 70]
  | _ => []

def R3Desc.third : R3Desc → ℕ
  | .unit _ e | .combo _ _ _ e => e

def R3Desc.valid : R3Desc → Prop
  | .unit m e => m<593 ∧ e<593 ∧ r3UnitRule m e
  | .combo i t k e => t≤k ∧ k<13 ∧ e<593 ∧
      ((i=0 ∧ e=26+t ∧ (408021897216 : ℕ).testBit (26+t)=true) ∨
       (i=1 ∧ t<12 ∧ e=53+t ∧ (49291136 : ℕ).testBit (14+t)=false))

instance (r : R3Desc) : Decidable r.valid := by cases r <;> unfold R3Desc.valid <;> infer_instance

set_option maxHeartbeats 4000000 in
theorem r3PhysicalChecks (s : Fin 39) :
    (r3PhysicalRows s).length=26 ∧ (r3PhysicalRows s).all (fun r => decide r.valid)=true := by
  fin_cases s <;> decide +kernel

def r3PhysicalRow (s : Fin 39) (j : Fin 26) : R3Desc :=
  (r3PhysicalRows s)[j.val]'(Nat.lt_of_lt_of_eq j.isLt (r3PhysicalChecks s).1.symm)

theorem r3PhysicalRow_valid (s : Fin 39) (j : Fin 26) :
    (r3PhysicalRow s j).valid :=
  of_decide_eq_true (List.all_eq_true.mp (r3PhysicalChecks s).2 _
    (List.getElem_mem (Nat.lt_of_lt_of_eq j.isLt (r3PhysicalChecks s).1.symm)))

theorem R3Desc.third_lt (r : R3Desc) (h : r.valid) : r.third<593 := by
  cases r with
  | unit m e => exact h.2.1
  | combo i t k e => exact h.2.2.1

def r3PhysicalThird (s : Fin 39) (j : Fin 26) : Fin 593 :=
  ⟨(r3PhysicalRow s j).third, (r3PhysicalRow s j).third_lt (r3PhysicalRow_valid s j)⟩

#print axioms r3PhysicalChecks
#print axioms r3PhysicalThird
end
end RectangularH3.SmallWide.Split174

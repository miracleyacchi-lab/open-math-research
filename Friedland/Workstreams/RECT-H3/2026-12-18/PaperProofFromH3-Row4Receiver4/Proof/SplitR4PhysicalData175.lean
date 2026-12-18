import SplitR4Recognize175

namespace RectangularH3.SmallWide.Split175
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split168
noncomputable section

inductive R4Desc where
  | unit (middle third : ℕ)
  | combo (owner offset frame third : ℕ)
  deriving Inhabited
def r4PhysicalRows (s : Fin 39) : List R4Desc :=
  match s.val with
  | 0 => [.unit 0 0,.unit 1 1,.unit 2 2,.unit 3 3,.unit 4 4,.unit 5 5,.unit 79 79,.unit 80 79,.unit 81 79,.unit 82 79,.unit 83 79,.unit 84 79,.unit 85 79,.unit 86 79,.unit 87 79,.unit 88 79,.unit 89 79,.unit 90 79,.unit 91 79,.unit 92 79,.unit 49 49,.unit 46 49,.unit 47 49,.unit 48 49,.unit 50 49,.unit 51 49,.unit 52 49]
  | 1 => [.unit 6 6,.unit 7 7,.unit 8 8,.unit 9 9,.unit 10 10,.unit 11 11,.unit 80 80,.unit 79 80,.unit 81 80,.unit 82 80,.unit 83 80,.unit 84 80,.unit 85 80,.unit 86 80,.unit 87 80,.unit 88 80,.unit 89 80,.unit 90 80,.unit 91 80,.unit 92 80,.unit 50 50,.unit 46 50,.unit 47 50,.unit 48 50,.unit 49 50,.unit 51 50,.unit 52 50]
  | 2 => [.unit 12 12,.unit 13 13,.unit 14 14,.unit 15 15,.unit 16 16,.unit 17 17,.unit 81 81,.unit 79 81,.unit 80 81,.unit 82 81,.unit 83 81,.unit 84 81,.unit 85 81,.unit 86 81,.unit 87 81,.unit 88 81,.unit 89 81,.unit 90 81,.unit 91 81,.unit 92 81,.unit 51 51,.unit 46 51,.unit 47 51,.unit 48 51,.unit 49 51,.unit 50 51,.unit 52 51]
  | 3 => [.unit 18 18,.unit 19 19,.unit 20 20,.unit 21 21,.unit 22 22,.unit 23 23,.unit 82 82,.unit 79 82,.unit 80 82,.unit 81 82,.unit 83 82,.unit 84 82,.unit 85 82,.unit 86 82,.unit 87 82,.unit 88 82,.unit 89 82,.unit 90 82,.unit 91 82,.unit 92 82,.unit 52 52,.unit 46 52,.unit 47 52,.unit 48 52,.unit 49 52,.unit 50 52,.unit 51 52]
  | 4 => [.unit 24 24,.unit 25 25,.unit 26 26,.unit 27 27,.unit 28 28,.unit 29 29,.unit 83 83,.unit 79 83,.unit 80 83,.unit 81 83,.unit 82 83,.unit 84 83,.unit 85 83,.unit 86 83,.unit 87 83,.unit 88 83,.unit 89 83,.unit 90 83,.unit 91 83,.unit 92 83,.unit 64 64,.unit 59 64,.unit 60 64,.unit 61 64,.unit 62 64,.combo 1 11 11 64,.combo 1 11 12 64]
  | 5 => [.unit 30 30,.unit 31 31,.unit 32 32,.unit 33 33,.unit 34 34,.unit 35 35,.unit 36 36,.unit 37 37,.unit 84 84,.unit 79 84,.unit 80 84,.unit 81 84,.unit 82 84,.unit 83 84,.unit 85 84,.unit 86 84,.unit 87 84,.unit 88 84,.unit 89 84,.unit 90 84,.unit 91 84,.unit 92 84,.unit 63 63,.unit 59 63,.unit 60 63,.unit 61 63,.unit 62 63]
  | 6 => [.unit 38 38,.unit 65 65,.unit 66 66,.unit 67 67,.unit 68 68,.unit 69 69,.unit 70 70,.unit 71 71,.unit 72 72,.unit 73 73,.unit 74 74,.unit 75 75,.unit 85 85,.unit 79 85,.unit 80 85,.unit 81 85,.unit 82 85,.unit 83 85,.unit 84 85,.unit 86 85,.unit 87 85,.unit 88 85,.unit 89 85,.unit 90 85,.unit 91 85,.unit 92 85,.unit 39 39]
  | 7 => [.unit 76 76,.unit 77 77,.unit 78 78,.unit 197 197,.unit 198 198,.unit 199 199,.unit 200 200,.unit 201 201,.unit 202 202,.unit 203 203,.unit 204 204,.unit 205 205,.unit 86 86,.unit 79 86,.unit 80 86,.unit 81 86,.unit 82 86,.unit 83 86,.unit 84 86,.unit 85 86,.unit 87 86,.unit 88 86,.unit 89 86,.unit 90 86,.unit 91 86,.unit 92 86,.unit 40 40]
  | 8 => [.unit 206 206,.unit 207 207,.unit 208 208,.unit 209 209,.unit 210 210,.unit 211 211,.unit 212 212,.unit 213 213,.unit 214 214,.unit 215 215,.unit 216 216,.unit 217 217,.unit 87 87,.unit 79 87,.unit 80 87,.unit 81 87,.unit 82 87,.unit 83 87,.unit 84 87,.unit 85 87,.unit 86 87,.unit 88 87,.unit 89 87,.unit 90 87,.unit 91 87,.unit 92 87,.unit 41 41]
  | 9 => [.unit 218 218,.unit 219 219,.unit 220 220,.unit 221 221,.unit 222 222,.unit 223 223,.unit 224 224,.unit 225 225,.unit 226 226,.unit 227 227,.unit 228 228,.unit 229 229,.unit 88 88,.unit 79 88,.unit 80 88,.unit 81 88,.unit 82 88,.unit 83 88,.unit 84 88,.unit 85 88,.unit 86 88,.unit 87 88,.unit 89 88,.unit 90 88,.unit 91 88,.unit 92 88,.unit 42 42]
  | 10 => [.unit 230 230,.unit 231 231,.unit 232 232,.unit 233 233,.unit 234 234,.unit 235 235,.unit 236 236,.unit 237 237,.unit 238 238,.unit 239 239,.unit 240 240,.unit 241 241,.unit 89 89,.unit 79 89,.unit 80 89,.unit 81 89,.unit 82 89,.unit 83 89,.unit 84 89,.unit 85 89,.unit 86 89,.unit 87 89,.unit 88 89,.unit 90 89,.unit 91 89,.unit 92 89,.unit 43 43]
  | 11 => [.unit 242 242,.unit 243 243,.unit 244 244,.unit 245 245,.unit 246 246,.unit 247 247,.unit 248 248,.unit 249 249,.unit 250 250,.unit 251 251,.unit 252 252,.unit 253 253,.unit 90 90,.unit 79 90,.unit 80 90,.unit 81 90,.unit 82 90,.unit 83 90,.unit 84 90,.unit 85 90,.unit 86 90,.unit 87 90,.unit 88 90,.unit 89 90,.unit 91 90,.unit 92 90,.unit 44 44]
  | 12 => [.unit 254 254,.unit 255 255,.unit 256 256,.unit 257 257,.unit 258 258,.unit 259 259,.unit 260 260,.unit 261 261,.unit 262 262,.unit 263 263,.unit 264 264,.unit 265 265,.unit 91 91,.unit 79 91,.unit 80 91,.unit 81 91,.unit 82 91,.unit 83 91,.unit 84 91,.unit 85 91,.unit 86 91,.unit 87 91,.unit 88 91,.unit 89 91,.unit 90 91,.unit 92 91,.unit 45 45]
  | 13 => [.unit 266 266,.unit 267 267,.unit 268 268,.unit 269 269,.unit 270 270,.unit 271 271,.unit 272 272,.unit 273 273,.unit 274 274,.unit 275 275,.unit 276 276,.unit 277 277,.unit 92 92,.unit 79 92,.unit 80 92,.unit 81 92,.unit 82 92,.unit 83 92,.unit 84 92,.unit 85 92,.unit 86 92,.unit 87 92,.unit 88 92,.unit 89 92,.unit 90 92,.unit 91 92,.unit 53 53]
  | 14 => [.unit 278 278,.unit 279 279,.unit 280 280,.unit 281 281,.unit 282 282,.unit 283 283,.unit 284 284,.unit 285 285,.unit 286 286,.unit 287 287,.unit 288 288,.unit 289 289,.unit 93 93,.unit 79 93,.unit 80 93,.unit 81 93,.unit 82 93,.unit 83 93,.unit 84 93,.unit 85 93,.unit 86 93,.unit 87 93,.unit 88 93,.unit 89 93,.unit 90 93,.unit 91 93,.unit 54 54]
  | 15 => [.unit 290 290,.unit 291 291,.unit 292 292,.unit 293 293,.unit 294 294,.unit 295 295,.unit 296 296,.unit 297 297,.unit 298 298,.unit 299 299,.unit 300 300,.unit 301 301,.unit 94 94,.unit 79 94,.unit 80 94,.unit 81 94,.unit 82 94,.unit 83 94,.unit 84 94,.unit 85 94,.unit 86 94,.unit 87 94,.unit 88 94,.unit 89 94,.unit 90 94,.unit 91 94,.unit 55 55]
  | 16 => [.unit 302 302,.unit 303 303,.unit 304 304,.unit 305 305,.unit 306 306,.unit 307 307,.unit 308 308,.unit 309 309,.unit 310 310,.unit 311 311,.unit 312 312,.unit 313 313,.unit 95 95,.unit 79 95,.unit 80 95,.unit 81 95,.unit 82 95,.unit 83 95,.unit 84 95,.unit 85 95,.unit 86 95,.unit 87 95,.unit 88 95,.unit 89 95,.unit 90 95,.unit 91 95,.unit 56 56]
  | 17 => [.unit 314 314,.unit 315 315,.unit 316 316,.unit 317 317,.unit 318 318,.unit 319 319,.unit 320 320,.unit 321 321,.unit 322 322,.unit 323 323,.unit 324 324,.unit 325 325,.unit 96 96,.unit 79 96,.unit 80 96,.unit 81 96,.unit 82 96,.unit 83 96,.unit 84 96,.unit 85 96,.unit 86 96,.unit 87 96,.unit 88 96,.unit 89 96,.unit 90 96,.unit 91 96,.unit 57 57]
  | 18 => [.unit 326 326,.unit 327 327,.unit 328 328,.unit 329 329,.unit 330 330,.unit 331 331,.unit 332 332,.unit 333 333,.unit 334 334,.unit 335 335,.unit 336 336,.unit 337 337,.unit 97 97,.unit 79 97,.unit 80 97,.unit 81 97,.unit 82 97,.unit 83 97,.unit 84 97,.unit 85 97,.unit 86 97,.unit 87 97,.unit 88 97,.unit 89 97,.unit 90 97,.unit 91 97,.unit 58 58]
  | 19 => [.unit 338 338,.unit 339 339,.unit 340 340,.unit 341 341,.unit 342 342,.unit 343 343,.unit 344 344,.unit 345 345,.unit 346 346,.unit 347 347,.unit 348 348,.unit 349 349,.unit 350 350,.unit 98 98,.unit 79 98,.unit 80 98,.unit 81 98,.unit 82 98,.unit 83 98,.unit 84 98,.unit 85 98,.unit 86 98,.unit 87 98,.unit 88 98,.unit 89 98,.unit 90 98,.unit 91 98]
  | 20 => [.unit 351 351,.unit 352 352,.unit 353 353,.unit 354 354,.unit 355 355,.unit 356 356,.unit 357 357,.unit 358 358,.unit 359 359,.unit 360 360,.unit 361 361,.unit 362 362,.unit 363 363,.unit 99 99,.unit 79 99,.unit 80 99,.unit 81 99,.unit 82 99,.unit 83 99,.unit 84 99,.unit 85 99,.unit 86 99,.unit 87 99,.unit 88 99,.unit 89 99,.unit 90 99,.unit 91 99]
  | 21 => [.unit 364 364,.unit 365 365,.unit 366 366,.unit 367 367,.unit 368 368,.unit 369 369,.unit 370 370,.unit 371 371,.unit 372 372,.unit 373 373,.unit 374 374,.unit 375 375,.unit 376 376,.unit 100 100,.unit 79 100,.unit 80 100,.unit 81 100,.unit 82 100,.unit 83 100,.unit 84 100,.unit 85 100,.unit 86 100,.unit 87 100,.unit 88 100,.unit 89 100,.unit 90 100,.unit 91 100]
  | 22 => [.unit 377 377,.unit 378 378,.unit 379 379,.unit 380 380,.unit 381 381,.unit 382 382,.unit 383 383,.unit 384 384,.unit 385 385,.unit 386 386,.unit 387 387,.unit 388 388,.unit 389 389,.unit 101 101,.unit 79 101,.unit 80 101,.unit 81 101,.unit 82 101,.unit 83 101,.unit 84 101,.unit 85 101,.unit 86 101,.unit 87 101,.unit 88 101,.unit 89 101,.unit 90 101,.unit 91 101]
  | 23 => [.unit 390 390,.unit 391 391,.unit 392 392,.unit 393 393,.unit 394 394,.unit 395 395,.unit 396 396,.unit 397 397,.unit 398 398,.unit 399 399,.unit 400 400,.unit 401 401,.unit 402 402,.unit 102 102,.unit 79 102,.unit 80 102,.unit 81 102,.unit 82 102,.unit 83 102,.unit 84 102,.unit 85 102,.unit 86 102,.unit 87 102,.unit 88 102,.unit 89 102,.unit 90 102,.unit 91 102]
  | 24 => [.unit 403 403,.unit 404 404,.unit 405 405,.unit 406 406,.unit 407 407,.unit 408 408,.unit 409 409,.unit 410 410,.unit 411 411,.unit 412 412,.unit 413 413,.unit 414 414,.unit 415 415,.unit 103 103,.unit 79 103,.unit 80 103,.unit 81 103,.unit 82 103,.unit 83 103,.unit 84 103,.unit 85 103,.unit 86 103,.unit 87 103,.unit 88 103,.unit 89 103,.unit 90 103,.unit 91 103]
  | 25 => [.unit 416 416,.unit 417 417,.unit 418 418,.unit 419 419,.unit 420 420,.unit 421 421,.unit 422 422,.unit 423 423,.unit 424 424,.unit 425 425,.unit 426 426,.unit 427 427,.unit 428 428,.unit 104 104,.unit 79 104,.unit 80 104,.unit 81 104,.unit 82 104,.unit 83 104,.unit 84 104,.unit 85 104,.unit 86 104,.unit 87 104,.unit 88 104,.unit 89 104,.unit 90 104,.unit 91 104]
  | 26 => [.unit 429 429,.unit 430 430,.unit 431 431,.unit 432 432,.unit 433 433,.unit 434 434,.unit 435 435,.unit 436 436,.unit 437 437,.unit 438 438,.unit 439 439,.unit 440 440,.unit 441 441,.unit 105 105,.combo 2 0 0 105,.combo 2 0 1 105,.combo 2 0 2 105,.combo 2 0 3 105,.combo 2 0 4 105,.combo 2 0 5 105,.combo 2 0 6 105,.combo 2 0 7 105,.combo 2 0 8 105,.combo 2 0 9 105,.combo 2 0 10 105,.combo 2 0 11 105,.combo 2 0 12 105]
  | 27 => [.unit 442 442,.unit 443 443,.unit 444 444,.unit 445 445,.unit 446 446,.unit 447 447,.unit 448 448,.unit 449 449,.unit 450 450,.unit 451 451,.unit 452 452,.unit 453 453,.unit 454 454,.unit 106 106,.unit 105 106,.combo 2 1 1 106,.combo 2 1 2 106,.combo 2 1 3 106,.combo 2 1 4 106,.combo 2 1 5 106,.combo 2 1 6 106,.combo 2 1 7 106,.combo 2 1 8 106,.combo 2 1 9 106,.combo 2 1 10 106,.combo 2 1 11 106,.combo 2 1 12 106]
  | 28 => [.unit 455 455,.unit 456 456,.unit 457 457,.unit 458 458,.unit 459 459,.unit 460 460,.unit 461 461,.unit 462 462,.unit 463 463,.unit 464 464,.unit 465 465,.unit 466 466,.unit 467 467,.unit 107 107,.unit 105 107,.unit 106 107,.combo 2 2 2 107,.combo 2 2 3 107,.combo 2 2 4 107,.combo 2 2 5 107,.combo 2 2 6 107,.combo 2 2 7 107,.combo 2 2 8 107,.combo 2 2 9 107,.combo 2 2 10 107,.combo 2 2 11 107,.combo 2 2 12 107]
  | 29 => [.unit 468 468,.unit 469 469,.unit 470 470,.unit 471 471,.unit 472 472,.unit 473 473,.unit 474 474,.unit 475 475,.unit 476 476,.unit 477 477,.unit 478 478,.unit 479 479,.unit 480 480,.unit 108 108,.unit 105 108,.unit 106 108,.unit 107 108,.combo 2 3 3 108,.combo 2 3 4 108,.combo 2 3 5 108,.combo 2 3 6 108,.combo 2 3 7 108,.combo 2 3 8 108,.combo 2 3 9 108,.combo 2 3 10 108,.combo 2 3 11 108,.combo 2 3 12 108]
  | 30 => [.unit 481 481,.unit 482 482,.unit 483 483,.unit 484 484,.unit 485 485,.unit 486 486,.unit 487 487,.unit 488 488,.unit 489 489,.unit 490 490,.unit 491 491,.unit 492 492,.unit 493 493,.unit 109 109,.unit 105 109,.unit 106 109,.unit 107 109,.unit 108 109,.combo 2 4 4 109,.combo 2 4 5 109,.combo 2 4 6 109,.combo 2 4 7 109,.combo 2 4 8 109,.combo 2 4 9 109,.combo 2 4 10 109,.combo 2 4 11 109,.combo 2 4 12 109]
  | 31 => [.unit 494 494,.unit 495 495,.unit 496 496,.unit 497 497,.unit 498 498,.unit 499 499,.unit 500 500,.unit 501 501,.unit 502 502,.unit 503 503,.unit 504 504,.unit 505 505,.unit 506 506,.unit 110 110,.unit 105 110,.unit 106 110,.unit 107 110,.unit 108 110,.unit 109 110,.combo 2 5 5 110,.combo 2 5 6 110,.combo 2 5 7 110,.combo 2 5 8 110,.combo 2 5 9 110,.combo 2 5 10 110,.combo 2 5 11 110,.combo 2 5 12 110]
  | 32 => [.unit 507 507,.unit 508 508,.unit 509 509,.unit 510 510,.unit 511 511,.unit 512 512,.unit 513 513,.unit 514 514,.unit 515 515,.unit 516 516,.unit 517 517,.unit 518 518,.unit 117 117,.unit 105 117,.unit 106 117,.unit 107 117,.unit 108 117,.unit 109 117,.unit 110 117,.combo 2 12 12 117,.unit 48 48,.unit 46 48,.unit 47 48,.unit 49 48,.unit 50 48,.unit 51 48,.unit 52 48]
  | 33 => [.unit 519 519,.unit 520 520,.unit 521 521,.unit 522 522,.unit 523 523,.unit 524 524,.unit 525 525,.unit 526 526,.unit 527 527,.unit 528 528,.unit 529 529,.unit 530 530,.unit 111 111,.unit 105 111,.unit 106 111,.unit 107 111,.unit 108 111,.unit 109 111,.unit 110 111,.unit 59 59,.combo 1 6 6 59,.combo 1 6 7 59,.combo 1 6 8 59,.combo 1 6 9 59,.combo 1 6 10 59,.combo 1 6 11 59,.combo 1 6 12 59]
  | 34 => [.unit 531 531,.unit 532 532,.unit 533 533,.unit 534 534,.unit 535 535,.unit 536 536,.unit 537 537,.unit 538 538,.unit 539 539,.unit 540 540,.unit 541 541,.unit 542 542,.unit 112 112,.unit 105 112,.unit 106 112,.unit 107 112,.unit 108 112,.unit 109 112,.unit 110 112,.unit 60 60,.unit 59 60,.combo 1 7 7 60,.combo 1 7 8 60,.combo 1 7 9 60,.combo 1 7 10 60,.combo 1 7 11 60,.combo 1 7 12 60]
  | 35 => [.unit 543 543,.unit 544 544,.unit 545 545,.unit 546 546,.unit 547 547,.unit 548 548,.unit 549 549,.unit 550 550,.unit 551 551,.unit 552 552,.unit 553 553,.unit 554 554,.unit 113 113,.unit 105 113,.unit 106 113,.unit 107 113,.unit 108 113,.unit 109 113,.unit 110 113,.unit 61 61,.unit 59 61,.unit 60 61,.combo 1 8 8 61,.combo 1 8 9 61,.combo 1 8 10 61,.combo 1 8 11 61,.combo 1 8 12 61]
  | 36 => [.unit 555 555,.unit 556 556,.unit 557 557,.unit 558 558,.unit 559 559,.unit 560 560,.unit 561 561,.unit 562 562,.unit 563 563,.unit 564 564,.unit 565 565,.unit 566 566,.unit 114 114,.unit 105 114,.unit 106 114,.unit 107 114,.unit 108 114,.unit 109 114,.unit 110 114,.unit 62 62,.unit 59 62,.unit 60 62,.unit 61 62,.combo 1 9 9 62,.combo 1 9 10 62,.combo 1 9 11 62,.combo 1 9 12 62]
  | 37 => [.unit 567 567,.unit 568 568,.unit 569 569,.unit 570 570,.unit 571 571,.unit 572 572,.unit 573 573,.unit 574 574,.unit 575 575,.unit 576 576,.unit 577 577,.unit 578 578,.unit 579 579,.unit 115 115,.unit 105 115,.unit 106 115,.unit 107 115,.unit 108 115,.unit 109 115,.unit 110 115,.unit 46 46,.unit 47 46,.unit 48 46,.unit 49 46,.unit 50 46,.unit 51 46,.unit 52 46]
  | 38 => [.unit 580 580,.unit 581 581,.unit 582 582,.unit 583 583,.unit 584 584,.unit 585 585,.unit 586 586,.unit 587 587,.unit 588 588,.unit 589 589,.unit 590 590,.unit 591 591,.unit 592 592,.unit 116 116,.unit 105 116,.unit 106 116,.unit 107 116,.unit 108 116,.unit 109 116,.unit 110 116,.unit 47 47,.unit 46 47,.unit 48 47,.unit 49 47,.unit 50 47,.unit 51 47,.unit 52 47]
  | _ => []

def R4Desc.third : R4Desc → ℕ
  | .unit _ e | .combo _ _ _ e => e

def R4Desc.valid : R4Desc → Prop
  | .unit m e => m<593 ∧ e<593 ∧ r4UnitRule m e
  | .combo i t k e => t≤k ∧ k<13 ∧ e<593 ∧
      ((i=1 ∧ t<12 ∧ e=53+t ∧ (49291136 : ℕ).testBit (14+t)=true) ∨
       (i=2 ∧ e=105+t ∧ (270582939648 : ℕ).testBit (26+t)=false))

instance (r : R4Desc) : Decidable r.valid := by cases r <;> unfold R4Desc.valid <;> infer_instance

set_option maxHeartbeats 4000000 in
theorem r4PhysicalChecks (s : Fin 39) :
    (r4PhysicalRows s).length=27 ∧ (r4PhysicalRows s).all (fun r => decide r.valid)=true := by
  fin_cases s <;> decide +kernel

def r4PhysicalRow (s : Fin 39) (j : Fin 27) : R4Desc :=
  (r4PhysicalRows s)[j.val]'(Nat.lt_of_lt_of_eq j.isLt (r4PhysicalChecks s).1.symm)

theorem r4PhysicalRow_valid (s : Fin 39) (j : Fin 27) :
    (r4PhysicalRow s j).valid :=
  of_decide_eq_true (List.all_eq_true.mp (r4PhysicalChecks s).2 _
    (List.getElem_mem (Nat.lt_of_lt_of_eq j.isLt (r4PhysicalChecks s).1.symm)))

theorem R4Desc.third_lt (r : R4Desc) (h : r.valid) : r.third<593 := by
  cases r with
  | unit m e => exact h.2.1
  | combo i t k e => exact h.2.2.1

def r4PhysicalThird (s : Fin 39) (j : Fin 27) : Fin 593 :=
  ⟨(r4PhysicalRow s j).third, (r4PhysicalRow s j).third_lt (r4PhysicalRow_valid s j)⟩

#print axioms r4PhysicalChecks
#print axioms r4PhysicalThird
end
end RectangularH3.SmallWide.Split175

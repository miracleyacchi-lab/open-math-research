import SplitR5Recognize176

namespace RectangularH3.SmallWide.Split176
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split168
noncomputable section

inductive R5Desc where
  | unit (middle third : ℕ)
  | combo (owner offset frame third : ℕ)
  deriving Inhabited
def r5PhysicalRows (s : Fin 39) : List R5Desc :=
  match s.val with
  | 0 => [.unit 0 0,.unit 1 1,.unit 2 2,.unit 3 3,.unit 4 4,.unit 5 5,.unit 6 6,.unit 7 7,.unit 8 8,.unit 9 9,.unit 10 10,.unit 118 118,.unit 119 118,.unit 120 118,.unit 121 118,.unit 122 118,.unit 123 118,.unit 124 118,.unit 125 118,.unit 126 118,.unit 127 118,.unit 128 118,.unit 129 118,.unit 130 118,.unit 131 118,.unit 97 97]
  | 1 => [.unit 11 11,.unit 12 12,.unit 13 13,.unit 14 14,.unit 15 15,.unit 16 16,.unit 17 17,.unit 18 18,.unit 19 19,.unit 20 20,.unit 21 21,.unit 119 119,.unit 118 119,.unit 120 119,.unit 121 119,.unit 122 119,.unit 123 119,.unit 124 119,.unit 125 119,.unit 126 119,.unit 127 119,.unit 128 119,.unit 129 119,.unit 130 119,.unit 131 119,.unit 98 98]
  | 2 => [.unit 22 22,.unit 23 23,.unit 24 24,.unit 25 25,.unit 26 26,.unit 27 27,.unit 28 28,.unit 29 29,.unit 30 30,.unit 31 31,.unit 32 32,.unit 120 120,.unit 118 120,.unit 119 120,.unit 121 120,.unit 122 120,.unit 123 120,.unit 124 120,.unit 125 120,.unit 126 120,.unit 127 120,.unit 128 120,.unit 129 120,.unit 130 120,.unit 131 120,.unit 99 99]
  | 3 => [.unit 33 33,.unit 34 34,.unit 35 35,.unit 36 36,.unit 37 37,.unit 38 38,.unit 39 39,.unit 40 40,.unit 41 41,.unit 42 42,.unit 43 43,.unit 121 121,.unit 118 121,.unit 119 121,.unit 120 121,.unit 122 121,.unit 123 121,.unit 124 121,.unit 125 121,.unit 126 121,.unit 127 121,.unit 128 121,.unit 129 121,.unit 130 121,.unit 131 121,.unit 100 100]
  | 4 => [.unit 44 44,.unit 45 45,.unit 46 46,.unit 47 47,.unit 48 48,.unit 49 49,.unit 50 50,.unit 51 51,.unit 52 52,.unit 53 53,.unit 54 54,.unit 122 122,.unit 118 122,.unit 119 122,.unit 120 122,.unit 121 122,.unit 123 122,.unit 124 122,.unit 125 122,.unit 126 122,.unit 127 122,.unit 128 122,.unit 129 122,.unit 130 122,.unit 131 122,.unit 101 101]
  | 5 => [.unit 55 55,.unit 56 56,.unit 57 57,.unit 58 58,.unit 59 59,.unit 60 60,.unit 61 61,.unit 62 62,.unit 63 63,.unit 64 64,.unit 65 65,.unit 123 123,.unit 118 123,.unit 119 123,.unit 120 123,.unit 121 123,.unit 122 123,.unit 124 123,.unit 125 123,.unit 126 123,.unit 127 123,.unit 128 123,.unit 129 123,.unit 130 123,.unit 131 123,.unit 102 102]
  | 6 => [.unit 66 66,.unit 67 67,.unit 68 68,.unit 69 69,.unit 70 70,.unit 71 71,.unit 72 72,.unit 73 73,.unit 74 74,.unit 75 75,.unit 76 76,.unit 124 124,.unit 118 124,.unit 119 124,.unit 120 124,.unit 121 124,.unit 122 124,.unit 123 124,.unit 125 124,.unit 126 124,.unit 127 124,.unit 128 124,.unit 129 124,.unit 130 124,.unit 131 124,.unit 103 103]
  | 7 => [.unit 77 77,.unit 78 78,.unit 237 237,.unit 238 238,.unit 239 239,.unit 240 240,.unit 241 241,.unit 242 242,.unit 243 243,.unit 244 244,.unit 245 245,.unit 132 132,.combo 3 0 0 132,.combo 3 0 1 132,.combo 3 0 2 132,.combo 3 0 3 132,.combo 3 0 4 132,.combo 3 0 5 132,.combo 3 0 6 132,.combo 3 0 7 132,.combo 3 0 8 132,.combo 3 0 9 132,.combo 3 0 10 132,.combo 3 0 11 132,.combo 3 0 12 132,.unit 104 104]
  | 8 => [.unit 246 246,.unit 247 247,.unit 248 248,.unit 249 249,.unit 250 250,.unit 251 251,.unit 252 252,.unit 253 253,.unit 254 254,.unit 255 255,.unit 256 256,.unit 133 133,.unit 132 133,.combo 3 1 1 133,.combo 3 1 2 133,.combo 3 1 3 133,.combo 3 1 4 133,.combo 3 1 5 133,.combo 3 1 6 133,.combo 3 1 7 133,.combo 3 1 8 133,.combo 3 1 9 133,.combo 3 1 10 133,.combo 3 1 11 133,.combo 3 1 12 133,.unit 105 105]
  | 9 => [.unit 257 257,.unit 258 258,.unit 259 259,.unit 260 260,.unit 261 261,.unit 262 262,.unit 263 263,.unit 264 264,.unit 265 265,.unit 266 266,.unit 267 267,.unit 134 134,.unit 132 134,.unit 133 134,.combo 3 2 2 134,.combo 3 2 3 134,.combo 3 2 4 134,.combo 3 2 5 134,.combo 3 2 6 134,.combo 3 2 7 134,.combo 3 2 8 134,.combo 3 2 9 134,.combo 3 2 10 134,.combo 3 2 11 134,.combo 3 2 12 134,.unit 106 106]
  | 10 => [.unit 268 268,.unit 269 269,.unit 270 270,.unit 271 271,.unit 272 272,.unit 273 273,.unit 274 274,.unit 275 275,.unit 276 276,.unit 277 277,.unit 278 278,.unit 135 135,.unit 132 135,.unit 133 135,.unit 134 135,.combo 3 3 3 135,.combo 3 3 4 135,.combo 3 3 5 135,.combo 3 3 6 135,.combo 3 3 7 135,.combo 3 3 8 135,.combo 3 3 9 135,.combo 3 3 10 135,.combo 3 3 11 135,.combo 3 3 12 135,.unit 107 107]
  | 11 => [.unit 279 279,.unit 280 280,.unit 281 281,.unit 282 282,.unit 283 283,.unit 284 284,.unit 285 285,.unit 286 286,.unit 287 287,.unit 288 288,.unit 289 289,.unit 136 136,.unit 132 136,.unit 133 136,.unit 134 136,.unit 135 136,.combo 3 4 4 136,.combo 3 4 5 136,.combo 3 4 6 136,.combo 3 4 7 136,.combo 3 4 8 136,.combo 3 4 9 136,.combo 3 4 10 136,.combo 3 4 11 136,.combo 3 4 12 136,.unit 108 108]
  | 12 => [.unit 290 290,.unit 291 291,.unit 292 292,.unit 293 293,.unit 294 294,.unit 295 295,.unit 296 296,.unit 297 297,.unit 298 298,.unit 299 299,.unit 300 300,.unit 137 137,.unit 132 137,.unit 133 137,.unit 134 137,.unit 135 137,.unit 136 137,.combo 3 5 5 137,.combo 3 5 6 137,.combo 3 5 7 137,.combo 3 5 8 137,.combo 3 5 9 137,.combo 3 5 10 137,.combo 3 5 11 137,.combo 3 5 12 137,.unit 109 109]
  | 13 => [.unit 301 301,.unit 302 302,.unit 303 303,.unit 304 304,.unit 305 305,.unit 306 306,.unit 307 307,.unit 308 308,.unit 309 309,.unit 310 310,.unit 311 311,.unit 138 138,.unit 132 138,.unit 133 138,.unit 134 138,.unit 135 138,.unit 136 138,.unit 137 138,.combo 3 6 6 138,.combo 3 6 7 138,.combo 3 6 8 138,.combo 3 6 9 138,.combo 3 6 10 138,.combo 3 6 11 138,.combo 3 6 12 138,.unit 110 110]
  | 14 => [.unit 312 312,.unit 313 313,.unit 314 314,.unit 315 315,.unit 316 316,.unit 317 317,.unit 318 318,.unit 319 319,.unit 320 320,.unit 321 321,.unit 322 322,.unit 323 323,.unit 324 324,.unit 325 325,.unit 142 142,.unit 132 142,.unit 133 142,.unit 134 142,.unit 135 142,.unit 136 142,.unit 137 142,.unit 138 142,.combo 3 10 10 142,.combo 3 10 11 142,.combo 3 10 12 142,.unit 96 96]
  | 15 => [.unit 326 326,.unit 327 327,.unit 328 328,.unit 329 329,.unit 330 330,.unit 331 331,.unit 332 332,.unit 333 333,.unit 334 334,.unit 335 335,.unit 336 336,.unit 337 337,.unit 338 338,.unit 339 339,.unit 340 340,.unit 341 341,.unit 143 143,.unit 132 143,.unit 133 143,.unit 134 143,.unit 135 143,.unit 136 143,.unit 137 143,.unit 138 143,.unit 142 143,.unit 95 95]
  | 16 => [.unit 342 342,.unit 343 343,.unit 344 344,.unit 125 125,.unit 118 125,.unit 119 125,.unit 120 125,.unit 121 125,.unit 122 125,.unit 123 125,.unit 124 125,.unit 85 85,.unit 157 157,.unit 144 157,.unit 145 157,.unit 146 157,.unit 147 157,.unit 148 157,.unit 149 157,.unit 150 157,.unit 151 157,.unit 152 157,.unit 153 157,.unit 154 157,.unit 155 157,.unit 156 157]
  | 17 => [.unit 345 345,.unit 346 346,.unit 347 347,.unit 348 348,.unit 349 349,.unit 350 350,.unit 351 351,.unit 352 352,.unit 353 353,.unit 354 354,.unit 355 355,.unit 356 356,.unit 357 357,.unit 358 358,.unit 359 359,.unit 360 360,.unit 361 361,.unit 126 126,.unit 118 126,.unit 119 126,.unit 120 126,.unit 121 126,.unit 122 126,.unit 123 126,.unit 124 126,.unit 86 86]
  | 18 => [.unit 362 362,.unit 363 363,.unit 364 364,.unit 365 365,.unit 366 366,.unit 367 367,.unit 368 368,.unit 369 369,.unit 370 370,.unit 371 371,.unit 372 372,.unit 373 373,.unit 374 374,.unit 375 375,.unit 376 376,.unit 377 377,.unit 378 378,.unit 127 127,.unit 118 127,.unit 119 127,.unit 120 127,.unit 121 127,.unit 122 127,.unit 123 127,.unit 124 127,.unit 87 87]
  | 19 => [.unit 379 379,.unit 380 380,.unit 381 381,.unit 382 382,.unit 383 383,.unit 384 384,.unit 385 385,.unit 386 386,.unit 387 387,.unit 388 388,.unit 389 389,.unit 390 390,.unit 391 391,.unit 392 392,.unit 393 393,.unit 394 394,.unit 395 395,.unit 128 128,.unit 118 128,.unit 119 128,.unit 120 128,.unit 121 128,.unit 122 128,.unit 123 128,.unit 124 128,.unit 88 88]
  | 20 => [.unit 396 396,.unit 397 397,.unit 398 398,.unit 399 399,.unit 400 400,.unit 401 401,.unit 402 402,.unit 403 403,.unit 404 404,.unit 405 405,.unit 406 406,.unit 407 407,.unit 408 408,.unit 409 409,.unit 410 410,.unit 411 411,.unit 412 412,.unit 129 129,.unit 118 129,.unit 119 129,.unit 120 129,.unit 121 129,.unit 122 129,.unit 123 129,.unit 124 129,.unit 89 89]
  | 21 => [.unit 413 413,.unit 414 414,.unit 415 415,.unit 416 416,.unit 417 417,.unit 418 418,.unit 419 419,.unit 420 420,.unit 421 421,.unit 422 422,.unit 423 423,.unit 424 424,.unit 425 425,.unit 426 426,.unit 427 427,.unit 428 428,.unit 429 429,.unit 130 130,.unit 118 130,.unit 119 130,.unit 120 130,.unit 121 130,.unit 122 130,.unit 123 130,.unit 124 130,.unit 90 90]
  | 22 => [.unit 430 430,.unit 431 431,.unit 432 432,.unit 433 433,.unit 434 434,.unit 435 435,.unit 436 436,.unit 437 437,.unit 438 438,.unit 439 439,.unit 440 440,.unit 441 441,.unit 442 442,.unit 443 443,.unit 444 444,.unit 445 445,.unit 446 446,.unit 131 131,.unit 118 131,.unit 119 131,.unit 120 131,.unit 121 131,.unit 122 131,.unit 123 131,.unit 124 131,.unit 91 91]
  | 23 => [.unit 447 447,.unit 448 448,.unit 449 449,.unit 450 450,.unit 451 451,.unit 452 452,.unit 453 453,.unit 454 454,.unit 455 455,.unit 456 456,.unit 457 457,.unit 458 458,.unit 459 459,.unit 460 460,.unit 461 461,.unit 462 462,.unit 463 463,.unit 139 139,.unit 132 139,.unit 133 139,.unit 134 139,.unit 135 139,.unit 136 139,.unit 137 139,.unit 138 139,.unit 92 92]
  | 24 => [.unit 464 464,.unit 465 465,.unit 466 466,.unit 467 467,.unit 468 468,.unit 469 469,.unit 470 470,.unit 471 471,.unit 472 472,.unit 473 473,.unit 474 474,.unit 475 475,.unit 476 476,.unit 477 477,.unit 478 478,.unit 479 479,.unit 480 480,.unit 140 140,.unit 132 140,.unit 133 140,.unit 134 140,.unit 135 140,.unit 136 140,.unit 137 140,.unit 138 140,.unit 93 93]
  | 25 => [.unit 481 481,.unit 482 482,.unit 483 483,.unit 484 484,.unit 485 485,.unit 486 486,.unit 487 487,.unit 488 488,.unit 489 489,.unit 490 490,.unit 491 491,.unit 492 492,.unit 493 493,.unit 494 494,.unit 495 495,.unit 496 496,.unit 497 497,.unit 141 141,.unit 132 141,.unit 133 141,.unit 134 141,.unit 135 141,.unit 136 141,.unit 137 141,.unit 138 141,.unit 94 94]
  | 26 => [.unit 498 498,.unit 499 499,.unit 500 500,.unit 501 501,.unit 111 111,.combo 2 6 6 111,.combo 2 6 7 111,.combo 2 6 8 111,.combo 2 6 9 111,.combo 2 6 10 111,.combo 2 6 11 111,.combo 2 6 12 111,.unit 151 151,.unit 144 151,.unit 145 151,.unit 146 151,.unit 147 151,.unit 148 151,.unit 149 151,.unit 150 151,.unit 152 151,.unit 153 151,.unit 154 151,.unit 155 151,.unit 156 151,.unit 157 151]
  | 27 => [.unit 502 502,.unit 503 503,.unit 504 504,.unit 505 505,.unit 112 112,.unit 111 112,.combo 2 7 7 112,.combo 2 7 8 112,.combo 2 7 9 112,.combo 2 7 10 112,.combo 2 7 11 112,.combo 2 7 12 112,.unit 152 152,.unit 144 152,.unit 145 152,.unit 146 152,.unit 147 152,.unit 148 152,.unit 149 152,.unit 150 152,.unit 151 152,.unit 153 152,.unit 154 152,.unit 155 152,.unit 156 152,.unit 157 152]
  | 28 => [.unit 506 506,.unit 507 507,.unit 508 508,.unit 509 509,.unit 113 113,.unit 111 113,.unit 112 113,.combo 2 8 8 113,.combo 2 8 9 113,.combo 2 8 10 113,.combo 2 8 11 113,.combo 2 8 12 113,.unit 153 153,.unit 144 153,.unit 145 153,.unit 146 153,.unit 147 153,.unit 148 153,.unit 149 153,.unit 150 153,.unit 151 153,.unit 152 153,.unit 154 153,.unit 155 153,.unit 156 153,.unit 157 153]
  | 29 => [.unit 510 510,.unit 511 511,.unit 512 512,.unit 513 513,.unit 114 114,.unit 111 114,.unit 112 114,.unit 113 114,.combo 2 9 9 114,.combo 2 9 10 114,.combo 2 9 11 114,.combo 2 9 12 114,.unit 154 154,.unit 144 154,.unit 145 154,.unit 146 154,.unit 147 154,.unit 148 154,.unit 149 154,.unit 150 154,.unit 151 154,.unit 152 154,.unit 153 154,.unit 155 154,.unit 156 154,.unit 157 154]
  | 30 => [.unit 514 514,.unit 515 515,.unit 516 516,.unit 517 517,.unit 115 115,.unit 111 115,.unit 112 115,.unit 113 115,.unit 114 115,.combo 2 10 10 115,.combo 2 10 11 115,.combo 2 10 12 115,.unit 155 155,.unit 144 155,.unit 145 155,.unit 146 155,.unit 147 155,.unit 148 155,.unit 149 155,.unit 150 155,.unit 151 155,.unit 152 155,.unit 153 155,.unit 154 155,.unit 156 155,.unit 157 155]
  | 31 => [.unit 518 518,.unit 519 519,.unit 520 520,.unit 521 521,.unit 116 116,.unit 111 116,.unit 112 116,.unit 113 116,.unit 114 116,.unit 115 116,.combo 2 11 11 116,.combo 2 11 12 116,.unit 156 156,.unit 144 156,.unit 145 156,.unit 146 156,.unit 147 156,.unit 148 156,.unit 149 156,.unit 150 156,.unit 151 156,.unit 152 156,.unit 153 156,.unit 154 156,.unit 155 156,.unit 157 156]
  | 32 => [.unit 522 522,.unit 523 523,.unit 524 524,.unit 525 525,.unit 526 526,.unit 117 117,.unit 111 117,.unit 112 117,.unit 113 117,.unit 114 117,.unit 115 117,.unit 116 117,.unit 150 150,.unit 144 150,.unit 145 150,.unit 146 150,.unit 147 150,.unit 148 150,.unit 149 150,.unit 151 150,.unit 152 150,.unit 153 150,.unit 154 150,.unit 155 150,.unit 156 150,.unit 157 150]
  | 33 => [.unit 527 527,.unit 528 528,.unit 529 529,.unit 530 530,.unit 531 531,.unit 532 532,.unit 533 533,.unit 534 534,.unit 535 535,.unit 536 536,.unit 537 537,.unit 79 79,.unit 144 144,.unit 145 144,.unit 146 144,.unit 147 144,.unit 148 144,.unit 149 144,.unit 150 144,.unit 151 144,.unit 152 144,.unit 153 144,.unit 154 144,.unit 155 144,.unit 156 144,.unit 157 144]
  | 34 => [.unit 538 538,.unit 539 539,.unit 540 540,.unit 541 541,.unit 542 542,.unit 543 543,.unit 544 544,.unit 545 545,.unit 546 546,.unit 547 547,.unit 548 548,.unit 80 80,.unit 145 145,.unit 144 145,.unit 146 145,.unit 147 145,.unit 148 145,.unit 149 145,.unit 150 145,.unit 151 145,.unit 152 145,.unit 153 145,.unit 154 145,.unit 155 145,.unit 156 145,.unit 157 145]
  | 35 => [.unit 549 549,.unit 550 550,.unit 551 551,.unit 552 552,.unit 553 553,.unit 554 554,.unit 555 555,.unit 556 556,.unit 557 557,.unit 558 558,.unit 559 559,.unit 81 81,.unit 146 146,.unit 144 146,.unit 145 146,.unit 147 146,.unit 148 146,.unit 149 146,.unit 150 146,.unit 151 146,.unit 152 146,.unit 153 146,.unit 154 146,.unit 155 146,.unit 156 146,.unit 157 146]
  | 36 => [.unit 560 560,.unit 561 561,.unit 562 562,.unit 563 563,.unit 564 564,.unit 565 565,.unit 566 566,.unit 567 567,.unit 568 568,.unit 569 569,.unit 570 570,.unit 82 82,.unit 147 147,.unit 144 147,.unit 145 147,.unit 146 147,.unit 148 147,.unit 149 147,.unit 150 147,.unit 151 147,.unit 152 147,.unit 153 147,.unit 154 147,.unit 155 147,.unit 156 147,.unit 157 147]
  | 37 => [.unit 571 571,.unit 572 572,.unit 573 573,.unit 574 574,.unit 575 575,.unit 576 576,.unit 577 577,.unit 578 578,.unit 579 579,.unit 580 580,.unit 581 581,.unit 83 83,.unit 148 148,.unit 144 148,.unit 145 148,.unit 146 148,.unit 147 148,.unit 149 148,.unit 150 148,.unit 151 148,.unit 152 148,.unit 153 148,.unit 154 148,.unit 155 148,.unit 156 148,.unit 157 148]
  | 38 => [.unit 582 582,.unit 583 583,.unit 584 584,.unit 585 585,.unit 586 586,.unit 587 587,.unit 588 588,.unit 589 589,.unit 590 590,.unit 591 591,.unit 592 592,.unit 84 84,.unit 149 149,.unit 144 149,.unit 145 149,.unit 146 149,.unit 147 149,.unit 148 149,.unit 150 149,.unit 151 149,.unit 152 149,.unit 153 149,.unit 154 149,.unit 155 149,.unit 156 149,.unit 157 149]
  | _ => []

def R5Desc.third : R5Desc → ℕ
  | .unit _ e | .combo _ _ _ e => e

def R5Desc.valid : R5Desc → Prop
  | .unit m e => m<593 ∧ e<593 ∧ r5UnitRule m e
  | .combo i t k e => t≤k ∧ k<13 ∧ e<593 ∧
      ((i=2 ∧ e=105+t ∧ (270582939648 : ℕ).testBit (26+t)=true) ∨
       (i=3 ∧ t<12 ∧ e=132+t ∧ (48242560 : ℕ).testBit (14+t)=false))

instance (r : R5Desc) : Decidable r.valid := by cases r <;> unfold R5Desc.valid <;> infer_instance

set_option maxHeartbeats 4000000 in
theorem r5PhysicalChecks (s : Fin 39) :
    (r5PhysicalRows s).length=26 ∧ (r5PhysicalRows s).all (fun r => decide r.valid)=true := by
  fin_cases s <;> decide +kernel

def r5PhysicalRow (s : Fin 39) (j : Fin 26) : R5Desc :=
  (r5PhysicalRows s)[j.val]'(Nat.lt_of_lt_of_eq j.isLt (r5PhysicalChecks s).1.symm)

theorem r5PhysicalRow_valid (s : Fin 39) (j : Fin 26) :
    (r5PhysicalRow s j).valid :=
  of_decide_eq_true (List.all_eq_true.mp (r5PhysicalChecks s).2 _
    (List.getElem_mem (Nat.lt_of_lt_of_eq j.isLt (r5PhysicalChecks s).1.symm)))

theorem R5Desc.third_lt (r : R5Desc) (h : r.valid) : r.third<593 := by
  cases r with
  | unit m e => exact h.2.1
  | combo i t k e => exact h.2.2.1

def r5PhysicalThird (s : Fin 39) (j : Fin 26) : Fin 593 :=
  ⟨(r5PhysicalRow s j).third, (r5PhysicalRow s j).third_lt (r5PhysicalRow_valid s j)⟩

#print axioms r5PhysicalChecks
#print axioms r5PhysicalThird
end
end RectangularH3.SmallWide.Split176

import SplitR6Recognize177

namespace RectangularH3.SmallWide.Split177
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split168
noncomputable section

inductive R6Desc where
  | unit (middle third : ℕ)
  | combo (owner offset frame third : ℕ)
  deriving Inhabited
def r6PhysicalRows (s : Fin 39) : List R6Desc :=
  match s.val with
  | 0 => [.unit 0 0,.unit 1 1,.unit 2 2,.unit 3 3,.unit 4 4,.unit 5 5,.unit 158 158,.unit 159 158,.unit 160 158,.unit 161 158,.unit 162 158,.unit 163 158,.unit 164 158,.unit 165 158,.unit 166 158,.unit 167 158,.unit 168 158,.unit 169 158,.unit 170 158,.unit 171 158,.unit 131 131,.unit 125 131,.unit 126 131,.unit 127 131,.unit 128 131,.unit 129 131,.unit 130 131]
  | 1 => [.unit 6 6,.unit 7 7,.unit 8 8,.unit 9 9,.unit 10 10,.unit 11 11,.unit 159 159,.unit 158 159,.unit 160 159,.unit 161 159,.unit 162 159,.unit 163 159,.unit 164 159,.unit 165 159,.unit 166 159,.unit 167 159,.unit 168 159,.unit 169 159,.unit 170 159,.unit 171 159,.unit 139 139,.combo 3 7 7 139,.combo 3 7 8 139,.combo 3 7 9 139,.combo 3 7 10 139,.combo 3 7 11 139,.combo 3 7 12 139]
  | 2 => [.unit 12 12,.unit 13 13,.unit 14 14,.unit 15 15,.unit 16 16,.unit 17 17,.unit 160 160,.unit 158 160,.unit 159 160,.unit 161 160,.unit 162 160,.unit 163 160,.unit 164 160,.unit 165 160,.unit 166 160,.unit 167 160,.unit 168 160,.unit 169 160,.unit 170 160,.unit 171 160,.unit 140 140,.unit 139 140,.combo 3 8 8 140,.combo 3 8 9 140,.combo 3 8 10 140,.combo 3 8 11 140,.combo 3 8 12 140]
  | 3 => [.unit 18 18,.unit 19 19,.unit 20 20,.unit 21 21,.unit 22 22,.unit 23 23,.unit 161 161,.unit 158 161,.unit 159 161,.unit 160 161,.unit 162 161,.unit 163 161,.unit 164 161,.unit 165 161,.unit 166 161,.unit 167 161,.unit 168 161,.unit 169 161,.unit 170 161,.unit 171 161,.unit 141 141,.unit 139 141,.unit 140 141,.combo 3 9 9 141,.combo 3 9 10 141,.combo 3 9 11 141,.combo 3 9 12 141]
  | 4 => [.unit 24 24,.unit 25 25,.unit 26 26,.unit 27 27,.unit 28 28,.unit 29 29,.unit 30 30,.unit 162 162,.unit 158 162,.unit 159 162,.unit 160 162,.unit 161 162,.unit 163 162,.unit 164 162,.unit 165 162,.unit 166 162,.unit 167 162,.unit 168 162,.unit 169 162,.unit 170 162,.unit 171 162,.unit 143 143,.unit 139 143,.unit 140 143,.unit 141 143,.combo 3 11 11 143,.combo 3 11 12 143]
  | 5 => [.unit 31 31,.unit 32 32,.unit 33 33,.unit 34 34,.unit 35 35,.unit 36 36,.unit 37 37,.unit 38 38,.unit 39 39,.unit 163 163,.unit 158 163,.unit 159 163,.unit 160 163,.unit 161 163,.unit 162 163,.unit 164 163,.unit 165 163,.unit 166 163,.unit 167 163,.unit 168 163,.unit 169 163,.unit 170 163,.unit 171 163,.unit 142 142,.unit 139 142,.unit 140 142,.unit 141 142]
  | 6 => [.unit 40 40,.unit 41 41,.unit 42 42,.unit 43 43,.unit 44 44,.unit 45 45,.unit 46 46,.unit 47 47,.unit 48 48,.unit 49 49,.unit 50 50,.unit 51 51,.unit 164 164,.unit 158 164,.unit 159 164,.unit 160 164,.unit 161 164,.unit 162 164,.unit 163 164,.unit 165 164,.unit 166 164,.unit 167 164,.unit 168 164,.unit 169 164,.unit 170 164,.unit 171 164,.unit 118 118]
  | 7 => [.unit 52 52,.unit 53 53,.unit 54 54,.unit 55 55,.unit 56 56,.unit 57 57,.unit 58 58,.unit 59 59,.unit 60 60,.unit 61 61,.unit 62 62,.unit 63 63,.unit 165 165,.unit 158 165,.unit 159 165,.unit 160 165,.unit 161 165,.unit 162 165,.unit 163 165,.unit 164 165,.unit 166 165,.unit 167 165,.unit 168 165,.unit 169 165,.unit 170 165,.unit 171 165,.unit 119 119]
  | 8 => [.unit 64 64,.unit 65 65,.unit 66 66,.unit 67 67,.unit 68 68,.unit 69 69,.unit 70 70,.unit 71 71,.unit 72 72,.unit 73 73,.unit 74 74,.unit 75 75,.unit 166 166,.unit 158 166,.unit 159 166,.unit 160 166,.unit 161 166,.unit 162 166,.unit 163 166,.unit 164 166,.unit 165 166,.unit 167 166,.unit 168 166,.unit 169 166,.unit 170 166,.unit 171 166,.unit 120 120]
  | 9 => [.unit 76 76,.unit 77 77,.unit 78 78,.unit 79 79,.unit 80 80,.unit 81 81,.unit 82 82,.unit 83 83,.unit 84 84,.unit 85 85,.unit 86 86,.unit 87 87,.unit 167 167,.unit 158 167,.unit 159 167,.unit 160 167,.unit 161 167,.unit 162 167,.unit 163 167,.unit 164 167,.unit 165 167,.unit 166 167,.unit 168 167,.unit 169 167,.unit 170 167,.unit 171 167,.unit 121 121]
  | 10 => [.unit 88 88,.unit 89 89,.unit 90 90,.unit 91 91,.unit 92 92,.unit 93 93,.unit 94 94,.unit 95 95,.unit 96 96,.unit 97 97,.unit 98 98,.unit 99 99,.unit 168 168,.unit 158 168,.unit 159 168,.unit 160 168,.unit 161 168,.unit 162 168,.unit 163 168,.unit 164 168,.unit 165 168,.unit 166 168,.unit 167 168,.unit 169 168,.unit 170 168,.unit 171 168,.unit 122 122]
  | 11 => [.unit 100 100,.unit 101 101,.unit 102 102,.unit 103 103,.unit 104 104,.unit 105 105,.unit 106 106,.unit 107 107,.unit 108 108,.unit 109 109,.unit 110 110,.unit 111 111,.unit 169 169,.unit 158 169,.unit 159 169,.unit 160 169,.unit 161 169,.unit 162 169,.unit 163 169,.unit 164 169,.unit 165 169,.unit 166 169,.unit 167 169,.unit 168 169,.unit 170 169,.unit 171 169,.unit 123 123]
  | 12 => [.unit 112 112,.unit 113 113,.unit 114 114,.unit 115 115,.unit 116 116,.unit 117 117,.unit 144 144,.unit 145 145,.unit 146 146,.unit 147 147,.unit 148 148,.unit 149 149,.unit 170 170,.unit 158 170,.unit 159 170,.unit 160 170,.unit 161 170,.unit 162 170,.unit 163 170,.unit 164 170,.unit 165 170,.unit 166 170,.unit 167 170,.unit 168 170,.unit 169 170,.unit 171 170,.unit 124 124]
  | 13 => [.unit 150 150,.unit 151 151,.unit 152 152,.unit 153 153,.unit 154 154,.unit 155 155,.unit 156 156,.unit 157 157,.unit 276 276,.unit 277 277,.unit 278 278,.unit 279 279,.unit 171 171,.unit 158 171,.unit 159 171,.unit 160 171,.unit 161 171,.unit 162 171,.unit 163 171,.unit 164 171,.unit 165 171,.unit 166 171,.unit 167 171,.unit 168 171,.unit 169 171,.unit 170 171,.unit 132 132]
  | 14 => [.unit 280 280,.unit 281 281,.unit 282 282,.unit 283 283,.unit 284 284,.unit 285 285,.unit 286 286,.unit 287 287,.unit 288 288,.unit 289 289,.unit 290 290,.unit 291 291,.unit 172 172,.unit 158 172,.unit 159 172,.unit 160 172,.unit 161 172,.unit 162 172,.unit 163 172,.unit 164 172,.unit 165 172,.unit 166 172,.unit 167 172,.unit 168 172,.unit 169 172,.unit 170 172,.unit 133 133]
  | 15 => [.unit 292 292,.unit 293 293,.unit 294 294,.unit 295 295,.unit 296 296,.unit 297 297,.unit 298 298,.unit 299 299,.unit 300 300,.unit 301 301,.unit 302 302,.unit 303 303,.unit 173 173,.unit 158 173,.unit 159 173,.unit 160 173,.unit 161 173,.unit 162 173,.unit 163 173,.unit 164 173,.unit 165 173,.unit 166 173,.unit 167 173,.unit 168 173,.unit 169 173,.unit 170 173,.unit 134 134]
  | 16 => [.unit 304 304,.unit 305 305,.unit 306 306,.unit 307 307,.unit 308 308,.unit 309 309,.unit 310 310,.unit 311 311,.unit 312 312,.unit 313 313,.unit 314 314,.unit 315 315,.unit 174 174,.unit 158 174,.unit 159 174,.unit 160 174,.unit 161 174,.unit 162 174,.unit 163 174,.unit 164 174,.unit 165 174,.unit 166 174,.unit 167 174,.unit 168 174,.unit 169 174,.unit 170 174,.unit 135 135]
  | 17 => [.unit 316 316,.unit 317 317,.unit 318 318,.unit 319 319,.unit 320 320,.unit 321 321,.unit 322 322,.unit 323 323,.unit 324 324,.unit 325 325,.unit 326 326,.unit 327 327,.unit 175 175,.unit 158 175,.unit 159 175,.unit 160 175,.unit 161 175,.unit 162 175,.unit 163 175,.unit 164 175,.unit 165 175,.unit 166 175,.unit 167 175,.unit 168 175,.unit 169 175,.unit 170 175,.unit 136 136]
  | 18 => [.unit 328 328,.unit 329 329,.unit 330 330,.unit 331 331,.unit 332 332,.unit 333 333,.unit 334 334,.unit 335 335,.unit 336 336,.unit 337 337,.unit 338 338,.unit 339 339,.unit 176 176,.unit 158 176,.unit 159 176,.unit 160 176,.unit 161 176,.unit 162 176,.unit 163 176,.unit 164 176,.unit 165 176,.unit 166 176,.unit 167 176,.unit 168 176,.unit 169 176,.unit 170 176,.unit 137 137]
  | 19 => [.unit 340 340,.unit 341 341,.unit 342 342,.unit 343 343,.unit 344 344,.unit 345 345,.unit 346 346,.unit 347 347,.unit 348 348,.unit 349 349,.unit 350 350,.unit 351 351,.unit 177 177,.unit 158 177,.unit 159 177,.unit 160 177,.unit 161 177,.unit 162 177,.unit 163 177,.unit 164 177,.unit 165 177,.unit 166 177,.unit 167 177,.unit 168 177,.unit 169 177,.unit 170 177,.unit 138 138]
  | 20 => [.unit 352 352,.unit 353 353,.unit 354 354,.unit 355 355,.unit 356 356,.unit 357 357,.unit 358 358,.unit 359 359,.unit 360 360,.unit 361 361,.unit 362 362,.unit 363 363,.unit 364 364,.unit 178 178,.unit 158 178,.unit 159 178,.unit 160 178,.unit 161 178,.unit 162 178,.unit 163 178,.unit 164 178,.unit 165 178,.unit 166 178,.unit 167 178,.unit 168 178,.unit 169 178,.unit 170 178]
  | 21 => [.unit 365 365,.unit 366 366,.unit 367 367,.unit 368 368,.unit 369 369,.unit 370 370,.unit 371 371,.unit 372 372,.unit 373 373,.unit 374 374,.unit 375 375,.unit 376 376,.unit 377 377,.unit 179 179,.unit 158 179,.unit 159 179,.unit 160 179,.unit 161 179,.unit 162 179,.unit 163 179,.unit 164 179,.unit 165 179,.unit 166 179,.unit 167 179,.unit 168 179,.unit 169 179,.unit 170 179]
  | 22 => [.unit 378 378,.unit 379 379,.unit 380 380,.unit 381 381,.unit 382 382,.unit 383 383,.unit 384 384,.unit 385 385,.unit 386 386,.unit 387 387,.unit 388 388,.unit 389 389,.unit 390 390,.unit 180 180,.unit 158 180,.unit 159 180,.unit 160 180,.unit 161 180,.unit 162 180,.unit 163 180,.unit 164 180,.unit 165 180,.unit 166 180,.unit 167 180,.unit 168 180,.unit 169 180,.unit 170 180]
  | 23 => [.unit 391 391,.unit 392 392,.unit 393 393,.unit 394 394,.unit 395 395,.unit 396 396,.unit 397 397,.unit 398 398,.unit 399 399,.unit 400 400,.unit 401 401,.unit 402 402,.unit 403 403,.unit 181 181,.unit 158 181,.unit 159 181,.unit 160 181,.unit 161 181,.unit 162 181,.unit 163 181,.unit 164 181,.unit 165 181,.unit 166 181,.unit 167 181,.unit 168 181,.unit 169 181,.unit 170 181]
  | 24 => [.unit 404 404,.unit 405 405,.unit 406 406,.unit 407 407,.unit 408 408,.unit 409 409,.unit 410 410,.unit 411 411,.unit 412 412,.unit 413 413,.unit 414 414,.unit 415 415,.unit 416 416,.unit 182 182,.unit 158 182,.unit 159 182,.unit 160 182,.unit 161 182,.unit 162 182,.unit 163 182,.unit 164 182,.unit 165 182,.unit 166 182,.unit 167 182,.unit 168 182,.unit 169 182,.unit 170 182]
  | 25 => [.unit 417 417,.unit 418 418,.unit 419 419,.unit 420 420,.unit 421 421,.unit 422 422,.unit 423 423,.unit 424 424,.unit 425 425,.unit 426 426,.unit 427 427,.unit 428 428,.unit 429 429,.unit 183 183,.unit 158 183,.unit 159 183,.unit 160 183,.unit 161 183,.unit 162 183,.unit 163 183,.unit 164 183,.unit 165 183,.unit 166 183,.unit 167 183,.unit 168 183,.unit 169 183,.unit 170 183]
  | 26 => [.unit 430 430,.unit 431 431,.unit 432 432,.unit 433 433,.unit 434 434,.unit 435 435,.unit 436 436,.unit 437 437,.unit 438 438,.unit 439 439,.unit 440 440,.unit 441 441,.unit 442 442,.unit 184 184,.combo 4 0 0 184,.combo 4 0 1 184,.combo 4 0 2 184,.combo 4 0 3 184,.combo 4 0 4 184,.combo 4 0 5 184,.combo 4 0 6 184,.combo 4 0 7 184,.combo 4 0 8 184,.combo 4 0 9 184,.combo 4 0 10 184,.combo 4 0 11 184,.combo 4 0 12 184]
  | 27 => [.unit 443 443,.unit 444 444,.unit 445 445,.unit 446 446,.unit 447 447,.unit 448 448,.unit 449 449,.unit 450 450,.unit 451 451,.unit 452 452,.unit 453 453,.unit 454 454,.unit 455 455,.unit 185 185,.unit 184 185,.combo 4 1 1 185,.combo 4 1 2 185,.combo 4 1 3 185,.combo 4 1 4 185,.combo 4 1 5 185,.combo 4 1 6 185,.combo 4 1 7 185,.combo 4 1 8 185,.combo 4 1 9 185,.combo 4 1 10 185,.combo 4 1 11 185,.combo 4 1 12 185]
  | 28 => [.unit 456 456,.unit 457 457,.unit 458 458,.unit 459 459,.unit 460 460,.unit 461 461,.unit 462 462,.unit 463 463,.unit 464 464,.unit 465 465,.unit 466 466,.unit 467 467,.unit 468 468,.unit 186 186,.unit 184 186,.unit 185 186,.combo 4 2 2 186,.combo 4 2 3 186,.combo 4 2 4 186,.combo 4 2 5 186,.combo 4 2 6 186,.combo 4 2 7 186,.combo 4 2 8 186,.combo 4 2 9 186,.combo 4 2 10 186,.combo 4 2 11 186,.combo 4 2 12 186]
  | 29 => [.unit 469 469,.unit 470 470,.unit 471 471,.unit 472 472,.unit 473 473,.unit 474 474,.unit 475 475,.unit 476 476,.unit 477 477,.unit 478 478,.unit 479 479,.unit 480 480,.unit 481 481,.unit 187 187,.unit 184 187,.unit 185 187,.unit 186 187,.combo 4 3 3 187,.combo 4 3 4 187,.combo 4 3 5 187,.combo 4 3 6 187,.combo 4 3 7 187,.combo 4 3 8 187,.combo 4 3 9 187,.combo 4 3 10 187,.combo 4 3 11 187,.combo 4 3 12 187]
  | 30 => [.unit 482 482,.unit 483 483,.unit 484 484,.unit 485 485,.unit 486 486,.unit 487 487,.unit 488 488,.unit 489 489,.unit 490 490,.unit 491 491,.unit 492 492,.unit 493 493,.unit 494 494,.unit 188 188,.unit 184 188,.unit 185 188,.unit 186 188,.unit 187 188,.combo 4 4 4 188,.combo 4 4 5 188,.combo 4 4 6 188,.combo 4 4 7 188,.combo 4 4 8 188,.combo 4 4 9 188,.combo 4 4 10 188,.combo 4 4 11 188,.combo 4 4 12 188]
  | 31 => [.unit 495 495,.unit 496 496,.unit 497 497,.unit 498 498,.unit 499 499,.unit 500 500,.unit 501 501,.unit 502 502,.unit 503 503,.unit 504 504,.unit 505 505,.unit 506 506,.unit 507 507,.unit 189 189,.unit 184 189,.unit 185 189,.unit 186 189,.unit 187 189,.unit 188 189,.combo 4 5 5 189,.combo 4 5 6 189,.combo 4 5 7 189,.combo 4 5 8 189,.combo 4 5 9 189,.combo 4 5 10 189,.combo 4 5 11 189,.combo 4 5 12 189]
  | 32 => [.unit 508 508,.unit 509 509,.unit 510 510,.unit 511 511,.unit 512 512,.unit 513 513,.unit 514 514,.unit 515 515,.unit 516 516,.unit 517 517,.unit 518 518,.unit 519 519,.unit 520 520,.unit 190 190,.unit 184 190,.unit 185 190,.unit 186 190,.unit 187 190,.unit 188 190,.unit 189 190,.combo 4 6 6 190,.combo 4 6 7 190,.combo 4 6 8 190,.combo 4 6 9 190,.combo 4 6 10 190,.combo 4 6 11 190,.combo 4 6 12 190]
  | 33 => [.unit 521 521,.unit 522 522,.unit 523 523,.unit 524 524,.unit 525 525,.unit 526 526,.unit 527 527,.unit 528 528,.unit 529 529,.unit 530 530,.unit 531 531,.unit 532 532,.unit 191 191,.unit 184 191,.unit 185 191,.unit 186 191,.unit 187 191,.unit 188 191,.unit 189 191,.unit 190 191,.unit 125 125,.unit 126 125,.unit 127 125,.unit 128 125,.unit 129 125,.unit 130 125,.unit 131 125]
  | 34 => [.unit 533 533,.unit 534 534,.unit 535 535,.unit 536 536,.unit 537 537,.unit 538 538,.unit 539 539,.unit 540 540,.unit 541 541,.unit 542 542,.unit 543 543,.unit 544 544,.unit 192 192,.unit 184 192,.unit 185 192,.unit 186 192,.unit 187 192,.unit 188 192,.unit 189 192,.unit 190 192,.unit 126 126,.unit 125 126,.unit 127 126,.unit 128 126,.unit 129 126,.unit 130 126,.unit 131 126]
  | 35 => [.unit 545 545,.unit 546 546,.unit 547 547,.unit 548 548,.unit 549 549,.unit 550 550,.unit 551 551,.unit 552 552,.unit 553 553,.unit 554 554,.unit 555 555,.unit 556 556,.unit 193 193,.unit 184 193,.unit 185 193,.unit 186 193,.unit 187 193,.unit 188 193,.unit 189 193,.unit 190 193,.unit 127 127,.unit 125 127,.unit 126 127,.unit 128 127,.unit 129 127,.unit 130 127,.unit 131 127]
  | 36 => [.unit 557 557,.unit 558 558,.unit 559 559,.unit 560 560,.unit 561 561,.unit 562 562,.unit 563 563,.unit 564 564,.unit 565 565,.unit 566 566,.unit 567 567,.unit 568 568,.unit 194 194,.unit 184 194,.unit 185 194,.unit 186 194,.unit 187 194,.unit 188 194,.unit 189 194,.unit 190 194,.unit 128 128,.unit 125 128,.unit 126 128,.unit 127 128,.unit 129 128,.unit 130 128,.unit 131 128]
  | 37 => [.unit 569 569,.unit 570 570,.unit 571 571,.unit 572 572,.unit 573 573,.unit 574 574,.unit 575 575,.unit 576 576,.unit 577 577,.unit 578 578,.unit 579 579,.unit 580 580,.unit 195 195,.unit 184 195,.unit 185 195,.unit 186 195,.unit 187 195,.unit 188 195,.unit 189 195,.unit 190 195,.unit 129 129,.unit 125 129,.unit 126 129,.unit 127 129,.unit 128 129,.unit 130 129,.unit 131 129]
  | 38 => [.unit 581 581,.unit 582 582,.unit 583 583,.unit 584 584,.unit 585 585,.unit 586 586,.unit 587 587,.unit 588 588,.unit 589 589,.unit 590 590,.unit 591 591,.unit 592 592,.unit 196 196,.unit 184 196,.unit 185 196,.unit 186 196,.unit 187 196,.unit 188 196,.unit 189 196,.unit 190 196,.unit 130 130,.unit 125 130,.unit 126 130,.unit 127 130,.unit 128 130,.unit 129 130,.unit 131 130]
  | _ => []

def R6Desc.third : R6Desc → ℕ
  | .unit _ e | .combo _ _ _ e => e

def R6Desc.valid : R6Desc → Prop
  | .unit m e => m<593 ∧ e<593 ∧ r6UnitRule m e
  | .combo i t k e => t≤k ∧ k<13 ∧ e<593 ∧
      ((i=3 ∧ t<12 ∧ e=132+t ∧ (48242560 : ℕ).testBit (14+t)=true) ∨
       (i=4 ∧ e=184+t ∧ (541165879296 : ℕ).testBit (26+t)=false))

instance (r : R6Desc) : Decidable r.valid := by cases r <;> unfold R6Desc.valid <;> infer_instance

set_option maxHeartbeats 4000000 in
theorem r6PhysicalChecks (s : Fin 39) :
    (r6PhysicalRows s).length=27 ∧ (r6PhysicalRows s).all (fun r => decide r.valid)=true := by
  fin_cases s <;> decide +kernel

def r6PhysicalRow (s : Fin 39) (j : Fin 27) : R6Desc :=
  (r6PhysicalRows s)[j.val]'(Nat.lt_of_lt_of_eq j.isLt (r6PhysicalChecks s).1.symm)

theorem r6PhysicalRow_valid (s : Fin 39) (j : Fin 27) :
    (r6PhysicalRow s j).valid :=
  of_decide_eq_true (List.all_eq_true.mp (r6PhysicalChecks s).2 _
    (List.getElem_mem (Nat.lt_of_lt_of_eq j.isLt (r6PhysicalChecks s).1.symm)))

theorem R6Desc.third_lt (r : R6Desc) (h : r.valid) : r.third<593 := by
  cases r with
  | unit m e => exact h.2.1
  | combo i t k e => exact h.2.2.1

def r6PhysicalThird (s : Fin 39) (j : Fin 27) : Fin 593 :=
  ⟨(r6PhysicalRow s j).third, (r6PhysicalRow s j).third_lt (r6PhysicalRow_valid s j)⟩

#print axioms r6PhysicalChecks
#print axioms r6PhysicalThird
end
end RectangularH3.SmallWide.Split177

import SplitR7Recognize178

namespace RectangularH3.SmallWide.Split178
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split168
noncomputable section

inductive R7Desc where
  | unit (middle third : ℕ)
  | combo (owner offset frame third : ℕ)
  deriving Inhabited
def r7PhysicalRows (s : Fin 39) : List R7Desc :=
  match s.val with
  | 0 => [.unit 0 0,.unit 1 1,.unit 2 2,.unit 3 3,.unit 4 4,.unit 5 5,.unit 6 6,.unit 7 7,.unit 8 8,.unit 9 9,.unit 10 10,.unit 197 197,.unit 198 197,.unit 199 197,.unit 200 197,.unit 201 197,.unit 202 197,.unit 203 197,.unit 204 197,.unit 205 197,.unit 206 197,.unit 207 197,.unit 208 197,.unit 209 197,.unit 210 197,.unit 176 176]
  | 1 => [.unit 11 11,.unit 12 12,.unit 13 13,.unit 14 14,.unit 15 15,.unit 16 16,.unit 17 17,.unit 18 18,.unit 19 19,.unit 20 20,.unit 21 21,.unit 198 198,.unit 197 198,.unit 199 198,.unit 200 198,.unit 201 198,.unit 202 198,.unit 203 198,.unit 204 198,.unit 205 198,.unit 206 198,.unit 207 198,.unit 208 198,.unit 209 198,.unit 210 198,.unit 177 177]
  | 2 => [.unit 22 22,.unit 23 23,.unit 24 24,.unit 25 25,.unit 26 26,.unit 27 27,.unit 28 28,.unit 29 29,.unit 30 30,.unit 31 31,.unit 32 32,.unit 199 199,.unit 197 199,.unit 198 199,.unit 200 199,.unit 201 199,.unit 202 199,.unit 203 199,.unit 204 199,.unit 205 199,.unit 206 199,.unit 207 199,.unit 208 199,.unit 209 199,.unit 210 199,.unit 178 178]
  | 3 => [.unit 33 33,.unit 34 34,.unit 35 35,.unit 36 36,.unit 37 37,.unit 38 38,.unit 39 39,.unit 40 40,.unit 41 41,.unit 42 42,.unit 43 43,.unit 200 200,.unit 197 200,.unit 198 200,.unit 199 200,.unit 201 200,.unit 202 200,.unit 203 200,.unit 204 200,.unit 205 200,.unit 206 200,.unit 207 200,.unit 208 200,.unit 209 200,.unit 210 200,.unit 179 179]
  | 4 => [.unit 44 44,.unit 45 45,.unit 46 46,.unit 47 47,.unit 48 48,.unit 49 49,.unit 50 50,.unit 51 51,.unit 52 52,.unit 53 53,.unit 54 54,.unit 201 201,.unit 197 201,.unit 198 201,.unit 199 201,.unit 200 201,.unit 202 201,.unit 203 201,.unit 204 201,.unit 205 201,.unit 206 201,.unit 207 201,.unit 208 201,.unit 209 201,.unit 210 201,.unit 180 180]
  | 5 => [.unit 55 55,.unit 56 56,.unit 57 57,.unit 58 58,.unit 59 59,.unit 60 60,.unit 61 61,.unit 62 62,.unit 63 63,.unit 64 64,.unit 65 65,.unit 202 202,.unit 197 202,.unit 198 202,.unit 199 202,.unit 200 202,.unit 201 202,.unit 203 202,.unit 204 202,.unit 205 202,.unit 206 202,.unit 207 202,.unit 208 202,.unit 209 202,.unit 210 202,.unit 181 181]
  | 6 => [.unit 66 66,.unit 67 67,.unit 68 68,.unit 69 69,.unit 70 70,.unit 71 71,.unit 72 72,.unit 73 73,.unit 74 74,.unit 75 75,.unit 76 76,.unit 203 203,.unit 197 203,.unit 198 203,.unit 199 203,.unit 200 203,.unit 201 203,.unit 202 203,.unit 204 203,.unit 205 203,.unit 206 203,.unit 207 203,.unit 208 203,.unit 209 203,.unit 210 203,.unit 182 182]
  | 7 => [.unit 77 77,.unit 78 78,.unit 79 79,.unit 80 80,.unit 81 81,.unit 82 82,.unit 83 83,.unit 84 84,.unit 85 85,.unit 86 86,.unit 87 87,.unit 204 204,.unit 197 204,.unit 198 204,.unit 199 204,.unit 200 204,.unit 201 204,.unit 202 204,.unit 203 204,.unit 205 204,.unit 206 204,.unit 207 204,.unit 208 204,.unit 209 204,.unit 210 204,.unit 183 183]
  | 8 => [.unit 88 88,.unit 89 89,.unit 90 90,.unit 91 91,.unit 92 92,.unit 93 93,.unit 94 94,.unit 95 95,.unit 96 96,.unit 97 97,.unit 98 98,.unit 211 211,.combo 5 0 0 211,.combo 5 0 1 211,.combo 5 0 2 211,.combo 5 0 3 211,.combo 5 0 4 211,.combo 5 0 5 211,.combo 5 0 6 211,.combo 5 0 7 211,.combo 5 0 8 211,.combo 5 0 9 211,.combo 5 0 10 211,.combo 5 0 11 211,.combo 5 0 12 211,.unit 184 184]
  | 9 => [.unit 99 99,.unit 100 100,.unit 101 101,.unit 102 102,.unit 103 103,.unit 104 104,.unit 105 105,.unit 106 106,.unit 107 107,.unit 108 108,.unit 109 109,.unit 212 212,.unit 211 212,.combo 5 1 1 212,.combo 5 1 2 212,.combo 5 1 3 212,.combo 5 1 4 212,.combo 5 1 5 212,.combo 5 1 6 212,.combo 5 1 7 212,.combo 5 1 8 212,.combo 5 1 9 212,.combo 5 1 10 212,.combo 5 1 11 212,.combo 5 1 12 212,.unit 185 185]
  | 10 => [.unit 110 110,.unit 111 111,.unit 112 112,.unit 113 113,.unit 114 114,.unit 115 115,.unit 116 116,.unit 117 117,.unit 118 118,.unit 119 119,.unit 120 120,.unit 213 213,.unit 211 213,.unit 212 213,.combo 5 2 2 213,.combo 5 2 3 213,.combo 5 2 4 213,.combo 5 2 5 213,.combo 5 2 6 213,.combo 5 2 7 213,.combo 5 2 8 213,.combo 5 2 9 213,.combo 5 2 10 213,.combo 5 2 11 213,.combo 5 2 12 213,.unit 186 186]
  | 11 => [.unit 121 121,.unit 122 122,.unit 123 123,.unit 124 124,.unit 125 125,.unit 126 126,.unit 127 127,.unit 128 128,.unit 129 129,.unit 130 130,.unit 131 131,.unit 214 214,.unit 211 214,.unit 212 214,.unit 213 214,.combo 5 3 3 214,.combo 5 3 4 214,.combo 5 3 5 214,.combo 5 3 6 214,.combo 5 3 7 214,.combo 5 3 8 214,.combo 5 3 9 214,.combo 5 3 10 214,.combo 5 3 11 214,.combo 5 3 12 214,.unit 187 187]
  | 12 => [.unit 132 132,.unit 133 133,.unit 134 134,.unit 135 135,.unit 136 136,.unit 137 137,.unit 138 138,.unit 139 139,.unit 140 140,.unit 141 141,.unit 142 142,.unit 215 215,.unit 211 215,.unit 212 215,.unit 213 215,.unit 214 215,.combo 5 4 4 215,.combo 5 4 5 215,.combo 5 4 6 215,.combo 5 4 7 215,.combo 5 4 8 215,.combo 5 4 9 215,.combo 5 4 10 215,.combo 5 4 11 215,.combo 5 4 12 215,.unit 188 188]
  | 13 => [.unit 143 143,.unit 144 144,.unit 145 145,.unit 146 146,.unit 147 147,.unit 148 148,.unit 149 149,.unit 150 150,.unit 151 151,.unit 152 152,.unit 153 153,.unit 216 216,.unit 211 216,.unit 212 216,.unit 213 216,.unit 214 216,.unit 215 216,.combo 5 5 5 216,.combo 5 5 6 216,.combo 5 5 7 216,.combo 5 5 8 216,.combo 5 5 9 216,.combo 5 5 10 216,.combo 5 5 11 216,.combo 5 5 12 216,.unit 189 189]
  | 14 => [.unit 154 154,.unit 155 155,.unit 156 156,.unit 157 157,.unit 316 316,.unit 317 317,.unit 318 318,.unit 319 319,.unit 320 320,.unit 321 321,.unit 322 322,.unit 217 217,.unit 211 217,.unit 212 217,.unit 213 217,.unit 214 217,.unit 215 217,.unit 216 217,.combo 5 6 6 217,.combo 5 6 7 217,.combo 5 6 8 217,.combo 5 6 9 217,.combo 5 6 10 217,.combo 5 6 11 217,.combo 5 6 12 217,.unit 190 190]
  | 15 => [.unit 323 323,.unit 324 324,.unit 325 325,.unit 326 326,.unit 327 327,.unit 328 328,.unit 329 329,.unit 330 330,.unit 331 331,.unit 332 332,.unit 333 333,.unit 334 334,.unit 335 335,.unit 336 336,.unit 221 221,.unit 211 221,.unit 212 221,.unit 213 221,.unit 214 221,.unit 215 221,.unit 216 221,.unit 217 221,.combo 5 10 10 221,.combo 5 10 11 221,.combo 5 10 12 221,.unit 175 175]
  | 16 => [.unit 337 337,.unit 338 338,.unit 339 339,.unit 340 340,.unit 341 341,.unit 342 342,.unit 343 343,.unit 344 344,.unit 345 345,.unit 346 346,.unit 347 347,.unit 348 348,.unit 349 349,.unit 350 350,.unit 351 351,.unit 352 352,.unit 205 205,.unit 197 205,.unit 198 205,.unit 199 205,.unit 200 205,.unit 201 205,.unit 202 205,.unit 203 205,.unit 204 205,.unit 168 168]
  | 17 => [.unit 353 353,.unit 354 354,.unit 355 355,.unit 356 356,.unit 357 357,.unit 358 358,.unit 359 359,.unit 360 360,.unit 361 361,.unit 362 362,.unit 363 363,.unit 364 364,.unit 365 365,.unit 366 366,.unit 367 367,.unit 368 368,.unit 206 206,.unit 197 206,.unit 198 206,.unit 199 206,.unit 200 206,.unit 201 206,.unit 202 206,.unit 203 206,.unit 204 206,.unit 169 169]
  | 18 => [.unit 369 369,.unit 370 370,.unit 371 371,.unit 372 372,.unit 373 373,.unit 374 374,.unit 375 375,.unit 376 376,.unit 377 377,.unit 378 378,.unit 379 379,.unit 380 380,.unit 381 381,.unit 382 382,.unit 383 383,.unit 384 384,.unit 207 207,.unit 197 207,.unit 198 207,.unit 199 207,.unit 200 207,.unit 201 207,.unit 202 207,.unit 203 207,.unit 204 207,.unit 170 170]
  | 19 => [.unit 385 385,.unit 386 386,.unit 387 387,.unit 388 388,.unit 389 389,.unit 390 390,.unit 391 391,.unit 392 392,.unit 393 393,.unit 394 394,.unit 395 395,.unit 396 396,.unit 397 397,.unit 398 398,.unit 399 399,.unit 400 400,.unit 208 208,.unit 197 208,.unit 198 208,.unit 199 208,.unit 200 208,.unit 201 208,.unit 202 208,.unit 203 208,.unit 204 208,.unit 171 171]
  | 20 => [.unit 401 401,.unit 402 402,.unit 403 403,.unit 404 404,.unit 405 405,.unit 406 406,.unit 407 407,.unit 408 408,.unit 409 409,.unit 410 410,.unit 411 411,.unit 412 412,.unit 413 413,.unit 414 414,.unit 415 415,.unit 416 416,.unit 209 209,.unit 197 209,.unit 198 209,.unit 199 209,.unit 200 209,.unit 201 209,.unit 202 209,.unit 203 209,.unit 204 209,.unit 172 172]
  | 21 => [.unit 417 417,.unit 418 418,.unit 419 419,.unit 420 420,.unit 421 421,.unit 422 422,.unit 423 423,.unit 424 424,.unit 425 425,.unit 426 426,.unit 427 427,.unit 428 428,.unit 429 429,.unit 430 430,.unit 431 431,.unit 432 432,.unit 210 210,.unit 197 210,.unit 198 210,.unit 199 210,.unit 200 210,.unit 201 210,.unit 202 210,.unit 203 210,.unit 204 210,.unit 173 173]
  | 22 => [.unit 433 433,.unit 434 434,.unit 435 435,.unit 436 436,.unit 437 437,.unit 438 438,.unit 439 439,.unit 440 440,.unit 441 441,.unit 442 442,.unit 443 443,.unit 444 444,.unit 445 445,.unit 446 446,.unit 447 447,.unit 448 448,.unit 222 222,.unit 211 222,.unit 212 222,.unit 213 222,.unit 214 222,.unit 215 222,.unit 216 222,.unit 217 222,.unit 221 222,.unit 174 174]
  | 23 => [.unit 449 449,.unit 450 450,.unit 451 451,.unit 218 218,.unit 211 218,.unit 212 218,.unit 213 218,.unit 214 218,.unit 215 218,.unit 216 218,.unit 217 218,.unit 165 165,.unit 236 236,.unit 223 236,.unit 224 236,.unit 225 236,.unit 226 236,.unit 227 236,.unit 228 236,.unit 229 236,.unit 230 236,.unit 231 236,.unit 232 236,.unit 233 236,.unit 234 236,.unit 235 236]
  | 24 => [.unit 452 452,.unit 453 453,.unit 454 454,.unit 455 455,.unit 456 456,.unit 457 457,.unit 458 458,.unit 459 459,.unit 460 460,.unit 461 461,.unit 462 462,.unit 463 463,.unit 464 464,.unit 465 465,.unit 466 466,.unit 467 467,.unit 468 468,.unit 219 219,.unit 211 219,.unit 212 219,.unit 213 219,.unit 214 219,.unit 215 219,.unit 216 219,.unit 217 219,.unit 166 166]
  | 25 => [.unit 469 469,.unit 470 470,.unit 471 471,.unit 472 472,.unit 473 473,.unit 474 474,.unit 475 475,.unit 476 476,.unit 477 477,.unit 478 478,.unit 479 479,.unit 480 480,.unit 481 481,.unit 482 482,.unit 483 483,.unit 484 484,.unit 485 485,.unit 220 220,.unit 211 220,.unit 212 220,.unit 213 220,.unit 214 220,.unit 215 220,.unit 216 220,.unit 217 220,.unit 167 167]
  | 26 => [.unit 486 486,.unit 487 487,.unit 488 488,.unit 489 489,.unit 490 490,.unit 191 191,.combo 4 7 7 191,.combo 4 7 8 191,.combo 4 7 9 191,.combo 4 7 10 191,.combo 4 7 11 191,.combo 4 7 12 191,.unit 230 230,.unit 223 230,.unit 224 230,.unit 225 230,.unit 226 230,.unit 227 230,.unit 228 230,.unit 229 230,.unit 231 230,.unit 232 230,.unit 233 230,.unit 234 230,.unit 235 230,.unit 236 230]
  | 27 => [.unit 491 491,.unit 492 492,.unit 493 493,.unit 494 494,.unit 495 495,.unit 192 192,.unit 191 192,.combo 4 8 8 192,.combo 4 8 9 192,.combo 4 8 10 192,.combo 4 8 11 192,.combo 4 8 12 192,.unit 231 231,.unit 223 231,.unit 224 231,.unit 225 231,.unit 226 231,.unit 227 231,.unit 228 231,.unit 229 231,.unit 230 231,.unit 232 231,.unit 233 231,.unit 234 231,.unit 235 231,.unit 236 231]
  | 28 => [.unit 496 496,.unit 497 497,.unit 498 498,.unit 499 499,.unit 500 500,.unit 193 193,.unit 191 193,.unit 192 193,.combo 4 9 9 193,.combo 4 9 10 193,.combo 4 9 11 193,.combo 4 9 12 193,.unit 232 232,.unit 223 232,.unit 224 232,.unit 225 232,.unit 226 232,.unit 227 232,.unit 228 232,.unit 229 232,.unit 230 232,.unit 231 232,.unit 233 232,.unit 234 232,.unit 235 232,.unit 236 232]
  | 29 => [.unit 501 501,.unit 502 502,.unit 503 503,.unit 504 504,.unit 505 505,.unit 194 194,.unit 191 194,.unit 192 194,.unit 193 194,.combo 4 10 10 194,.combo 4 10 11 194,.combo 4 10 12 194,.unit 233 233,.unit 223 233,.unit 224 233,.unit 225 233,.unit 226 233,.unit 227 233,.unit 228 233,.unit 229 233,.unit 230 233,.unit 231 233,.unit 232 233,.unit 234 233,.unit 235 233,.unit 236 233]
  | 30 => [.unit 506 506,.unit 507 507,.unit 508 508,.unit 509 509,.unit 510 510,.unit 195 195,.unit 191 195,.unit 192 195,.unit 193 195,.unit 194 195,.combo 4 11 11 195,.combo 4 11 12 195,.unit 234 234,.unit 223 234,.unit 224 234,.unit 225 234,.unit 226 234,.unit 227 234,.unit 228 234,.unit 229 234,.unit 230 234,.unit 231 234,.unit 232 234,.unit 233 234,.unit 235 234,.unit 236 234]
  | 31 => [.unit 511 511,.unit 512 512,.unit 513 513,.unit 514 514,.unit 515 515,.unit 196 196,.unit 191 196,.unit 192 196,.unit 193 196,.unit 194 196,.unit 195 196,.combo 4 12 12 196,.unit 235 235,.unit 223 235,.unit 224 235,.unit 225 235,.unit 226 235,.unit 227 235,.unit 228 235,.unit 229 235,.unit 230 235,.unit 231 235,.unit 232 235,.unit 233 235,.unit 234 235,.unit 236 235]
  | 32 => [.unit 516 516,.unit 517 517,.unit 518 518,.unit 519 519,.unit 520 520,.unit 521 521,.unit 522 522,.unit 523 523,.unit 524 524,.unit 525 525,.unit 526 526,.unit 158 158,.unit 223 223,.unit 224 223,.unit 225 223,.unit 226 223,.unit 227 223,.unit 228 223,.unit 229 223,.unit 230 223,.unit 231 223,.unit 232 223,.unit 233 223,.unit 234 223,.unit 235 223,.unit 236 223]
  | 33 => [.unit 527 527,.unit 528 528,.unit 529 529,.unit 530 530,.unit 531 531,.unit 532 532,.unit 533 533,.unit 534 534,.unit 535 535,.unit 536 536,.unit 537 537,.unit 159 159,.unit 224 224,.unit 223 224,.unit 225 224,.unit 226 224,.unit 227 224,.unit 228 224,.unit 229 224,.unit 230 224,.unit 231 224,.unit 232 224,.unit 233 224,.unit 234 224,.unit 235 224,.unit 236 224]
  | 34 => [.unit 538 538,.unit 539 539,.unit 540 540,.unit 541 541,.unit 542 542,.unit 543 543,.unit 544 544,.unit 545 545,.unit 546 546,.unit 547 547,.unit 548 548,.unit 160 160,.unit 225 225,.unit 223 225,.unit 224 225,.unit 226 225,.unit 227 225,.unit 228 225,.unit 229 225,.unit 230 225,.unit 231 225,.unit 232 225,.unit 233 225,.unit 234 225,.unit 235 225,.unit 236 225]
  | 35 => [.unit 549 549,.unit 550 550,.unit 551 551,.unit 552 552,.unit 553 553,.unit 554 554,.unit 555 555,.unit 556 556,.unit 557 557,.unit 558 558,.unit 559 559,.unit 161 161,.unit 226 226,.unit 223 226,.unit 224 226,.unit 225 226,.unit 227 226,.unit 228 226,.unit 229 226,.unit 230 226,.unit 231 226,.unit 232 226,.unit 233 226,.unit 234 226,.unit 235 226,.unit 236 226]
  | 36 => [.unit 560 560,.unit 561 561,.unit 562 562,.unit 563 563,.unit 564 564,.unit 565 565,.unit 566 566,.unit 567 567,.unit 568 568,.unit 569 569,.unit 570 570,.unit 162 162,.unit 227 227,.unit 223 227,.unit 224 227,.unit 225 227,.unit 226 227,.unit 228 227,.unit 229 227,.unit 230 227,.unit 231 227,.unit 232 227,.unit 233 227,.unit 234 227,.unit 235 227,.unit 236 227]
  | 37 => [.unit 571 571,.unit 572 572,.unit 573 573,.unit 574 574,.unit 575 575,.unit 576 576,.unit 577 577,.unit 578 578,.unit 579 579,.unit 580 580,.unit 581 581,.unit 163 163,.unit 228 228,.unit 223 228,.unit 224 228,.unit 225 228,.unit 226 228,.unit 227 228,.unit 229 228,.unit 230 228,.unit 231 228,.unit 232 228,.unit 233 228,.unit 234 228,.unit 235 228,.unit 236 228]
  | 38 => [.unit 582 582,.unit 583 583,.unit 584 584,.unit 585 585,.unit 586 586,.unit 587 587,.unit 588 588,.unit 589 589,.unit 590 590,.unit 591 591,.unit 592 592,.unit 164 164,.unit 229 229,.unit 223 229,.unit 224 229,.unit 225 229,.unit 226 229,.unit 227 229,.unit 228 229,.unit 230 229,.unit 231 229,.unit 232 229,.unit 233 229,.unit 234 229,.unit 235 229,.unit 236 229]
  | _ => []

def R7Desc.third : R7Desc → ℕ
  | .unit _ e | .combo _ _ _ e => e

def R7Desc.valid : R7Desc → Prop
  | .unit m e => m<593 ∧ e<593 ∧ r7UnitRule m e
  | .combo i t k e => t≤k ∧ k<13 ∧ e<593 ∧
      ((i=4 ∧ e=184+t ∧ (541165879296 : ℕ).testBit (26+t)=true) ∨
       (i=5 ∧ t<12 ∧ e=211+t ∧ (48242432 : ℕ).testBit (14+t)=false))

instance (r : R7Desc) : Decidable r.valid := by cases r <;> unfold R7Desc.valid <;> infer_instance

set_option maxHeartbeats 4000000 in
theorem r7PhysicalChecks (s : Fin 39) :
    (r7PhysicalRows s).length=26 ∧ (r7PhysicalRows s).all (fun r => decide r.valid)=true := by
  fin_cases s <;> decide +kernel

def r7PhysicalRow (s : Fin 39) (j : Fin 26) : R7Desc :=
  (r7PhysicalRows s)[j.val]'(Nat.lt_of_lt_of_eq j.isLt (r7PhysicalChecks s).1.symm)

theorem r7PhysicalRow_valid (s : Fin 39) (j : Fin 26) :
    (r7PhysicalRow s j).valid :=
  of_decide_eq_true (List.all_eq_true.mp (r7PhysicalChecks s).2 _
    (List.getElem_mem (Nat.lt_of_lt_of_eq j.isLt (r7PhysicalChecks s).1.symm)))

theorem R7Desc.third_lt (r : R7Desc) (h : r.valid) : r.third<593 := by
  cases r with
  | unit m e => exact h.2.1
  | combo i t k e => exact h.2.2.1

def r7PhysicalThird (s : Fin 39) (j : Fin 26) : Fin 593 :=
  ⟨(r7PhysicalRow s j).third, (r7PhysicalRow s j).third_lt (r7PhysicalRow_valid s j)⟩

#print axioms r7PhysicalChecks
#print axioms r7PhysicalThird
end
end RectangularH3.SmallWide.Split178

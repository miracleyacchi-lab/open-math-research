import SplitR8Recognize179

namespace RectangularH3.SmallWide.Split179
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split168
noncomputable section

inductive R8Desc where
  | unit (middle third : ℕ)
  | combo (owner offset frame third : ℕ)
  deriving Inhabited
def r8PhysicalRows (s : Fin 39) : List R8Desc :=
  match s.val with
  | 0 => [.unit 0 0,.unit 1 1,.unit 2 2,.unit 3 3,.unit 4 4,.unit 5 5,.unit 6 6,.unit 237 237,.unit 238 237,.unit 239 237,.unit 240 237,.unit 241 237,.unit 242 237,.unit 243 237,.unit 244 237,.unit 245 237,.unit 246 237,.unit 247 237,.unit 248 237,.unit 249 237,.unit 250 237,.unit 207 207,.unit 205 207,.unit 206 207,.unit 208 207,.unit 209 207,.unit 210 207]
  | 1 => [.unit 7 7,.unit 8 8,.unit 9 9,.unit 10 10,.unit 11 11,.unit 12 12,.unit 13 13,.unit 238 238,.unit 237 238,.unit 239 238,.unit 240 238,.unit 241 238,.unit 242 238,.unit 243 238,.unit 244 238,.unit 245 238,.unit 246 238,.unit 247 238,.unit 248 238,.unit 249 238,.unit 250 238,.unit 208 208,.unit 205 208,.unit 206 208,.unit 207 208,.unit 209 208,.unit 210 208]
  | 2 => [.unit 14 14,.unit 15 15,.unit 16 16,.unit 17 17,.unit 18 18,.unit 19 19,.unit 20 20,.unit 239 239,.unit 237 239,.unit 238 239,.unit 240 239,.unit 241 239,.unit 242 239,.unit 243 239,.unit 244 239,.unit 245 239,.unit 246 239,.unit 247 239,.unit 248 239,.unit 249 239,.unit 250 239,.unit 209 209,.unit 205 209,.unit 206 209,.unit 207 209,.unit 208 209,.unit 210 209]
  | 3 => [.unit 21 21,.unit 22 22,.unit 23 23,.unit 24 24,.unit 25 25,.unit 26 26,.unit 27 27,.unit 240 240,.unit 237 240,.unit 238 240,.unit 239 240,.unit 241 240,.unit 242 240,.unit 243 240,.unit 244 240,.unit 245 240,.unit 246 240,.unit 247 240,.unit 248 240,.unit 249 240,.unit 250 240,.unit 210 210,.unit 205 210,.unit 206 210,.unit 207 210,.unit 208 210,.unit 209 210]
  | 4 => [.unit 28 28,.unit 29 29,.unit 30 30,.unit 31 31,.unit 32 32,.unit 33 33,.unit 34 34,.unit 241 241,.unit 237 241,.unit 238 241,.unit 239 241,.unit 240 241,.unit 242 241,.unit 243 241,.unit 244 241,.unit 245 241,.unit 246 241,.unit 247 241,.unit 248 241,.unit 249 241,.unit 250 241,.unit 222 222,.unit 218 222,.unit 219 222,.unit 220 222,.combo 5 11 11 222,.combo 5 11 12 222]
  | 5 => [.unit 35 35,.unit 36 36,.unit 37 37,.unit 38 38,.unit 39 39,.unit 40 40,.unit 41 41,.unit 42 42,.unit 43 43,.unit 242 242,.unit 237 242,.unit 238 242,.unit 239 242,.unit 240 242,.unit 241 242,.unit 243 242,.unit 244 242,.unit 245 242,.unit 246 242,.unit 247 242,.unit 248 242,.unit 249 242,.unit 250 242,.unit 221 221,.unit 218 221,.unit 219 221,.unit 220 221]
  | 6 => [.unit 44 44,.unit 45 45,.unit 46 46,.unit 47 47,.unit 48 48,.unit 49 49,.unit 50 50,.unit 51 51,.unit 52 52,.unit 53 53,.unit 54 54,.unit 55 55,.unit 243 243,.unit 237 243,.unit 238 243,.unit 239 243,.unit 240 243,.unit 241 243,.unit 242 243,.unit 244 243,.unit 245 243,.unit 246 243,.unit 247 243,.unit 248 243,.unit 249 243,.unit 250 243,.unit 197 197]
  | 7 => [.unit 56 56,.unit 57 57,.unit 58 58,.unit 59 59,.unit 60 60,.unit 61 61,.unit 62 62,.unit 63 63,.unit 64 64,.unit 65 65,.unit 66 66,.unit 67 67,.unit 244 244,.unit 237 244,.unit 238 244,.unit 239 244,.unit 240 244,.unit 241 244,.unit 242 244,.unit 243 244,.unit 245 244,.unit 246 244,.unit 247 244,.unit 248 244,.unit 249 244,.unit 250 244,.unit 198 198]
  | 8 => [.unit 68 68,.unit 69 69,.unit 70 70,.unit 71 71,.unit 72 72,.unit 73 73,.unit 74 74,.unit 75 75,.unit 76 76,.unit 77 77,.unit 78 78,.unit 79 79,.unit 245 245,.unit 237 245,.unit 238 245,.unit 239 245,.unit 240 245,.unit 241 245,.unit 242 245,.unit 243 245,.unit 244 245,.unit 246 245,.unit 247 245,.unit 248 245,.unit 249 245,.unit 250 245,.unit 199 199]
  | 9 => [.unit 80 80,.unit 81 81,.unit 82 82,.unit 83 83,.unit 84 84,.unit 85 85,.unit 86 86,.unit 87 87,.unit 88 88,.unit 89 89,.unit 90 90,.unit 91 91,.unit 246 246,.unit 237 246,.unit 238 246,.unit 239 246,.unit 240 246,.unit 241 246,.unit 242 246,.unit 243 246,.unit 244 246,.unit 245 246,.unit 247 246,.unit 248 246,.unit 249 246,.unit 250 246,.unit 200 200]
  | 10 => [.unit 92 92,.unit 93 93,.unit 94 94,.unit 95 95,.unit 96 96,.unit 97 97,.unit 98 98,.unit 99 99,.unit 100 100,.unit 101 101,.unit 102 102,.unit 103 103,.unit 247 247,.unit 237 247,.unit 238 247,.unit 239 247,.unit 240 247,.unit 241 247,.unit 242 247,.unit 243 247,.unit 244 247,.unit 245 247,.unit 246 247,.unit 248 247,.unit 249 247,.unit 250 247,.unit 201 201]
  | 11 => [.unit 104 104,.unit 105 105,.unit 106 106,.unit 107 107,.unit 108 108,.unit 109 109,.unit 110 110,.unit 111 111,.unit 112 112,.unit 113 113,.unit 114 114,.unit 115 115,.unit 248 248,.unit 237 248,.unit 238 248,.unit 239 248,.unit 240 248,.unit 241 248,.unit 242 248,.unit 243 248,.unit 244 248,.unit 245 248,.unit 246 248,.unit 247 248,.unit 249 248,.unit 250 248,.unit 202 202]
  | 12 => [.unit 116 116,.unit 117 117,.unit 118 118,.unit 119 119,.unit 120 120,.unit 121 121,.unit 122 122,.unit 123 123,.unit 124 124,.unit 125 125,.unit 126 126,.unit 127 127,.unit 249 249,.unit 237 249,.unit 238 249,.unit 239 249,.unit 240 249,.unit 241 249,.unit 242 249,.unit 243 249,.unit 244 249,.unit 245 249,.unit 246 249,.unit 247 249,.unit 248 249,.unit 250 249,.unit 203 203]
  | 13 => [.unit 128 128,.unit 129 129,.unit 130 130,.unit 131 131,.unit 132 132,.unit 133 133,.unit 134 134,.unit 135 135,.unit 136 136,.unit 137 137,.unit 138 138,.unit 139 139,.unit 250 250,.unit 237 250,.unit 238 250,.unit 239 250,.unit 240 250,.unit 241 250,.unit 242 250,.unit 243 250,.unit 244 250,.unit 245 250,.unit 246 250,.unit 247 250,.unit 248 250,.unit 249 250,.unit 204 204]
  | 14 => [.unit 140 140,.unit 141 141,.unit 142 142,.unit 143 143,.unit 144 144,.unit 145 145,.unit 146 146,.unit 147 147,.unit 148 148,.unit 149 149,.unit 150 150,.unit 151 151,.unit 251 251,.unit 237 251,.unit 238 251,.unit 239 251,.unit 240 251,.unit 241 251,.unit 242 251,.unit 243 251,.unit 244 251,.unit 245 251,.unit 246 251,.unit 247 251,.unit 248 251,.unit 249 251,.unit 211 211]
  | 15 => [.unit 152 152,.unit 153 153,.unit 154 154,.unit 155 155,.unit 156 156,.unit 157 157,.unit 158 158,.unit 159 159,.unit 160 160,.unit 161 161,.unit 162 162,.unit 163 163,.unit 252 252,.unit 237 252,.unit 238 252,.unit 239 252,.unit 240 252,.unit 241 252,.unit 242 252,.unit 243 252,.unit 244 252,.unit 245 252,.unit 246 252,.unit 247 252,.unit 248 252,.unit 249 252,.unit 212 212]
  | 16 => [.unit 164 164,.unit 165 165,.unit 166 166,.unit 167 167,.unit 168 168,.unit 169 169,.unit 170 170,.unit 171 171,.unit 172 172,.unit 173 173,.unit 174 174,.unit 175 175,.unit 253 253,.unit 237 253,.unit 238 253,.unit 239 253,.unit 240 253,.unit 241 253,.unit 242 253,.unit 243 253,.unit 244 253,.unit 245 253,.unit 246 253,.unit 247 253,.unit 248 253,.unit 249 253,.unit 213 213]
  | 17 => [.unit 176 176,.unit 177 177,.unit 178 178,.unit 179 179,.unit 180 180,.unit 181 181,.unit 182 182,.unit 183 183,.unit 184 184,.unit 185 185,.unit 186 186,.unit 187 187,.unit 254 254,.unit 237 254,.unit 238 254,.unit 239 254,.unit 240 254,.unit 241 254,.unit 242 254,.unit 243 254,.unit 244 254,.unit 245 254,.unit 246 254,.unit 247 254,.unit 248 254,.unit 249 254,.unit 214 214]
  | 18 => [.unit 188 188,.unit 189 189,.unit 190 190,.unit 191 191,.unit 192 192,.unit 193 193,.unit 194 194,.unit 195 195,.unit 196 196,.unit 223 223,.unit 224 224,.unit 225 225,.unit 255 255,.unit 237 255,.unit 238 255,.unit 239 255,.unit 240 255,.unit 241 255,.unit 242 255,.unit 243 255,.unit 244 255,.unit 245 255,.unit 246 255,.unit 247 255,.unit 248 255,.unit 249 255,.unit 215 215]
  | 19 => [.unit 226 226,.unit 227 227,.unit 228 228,.unit 229 229,.unit 230 230,.unit 231 231,.unit 232 232,.unit 233 233,.unit 234 234,.unit 235 235,.unit 236 236,.unit 355 355,.unit 256 256,.unit 237 256,.unit 238 256,.unit 239 256,.unit 240 256,.unit 241 256,.unit 242 256,.unit 243 256,.unit 244 256,.unit 245 256,.unit 246 256,.unit 247 256,.unit 248 256,.unit 249 256,.unit 216 216]
  | 20 => [.unit 356 356,.unit 357 357,.unit 358 358,.unit 359 359,.unit 360 360,.unit 361 361,.unit 362 362,.unit 363 363,.unit 364 364,.unit 365 365,.unit 366 366,.unit 367 367,.unit 257 257,.unit 237 257,.unit 238 257,.unit 239 257,.unit 240 257,.unit 241 257,.unit 242 257,.unit 243 257,.unit 244 257,.unit 245 257,.unit 246 257,.unit 247 257,.unit 248 257,.unit 249 257,.unit 217 217]
  | 21 => [.unit 368 368,.unit 369 369,.unit 370 370,.unit 371 371,.unit 372 372,.unit 373 373,.unit 374 374,.unit 375 375,.unit 376 376,.unit 377 377,.unit 378 378,.unit 379 379,.unit 380 380,.unit 258 258,.unit 237 258,.unit 238 258,.unit 239 258,.unit 240 258,.unit 241 258,.unit 242 258,.unit 243 258,.unit 244 258,.unit 245 258,.unit 246 258,.unit 247 258,.unit 248 258,.unit 249 258]
  | 22 => [.unit 381 381,.unit 382 382,.unit 383 383,.unit 384 384,.unit 385 385,.unit 386 386,.unit 387 387,.unit 388 388,.unit 389 389,.unit 390 390,.unit 391 391,.unit 392 392,.unit 393 393,.unit 259 259,.unit 237 259,.unit 238 259,.unit 239 259,.unit 240 259,.unit 241 259,.unit 242 259,.unit 243 259,.unit 244 259,.unit 245 259,.unit 246 259,.unit 247 259,.unit 248 259,.unit 249 259]
  | 23 => [.unit 394 394,.unit 395 395,.unit 396 396,.unit 397 397,.unit 398 398,.unit 399 399,.unit 400 400,.unit 401 401,.unit 402 402,.unit 403 403,.unit 404 404,.unit 405 405,.unit 406 406,.unit 260 260,.unit 237 260,.unit 238 260,.unit 239 260,.unit 240 260,.unit 241 260,.unit 242 260,.unit 243 260,.unit 244 260,.unit 245 260,.unit 246 260,.unit 247 260,.unit 248 260,.unit 249 260]
  | 24 => [.unit 407 407,.unit 408 408,.unit 409 409,.unit 410 410,.unit 411 411,.unit 412 412,.unit 413 413,.unit 414 414,.unit 415 415,.unit 416 416,.unit 417 417,.unit 418 418,.unit 419 419,.unit 261 261,.unit 237 261,.unit 238 261,.unit 239 261,.unit 240 261,.unit 241 261,.unit 242 261,.unit 243 261,.unit 244 261,.unit 245 261,.unit 246 261,.unit 247 261,.unit 248 261,.unit 249 261]
  | 25 => [.unit 420 420,.unit 421 421,.unit 422 422,.unit 423 423,.unit 424 424,.unit 425 425,.unit 426 426,.unit 427 427,.unit 428 428,.unit 429 429,.unit 430 430,.unit 431 431,.unit 432 432,.unit 262 262,.unit 237 262,.unit 238 262,.unit 239 262,.unit 240 262,.unit 241 262,.unit 242 262,.unit 243 262,.unit 244 262,.unit 245 262,.unit 246 262,.unit 247 262,.unit 248 262,.unit 249 262]
  | 26 => [.unit 433 433,.unit 434 434,.unit 435 435,.unit 436 436,.unit 437 437,.unit 438 438,.unit 439 439,.unit 440 440,.unit 441 441,.unit 442 442,.unit 443 443,.unit 444 444,.unit 445 445,.unit 263 263,.combo 6 0 0 263,.combo 6 0 1 263,.combo 6 0 2 263,.combo 6 0 3 263,.combo 6 0 4 263,.combo 6 0 5 263,.combo 6 0 6 263,.combo 6 0 7 263,.combo 6 0 8 263,.combo 6 0 9 263,.combo 6 0 10 263,.combo 6 0 11 263,.combo 6 0 12 263]
  | 27 => [.unit 446 446,.unit 447 447,.unit 448 448,.unit 449 449,.unit 450 450,.unit 451 451,.unit 452 452,.unit 453 453,.unit 454 454,.unit 455 455,.unit 456 456,.unit 457 457,.unit 458 458,.unit 264 264,.unit 263 264,.combo 6 1 1 264,.combo 6 1 2 264,.combo 6 1 3 264,.combo 6 1 4 264,.combo 6 1 5 264,.combo 6 1 6 264,.combo 6 1 7 264,.combo 6 1 8 264,.combo 6 1 9 264,.combo 6 1 10 264,.combo 6 1 11 264,.combo 6 1 12 264]
  | 28 => [.unit 459 459,.unit 460 460,.unit 461 461,.unit 462 462,.unit 463 463,.unit 464 464,.unit 465 465,.unit 466 466,.unit 467 467,.unit 468 468,.unit 469 469,.unit 470 470,.unit 471 471,.unit 265 265,.unit 263 265,.unit 264 265,.combo 6 2 2 265,.combo 6 2 3 265,.combo 6 2 4 265,.combo 6 2 5 265,.combo 6 2 6 265,.combo 6 2 7 265,.combo 6 2 8 265,.combo 6 2 9 265,.combo 6 2 10 265,.combo 6 2 11 265,.combo 6 2 12 265]
  | 29 => [.unit 472 472,.unit 473 473,.unit 474 474,.unit 475 475,.unit 476 476,.unit 477 477,.unit 478 478,.unit 479 479,.unit 480 480,.unit 481 481,.unit 482 482,.unit 483 483,.unit 484 484,.unit 266 266,.unit 263 266,.unit 264 266,.unit 265 266,.combo 6 3 3 266,.combo 6 3 4 266,.combo 6 3 5 266,.combo 6 3 6 266,.combo 6 3 7 266,.combo 6 3 8 266,.combo 6 3 9 266,.combo 6 3 10 266,.combo 6 3 11 266,.combo 6 3 12 266]
  | 30 => [.unit 485 485,.unit 486 486,.unit 487 487,.unit 488 488,.unit 489 489,.unit 490 490,.unit 491 491,.unit 492 492,.unit 493 493,.unit 494 494,.unit 495 495,.unit 496 496,.unit 497 497,.unit 267 267,.unit 263 267,.unit 264 267,.unit 265 267,.unit 266 267,.combo 6 4 4 267,.combo 6 4 5 267,.combo 6 4 6 267,.combo 6 4 7 267,.combo 6 4 8 267,.combo 6 4 9 267,.combo 6 4 10 267,.combo 6 4 11 267,.combo 6 4 12 267]
  | 31 => [.unit 498 498,.unit 499 499,.unit 500 500,.unit 501 501,.unit 502 502,.unit 503 503,.unit 504 504,.unit 505 505,.unit 506 506,.unit 507 507,.unit 508 508,.unit 509 509,.unit 510 510,.unit 268 268,.unit 263 268,.unit 264 268,.unit 265 268,.unit 266 268,.unit 267 268,.combo 6 5 5 268,.combo 6 5 6 268,.combo 6 5 7 268,.combo 6 5 8 268,.combo 6 5 9 268,.combo 6 5 10 268,.combo 6 5 11 268,.combo 6 5 12 268]
  | 32 => [.unit 511 511,.unit 512 512,.unit 513 513,.unit 514 514,.unit 515 515,.unit 516 516,.unit 517 517,.unit 518 518,.unit 519 519,.unit 520 520,.unit 521 521,.unit 522 522,.unit 523 523,.unit 269 269,.unit 263 269,.unit 264 269,.unit 265 269,.unit 266 269,.unit 267 269,.unit 268 269,.combo 6 6 6 269,.combo 6 6 7 269,.combo 6 6 8 269,.combo 6 6 9 269,.combo 6 6 10 269,.combo 6 6 11 269,.combo 6 6 12 269]
  | 33 => [.unit 524 524,.unit 525 525,.unit 526 526,.unit 527 527,.unit 528 528,.unit 529 529,.unit 530 530,.unit 531 531,.unit 532 532,.unit 533 533,.unit 534 534,.unit 535 535,.unit 536 536,.unit 270 270,.unit 263 270,.unit 264 270,.unit 265 270,.unit 266 270,.unit 267 270,.unit 268 270,.unit 269 270,.combo 6 7 7 270,.combo 6 7 8 270,.combo 6 7 9 270,.combo 6 7 10 270,.combo 6 7 11 270,.combo 6 7 12 270]
  | 34 => [.unit 537 537,.unit 538 538,.unit 539 539,.unit 540 540,.unit 541 541,.unit 542 542,.unit 543 543,.unit 544 544,.unit 545 545,.unit 546 546,.unit 547 547,.unit 275 275,.unit 263 275,.unit 264 275,.unit 265 275,.unit 266 275,.unit 267 275,.unit 268 275,.unit 269 275,.unit 270 275,.combo 6 12 12 275,.unit 206 206,.unit 205 206,.unit 207 206,.unit 208 206,.unit 209 206,.unit 210 206]
  | 35 => [.unit 548 548,.unit 549 549,.unit 550 550,.unit 551 551,.unit 552 552,.unit 553 553,.unit 554 554,.unit 555 555,.unit 556 556,.unit 557 557,.unit 558 558,.unit 271 271,.unit 263 271,.unit 264 271,.unit 265 271,.unit 266 271,.unit 267 271,.unit 268 271,.unit 269 271,.unit 270 271,.unit 218 218,.combo 5 7 7 218,.combo 5 7 8 218,.combo 5 7 9 218,.combo 5 7 10 218,.combo 5 7 11 218,.combo 5 7 12 218]
  | 36 => [.unit 559 559,.unit 560 560,.unit 561 561,.unit 562 562,.unit 563 563,.unit 564 564,.unit 565 565,.unit 566 566,.unit 567 567,.unit 568 568,.unit 569 569,.unit 272 272,.unit 263 272,.unit 264 272,.unit 265 272,.unit 266 272,.unit 267 272,.unit 268 272,.unit 269 272,.unit 270 272,.unit 219 219,.unit 218 219,.combo 5 8 8 219,.combo 5 8 9 219,.combo 5 8 10 219,.combo 5 8 11 219,.combo 5 8 12 219]
  | 37 => [.unit 570 570,.unit 571 571,.unit 572 572,.unit 573 573,.unit 574 574,.unit 575 575,.unit 576 576,.unit 577 577,.unit 578 578,.unit 579 579,.unit 580 580,.unit 273 273,.unit 263 273,.unit 264 273,.unit 265 273,.unit 266 273,.unit 267 273,.unit 268 273,.unit 269 273,.unit 270 273,.unit 220 220,.unit 218 220,.unit 219 220,.combo 5 9 9 220,.combo 5 9 10 220,.combo 5 9 11 220,.combo 5 9 12 220]
  | 38 => [.unit 581 581,.unit 582 582,.unit 583 583,.unit 584 584,.unit 585 585,.unit 586 586,.unit 587 587,.unit 588 588,.unit 589 589,.unit 590 590,.unit 591 591,.unit 592 592,.unit 274 274,.unit 263 274,.unit 264 274,.unit 265 274,.unit 266 274,.unit 267 274,.unit 268 274,.unit 269 274,.unit 270 274,.unit 205 205,.unit 206 205,.unit 207 205,.unit 208 205,.unit 209 205,.unit 210 205]
  | _ => []

def R8Desc.third : R8Desc → ℕ
  | .unit _ e | .combo _ _ _ e => e

def R8Desc.valid : R8Desc → Prop
  | .unit m e => m<593 ∧ e<593 ∧ r8UnitRule m e
  | .combo i t k e => t≤k ∧ k<13 ∧ e<593 ∧
      ((i=5 ∧ t<12 ∧ e=211+t ∧ (48242432 : ℕ).testBit (14+t)=true) ∨
       (i=6 ∧ e=263+t ∧ (257698037760 : ℕ).testBit (26+t)=false))

instance (r : R8Desc) : Decidable r.valid := by cases r <;> unfold R8Desc.valid <;> infer_instance

set_option maxHeartbeats 4000000 in
theorem r8PhysicalChecks (s : Fin 39) :
    (r8PhysicalRows s).length=27 ∧ (r8PhysicalRows s).all (fun r => decide r.valid)=true := by
  fin_cases s <;> decide +kernel

def r8PhysicalRow (s : Fin 39) (j : Fin 27) : R8Desc :=
  (r8PhysicalRows s)[j.val]'(Nat.lt_of_lt_of_eq j.isLt (r8PhysicalChecks s).1.symm)

theorem r8PhysicalRow_valid (s : Fin 39) (j : Fin 27) :
    (r8PhysicalRow s j).valid :=
  of_decide_eq_true (List.all_eq_true.mp (r8PhysicalChecks s).2 _
    (List.getElem_mem (Nat.lt_of_lt_of_eq j.isLt (r8PhysicalChecks s).1.symm)))

theorem R8Desc.third_lt (r : R8Desc) (h : r.valid) : r.third<593 := by
  cases r with
  | unit m e => exact h.2.1
  | combo i t k e => exact h.2.2.1

def r8PhysicalThird (s : Fin 39) (j : Fin 27) : Fin 593 :=
  ⟨(r8PhysicalRow s j).third, (r8PhysicalRow s j).third_lt (r8PhysicalRow_valid s j)⟩

#print axioms r8PhysicalChecks
#print axioms r8PhysicalThird
end
end RectangularH3.SmallWide.Split179

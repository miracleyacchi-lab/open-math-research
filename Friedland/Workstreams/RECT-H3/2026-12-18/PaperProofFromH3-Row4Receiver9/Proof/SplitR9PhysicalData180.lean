import SplitR9Recognize180

namespace RectangularH3.SmallWide.Split180
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split168
noncomputable section

inductive R9Desc where
  | unit (middle third : ℕ)
  | combo (owner offset frame third : ℕ)
  deriving Inhabited
def r9PhysicalRows (s : Fin 39) : List R9Desc :=
  match s.val with
  | 0 => [.unit 0 0,.unit 1 1,.unit 2 2,.unit 3 3,.unit 4 4,.unit 5 5,.unit 6 6,.unit 7 7,.unit 8 8,.unit 9 9,.unit 10 10,.unit 276 276,.unit 277 276,.unit 278 276,.unit 279 276,.unit 280 276,.unit 281 276,.unit 282 276,.unit 283 276,.unit 284 276,.unit 285 276,.unit 286 276,.unit 287 276,.unit 288 276,.unit 289 276,.unit 255 255]
  | 1 => [.unit 11 11,.unit 12 12,.unit 13 13,.unit 14 14,.unit 15 15,.unit 16 16,.unit 17 17,.unit 18 18,.unit 19 19,.unit 20 20,.unit 21 21,.unit 277 277,.unit 276 277,.unit 278 277,.unit 279 277,.unit 280 277,.unit 281 277,.unit 282 277,.unit 283 277,.unit 284 277,.unit 285 277,.unit 286 277,.unit 287 277,.unit 288 277,.unit 289 277,.unit 256 256]
  | 2 => [.unit 22 22,.unit 23 23,.unit 24 24,.unit 25 25,.unit 26 26,.unit 27 27,.unit 28 28,.unit 29 29,.unit 30 30,.unit 31 31,.unit 32 32,.unit 278 278,.unit 276 278,.unit 277 278,.unit 279 278,.unit 280 278,.unit 281 278,.unit 282 278,.unit 283 278,.unit 284 278,.unit 285 278,.unit 286 278,.unit 287 278,.unit 288 278,.unit 289 278,.unit 257 257]
  | 3 => [.unit 33 33,.unit 34 34,.unit 35 35,.unit 36 36,.unit 37 37,.unit 38 38,.unit 39 39,.unit 40 40,.unit 41 41,.unit 42 42,.unit 43 43,.unit 279 279,.unit 276 279,.unit 277 279,.unit 278 279,.unit 280 279,.unit 281 279,.unit 282 279,.unit 283 279,.unit 284 279,.unit 285 279,.unit 286 279,.unit 287 279,.unit 288 279,.unit 289 279,.unit 258 258]
  | 4 => [.unit 44 44,.unit 45 45,.unit 46 46,.unit 47 47,.unit 48 48,.unit 49 49,.unit 50 50,.unit 51 51,.unit 52 52,.unit 53 53,.unit 54 54,.unit 280 280,.unit 276 280,.unit 277 280,.unit 278 280,.unit 279 280,.unit 281 280,.unit 282 280,.unit 283 280,.unit 284 280,.unit 285 280,.unit 286 280,.unit 287 280,.unit 288 280,.unit 289 280,.unit 259 259]
  | 5 => [.unit 55 55,.unit 56 56,.unit 57 57,.unit 58 58,.unit 59 59,.unit 60 60,.unit 61 61,.unit 62 62,.unit 63 63,.unit 64 64,.unit 65 65,.unit 281 281,.unit 276 281,.unit 277 281,.unit 278 281,.unit 279 281,.unit 280 281,.unit 282 281,.unit 283 281,.unit 284 281,.unit 285 281,.unit 286 281,.unit 287 281,.unit 288 281,.unit 289 281,.unit 260 260]
  | 6 => [.unit 66 66,.unit 67 67,.unit 68 68,.unit 69 69,.unit 70 70,.unit 71 71,.unit 72 72,.unit 73 73,.unit 74 74,.unit 75 75,.unit 76 76,.unit 282 282,.unit 276 282,.unit 277 282,.unit 278 282,.unit 279 282,.unit 280 282,.unit 281 282,.unit 283 282,.unit 284 282,.unit 285 282,.unit 286 282,.unit 287 282,.unit 288 282,.unit 289 282,.unit 261 261]
  | 7 => [.unit 77 77,.unit 78 78,.unit 79 79,.unit 80 80,.unit 81 81,.unit 82 82,.unit 83 83,.unit 84 84,.unit 85 85,.unit 86 86,.unit 87 87,.unit 283 283,.unit 276 283,.unit 277 283,.unit 278 283,.unit 279 283,.unit 280 283,.unit 281 283,.unit 282 283,.unit 284 283,.unit 285 283,.unit 286 283,.unit 287 283,.unit 288 283,.unit 289 283,.unit 262 262]
  | 8 => [.unit 88 88,.unit 89 89,.unit 90 90,.unit 91 91,.unit 92 92,.unit 93 93,.unit 94 94,.unit 95 95,.unit 96 96,.unit 97 97,.unit 98 98,.unit 290 290,.combo 7 0 0 290,.combo 7 0 1 290,.combo 7 0 2 290,.combo 7 0 3 290,.combo 7 0 4 290,.combo 7 0 5 290,.combo 7 0 6 290,.combo 7 0 7 290,.combo 7 0 8 290,.combo 7 0 9 290,.combo 7 0 10 290,.combo 7 0 11 290,.combo 7 0 12 290,.unit 263 263]
  | 9 => [.unit 99 99,.unit 100 100,.unit 101 101,.unit 102 102,.unit 103 103,.unit 104 104,.unit 105 105,.unit 106 106,.unit 107 107,.unit 108 108,.unit 109 109,.unit 291 291,.unit 290 291,.combo 7 1 1 291,.combo 7 1 2 291,.combo 7 1 3 291,.combo 7 1 4 291,.combo 7 1 5 291,.combo 7 1 6 291,.combo 7 1 7 291,.combo 7 1 8 291,.combo 7 1 9 291,.combo 7 1 10 291,.combo 7 1 11 291,.combo 7 1 12 291,.unit 264 264]
  | 10 => [.unit 110 110,.unit 111 111,.unit 112 112,.unit 113 113,.unit 114 114,.unit 115 115,.unit 116 116,.unit 117 117,.unit 118 118,.unit 119 119,.unit 120 120,.unit 292 292,.unit 290 292,.unit 291 292,.combo 7 2 2 292,.combo 7 2 3 292,.combo 7 2 4 292,.combo 7 2 5 292,.combo 7 2 6 292,.combo 7 2 7 292,.combo 7 2 8 292,.combo 7 2 9 292,.combo 7 2 10 292,.combo 7 2 11 292,.combo 7 2 12 292,.unit 265 265]
  | 11 => [.unit 121 121,.unit 122 122,.unit 123 123,.unit 124 124,.unit 125 125,.unit 126 126,.unit 127 127,.unit 128 128,.unit 129 129,.unit 130 130,.unit 131 131,.unit 293 293,.unit 290 293,.unit 291 293,.unit 292 293,.combo 7 3 3 293,.combo 7 3 4 293,.combo 7 3 5 293,.combo 7 3 6 293,.combo 7 3 7 293,.combo 7 3 8 293,.combo 7 3 9 293,.combo 7 3 10 293,.combo 7 3 11 293,.combo 7 3 12 293,.unit 266 266]
  | 12 => [.unit 132 132,.unit 133 133,.unit 134 134,.unit 135 135,.unit 136 136,.unit 137 137,.unit 138 138,.unit 139 139,.unit 140 140,.unit 141 141,.unit 142 142,.unit 294 294,.unit 290 294,.unit 291 294,.unit 292 294,.unit 293 294,.combo 7 4 4 294,.combo 7 4 5 294,.combo 7 4 6 294,.combo 7 4 7 294,.combo 7 4 8 294,.combo 7 4 9 294,.combo 7 4 10 294,.combo 7 4 11 294,.combo 7 4 12 294,.unit 267 267]
  | 13 => [.unit 143 143,.unit 144 144,.unit 145 145,.unit 146 146,.unit 147 147,.unit 148 148,.unit 149 149,.unit 150 150,.unit 151 151,.unit 152 152,.unit 153 153,.unit 295 295,.unit 290 295,.unit 291 295,.unit 292 295,.unit 293 295,.unit 294 295,.combo 7 5 5 295,.combo 7 5 6 295,.combo 7 5 7 295,.combo 7 5 8 295,.combo 7 5 9 295,.combo 7 5 10 295,.combo 7 5 11 295,.combo 7 5 12 295,.unit 268 268]
  | 14 => [.unit 154 154,.unit 155 155,.unit 156 156,.unit 157 157,.unit 158 158,.unit 159 159,.unit 160 160,.unit 161 161,.unit 162 162,.unit 163 163,.unit 164 164,.unit 296 296,.unit 290 296,.unit 291 296,.unit 292 296,.unit 293 296,.unit 294 296,.unit 295 296,.combo 7 6 6 296,.combo 7 6 7 296,.combo 7 6 8 296,.combo 7 6 9 296,.combo 7 6 10 296,.combo 7 6 11 296,.combo 7 6 12 296,.unit 269 269]
  | 15 => [.unit 165 165,.unit 166 166,.unit 167 167,.unit 168 168,.unit 169 169,.unit 170 170,.unit 171 171,.unit 172 172,.unit 173 173,.unit 174 174,.unit 175 175,.unit 297 297,.unit 290 297,.unit 291 297,.unit 292 297,.unit 293 297,.unit 294 297,.unit 295 297,.unit 296 297,.combo 7 7 7 297,.combo 7 7 8 297,.combo 7 7 9 297,.combo 7 7 10 297,.combo 7 7 11 297,.combo 7 7 12 297,.unit 270 270]
  | 16 => [.unit 176 176,.unit 177 177,.unit 178 178,.unit 179 179,.unit 180 180,.unit 181 181,.unit 182 182,.unit 183 183,.unit 184 184,.unit 185 185,.unit 186 186,.unit 187 187,.unit 299 299,.unit 290 299,.unit 291 299,.unit 292 299,.unit 293 299,.unit 294 299,.unit 295 299,.unit 296 299,.unit 297 299,.combo 7 9 9 299,.combo 7 9 10 299,.combo 7 9 11 299,.combo 7 9 12 299,.unit 254 254]
  | 17 => [.unit 188 188,.unit 189 189,.unit 190 190,.unit 191 191,.unit 192 192,.unit 193 193,.unit 194 194,.unit 195 195,.unit 196 196,.unit 197 197,.unit 198 198,.unit 199 199,.unit 200 200,.unit 201 201,.unit 202 202,.unit 300 300,.unit 290 300,.unit 291 300,.unit 292 300,.unit 293 300,.unit 294 300,.unit 295 300,.unit 296 300,.unit 297 300,.unit 299 300,.unit 252 252]
  | 18 => [.unit 203 203,.unit 204 204,.unit 205 205,.unit 206 206,.unit 207 207,.unit 208 208,.unit 209 209,.unit 210 210,.unit 211 211,.unit 212 212,.unit 213 213,.unit 214 214,.unit 215 215,.unit 216 216,.unit 217 217,.unit 301 301,.unit 290 301,.unit 291 301,.unit 292 301,.unit 293 301,.unit 294 301,.unit 295 301,.unit 296 301,.unit 297 301,.unit 299 301,.unit 253 253]
  | 19 => [.unit 218 218,.unit 219 219,.unit 284 284,.unit 276 284,.unit 277 284,.unit 278 284,.unit 279 284,.unit 280 284,.unit 281 284,.unit 282 284,.unit 283 284,.unit 245 245,.unit 315 315,.unit 302 315,.unit 303 315,.unit 304 315,.unit 305 315,.unit 306 315,.unit 307 315,.unit 308 315,.unit 309 315,.unit 310 315,.unit 311 315,.unit 312 315,.unit 313 315,.unit 314 315]
  | 20 => [.unit 220 220,.unit 221 221,.unit 222 222,.unit 223 223,.unit 224 224,.unit 225 225,.unit 226 226,.unit 227 227,.unit 228 228,.unit 229 229,.unit 230 230,.unit 231 231,.unit 232 232,.unit 233 233,.unit 234 234,.unit 235 235,.unit 285 285,.unit 276 285,.unit 277 285,.unit 278 285,.unit 279 285,.unit 280 285,.unit 281 285,.unit 282 285,.unit 283 285,.unit 246 246]
  | 21 => [.unit 236 236,.unit 395 395,.unit 396 396,.unit 397 397,.unit 398 398,.unit 399 399,.unit 400 400,.unit 401 401,.unit 402 402,.unit 403 403,.unit 404 404,.unit 405 405,.unit 406 406,.unit 407 407,.unit 408 408,.unit 409 409,.unit 286 286,.unit 276 286,.unit 277 286,.unit 278 286,.unit 279 286,.unit 280 286,.unit 281 286,.unit 282 286,.unit 283 286,.unit 247 247]
  | 22 => [.unit 410 410,.unit 411 411,.unit 412 412,.unit 413 413,.unit 414 414,.unit 415 415,.unit 416 416,.unit 417 417,.unit 418 418,.unit 419 419,.unit 420 420,.unit 421 421,.unit 422 422,.unit 423 423,.unit 424 424,.unit 425 425,.unit 287 287,.unit 276 287,.unit 277 287,.unit 278 287,.unit 279 287,.unit 280 287,.unit 281 287,.unit 282 287,.unit 283 287,.unit 248 248]
  | 23 => [.unit 426 426,.unit 427 427,.unit 428 428,.unit 429 429,.unit 430 430,.unit 431 431,.unit 432 432,.unit 433 433,.unit 434 434,.unit 435 435,.unit 436 436,.unit 437 437,.unit 438 438,.unit 439 439,.unit 440 440,.unit 441 441,.unit 288 288,.unit 276 288,.unit 277 288,.unit 278 288,.unit 279 288,.unit 280 288,.unit 281 288,.unit 282 288,.unit 283 288,.unit 249 249]
  | 24 => [.unit 442 442,.unit 443 443,.unit 444 444,.unit 445 445,.unit 446 446,.unit 447 447,.unit 448 448,.unit 449 449,.unit 450 450,.unit 451 451,.unit 452 452,.unit 453 453,.unit 454 454,.unit 455 455,.unit 456 456,.unit 457 457,.unit 289 289,.unit 276 289,.unit 277 289,.unit 278 289,.unit 279 289,.unit 280 289,.unit 281 289,.unit 282 289,.unit 283 289,.unit 250 250]
  | 25 => [.unit 458 458,.unit 459 459,.unit 460 460,.unit 461 461,.unit 462 462,.unit 463 463,.unit 464 464,.unit 465 465,.unit 466 466,.unit 467 467,.unit 468 468,.unit 469 469,.unit 470 470,.unit 471 471,.unit 472 472,.unit 473 473,.unit 298 298,.unit 290 298,.unit 291 298,.unit 292 298,.unit 293 298,.unit 294 298,.unit 295 298,.unit 296 298,.unit 297 298,.unit 251 251]
  | 26 => [.unit 474 474,.unit 475 475,.unit 476 476,.unit 477 477,.unit 478 478,.unit 479 479,.unit 271 271,.combo 6 8 8 271,.combo 6 8 9 271,.combo 6 8 10 271,.combo 6 8 11 271,.combo 6 8 12 271,.unit 311 311,.unit 302 311,.unit 303 311,.unit 304 311,.unit 305 311,.unit 306 311,.unit 307 311,.unit 308 311,.unit 309 311,.unit 310 311,.unit 312 311,.unit 313 311,.unit 314 311,.unit 315 311]
  | 27 => [.unit 480 480,.unit 481 481,.unit 482 482,.unit 483 483,.unit 484 484,.unit 485 485,.unit 272 272,.unit 271 272,.combo 6 9 9 272,.combo 6 9 10 272,.combo 6 9 11 272,.combo 6 9 12 272,.unit 312 312,.unit 302 312,.unit 303 312,.unit 304 312,.unit 305 312,.unit 306 312,.unit 307 312,.unit 308 312,.unit 309 312,.unit 310 312,.unit 311 312,.unit 313 312,.unit 314 312,.unit 315 312]
  | 28 => [.unit 486 486,.unit 487 487,.unit 488 488,.unit 489 489,.unit 490 490,.unit 491 491,.unit 273 273,.unit 271 273,.unit 272 273,.combo 6 10 10 273,.combo 6 10 11 273,.combo 6 10 12 273,.unit 313 313,.unit 302 313,.unit 303 313,.unit 304 313,.unit 305 313,.unit 306 313,.unit 307 313,.unit 308 313,.unit 309 313,.unit 310 313,.unit 311 313,.unit 312 313,.unit 314 313,.unit 315 313]
  | 29 => [.unit 492 492,.unit 493 493,.unit 494 494,.unit 495 495,.unit 496 496,.unit 497 497,.unit 274 274,.unit 271 274,.unit 272 274,.unit 273 274,.combo 6 11 11 274,.combo 6 11 12 274,.unit 314 314,.unit 302 314,.unit 303 314,.unit 304 314,.unit 305 314,.unit 306 314,.unit 307 314,.unit 308 314,.unit 309 314,.unit 310 314,.unit 311 314,.unit 312 314,.unit 313 314,.unit 315 314]
  | 30 => [.unit 498 498,.unit 499 499,.unit 500 500,.unit 501 501,.unit 502 502,.unit 503 503,.unit 504 504,.unit 275 275,.unit 271 275,.unit 272 275,.unit 273 275,.unit 274 275,.unit 310 310,.unit 302 310,.unit 303 310,.unit 304 310,.unit 305 310,.unit 306 310,.unit 307 310,.unit 308 310,.unit 309 310,.unit 311 310,.unit 312 310,.unit 313 310,.unit 314 310,.unit 315 310]
  | 31 => [.unit 505 505,.unit 506 506,.unit 507 507,.unit 508 508,.unit 509 509,.unit 510 510,.unit 511 511,.unit 512 512,.unit 513 513,.unit 514 514,.unit 515 515,.unit 237 237,.unit 302 302,.unit 303 302,.unit 304 302,.unit 305 302,.unit 306 302,.unit 307 302,.unit 308 302,.unit 309 302,.unit 310 302,.unit 311 302,.unit 312 302,.unit 313 302,.unit 314 302,.unit 315 302]
  | 32 => [.unit 516 516,.unit 517 517,.unit 518 518,.unit 519 519,.unit 520 520,.unit 521 521,.unit 522 522,.unit 523 523,.unit 524 524,.unit 525 525,.unit 526 526,.unit 238 238,.unit 303 303,.unit 302 303,.unit 304 303,.unit 305 303,.unit 306 303,.unit 307 303,.unit 308 303,.unit 309 303,.unit 310 303,.unit 311 303,.unit 312 303,.unit 313 303,.unit 314 303,.unit 315 303]
  | 33 => [.unit 527 527,.unit 528 528,.unit 529 529,.unit 530 530,.unit 531 531,.unit 532 532,.unit 533 533,.unit 534 534,.unit 535 535,.unit 536 536,.unit 537 537,.unit 239 239,.unit 304 304,.unit 302 304,.unit 303 304,.unit 305 304,.unit 306 304,.unit 307 304,.unit 308 304,.unit 309 304,.unit 310 304,.unit 311 304,.unit 312 304,.unit 313 304,.unit 314 304,.unit 315 304]
  | 34 => [.unit 538 538,.unit 539 539,.unit 540 540,.unit 541 541,.unit 542 542,.unit 543 543,.unit 544 544,.unit 545 545,.unit 546 546,.unit 547 547,.unit 548 548,.unit 240 240,.unit 305 305,.unit 302 305,.unit 303 305,.unit 304 305,.unit 306 305,.unit 307 305,.unit 308 305,.unit 309 305,.unit 310 305,.unit 311 305,.unit 312 305,.unit 313 305,.unit 314 305,.unit 315 305]
  | 35 => [.unit 549 549,.unit 550 550,.unit 551 551,.unit 552 552,.unit 553 553,.unit 554 554,.unit 555 555,.unit 556 556,.unit 557 557,.unit 558 558,.unit 559 559,.unit 241 241,.unit 306 306,.unit 302 306,.unit 303 306,.unit 304 306,.unit 305 306,.unit 307 306,.unit 308 306,.unit 309 306,.unit 310 306,.unit 311 306,.unit 312 306,.unit 313 306,.unit 314 306,.unit 315 306]
  | 36 => [.unit 560 560,.unit 561 561,.unit 562 562,.unit 563 563,.unit 564 564,.unit 565 565,.unit 566 566,.unit 567 567,.unit 568 568,.unit 569 569,.unit 570 570,.unit 242 242,.unit 307 307,.unit 302 307,.unit 303 307,.unit 304 307,.unit 305 307,.unit 306 307,.unit 308 307,.unit 309 307,.unit 310 307,.unit 311 307,.unit 312 307,.unit 313 307,.unit 314 307,.unit 315 307]
  | 37 => [.unit 571 571,.unit 572 572,.unit 573 573,.unit 574 574,.unit 575 575,.unit 576 576,.unit 577 577,.unit 578 578,.unit 579 579,.unit 580 580,.unit 581 581,.unit 243 243,.unit 308 308,.unit 302 308,.unit 303 308,.unit 304 308,.unit 305 308,.unit 306 308,.unit 307 308,.unit 309 308,.unit 310 308,.unit 311 308,.unit 312 308,.unit 313 308,.unit 314 308,.unit 315 308]
  | 38 => [.unit 582 582,.unit 583 583,.unit 584 584,.unit 585 585,.unit 586 586,.unit 587 587,.unit 588 588,.unit 589 589,.unit 590 590,.unit 591 591,.unit 592 592,.unit 244 244,.unit 309 309,.unit 302 309,.unit 303 309,.unit 304 309,.unit 305 309,.unit 306 309,.unit 307 309,.unit 308 309,.unit 310 309,.unit 311 309,.unit 312 309,.unit 313 309,.unit 314 309,.unit 315 309]
  | _ => []

def R9Desc.third : R9Desc → ℕ
  | .unit _ e | .combo _ _ _ e => e

def R9Desc.valid : R9Desc → Prop
  | .unit m e => m<593 ∧ e<593 ∧ r9UnitRule m e
  | .combo i t k e => t≤k ∧ k<13 ∧ e<593 ∧
      ((i=6 ∧ e=263+t ∧ (257698037760 : ℕ).testBit (26+t)=true) ∨
       (i=7 ∧ t<12 ∧ e=290+t ∧ (54533888 : ℕ).testBit (14+t)=false))

instance (r : R9Desc) : Decidable r.valid := by cases r <;> unfold R9Desc.valid <;> infer_instance

set_option maxHeartbeats 4000000 in
theorem r9PhysicalChecks (s : Fin 39) :
    (r9PhysicalRows s).length=26 ∧ (r9PhysicalRows s).all (fun r => decide r.valid)=true := by
  fin_cases s <;> decide +kernel

def r9PhysicalRow (s : Fin 39) (j : Fin 26) : R9Desc :=
  (r9PhysicalRows s)[j.val]'(Nat.lt_of_lt_of_eq j.isLt (r9PhysicalChecks s).1.symm)

theorem r9PhysicalRow_valid (s : Fin 39) (j : Fin 26) :
    (r9PhysicalRow s j).valid :=
  of_decide_eq_true (List.all_eq_true.mp (r9PhysicalChecks s).2 _
    (List.getElem_mem (Nat.lt_of_lt_of_eq j.isLt (r9PhysicalChecks s).1.symm)))

theorem R9Desc.third_lt (r : R9Desc) (h : r.valid) : r.third<593 := by
  cases r with
  | unit m e => exact h.2.1
  | combo i t k e => exact h.2.2.1

def r9PhysicalThird (s : Fin 39) (j : Fin 26) : Fin 593 :=
  ⟨(r9PhysicalRow s j).third, (r9PhysicalRow s j).third_lt (r9PhysicalRow_valid s j)⟩

#print axioms r9PhysicalChecks
#print axioms r9PhysicalThird
end
end RectangularH3.SmallWide.Split180

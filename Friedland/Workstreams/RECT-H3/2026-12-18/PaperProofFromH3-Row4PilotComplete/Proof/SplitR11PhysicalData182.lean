import SplitR11Recognize182

namespace RectangularH3.SmallWide.Split182
noncomputable section

inductive R11Desc where
  | unit (middle third : ℕ)
  | combo (owner offset frame third : ℕ)
  deriving Inhabited

def r11PhysicalRows (s : Fin 39) : List R11Desc :=
  match s.val with
  | 0 => [.unit 0 0,.unit 1 1,.unit 2 2,.unit 3 3,.unit 4 4,.unit 5 5,.unit 6 6,.unit 7 7,.unit 8 8,.unit 9 9,.unit 10 10,.unit 355 355,.unit 356 355,.unit 357 355,.unit 358 355,.unit 359 355,.unit 360 355,.unit 361 355,.unit 362 355,.unit 363 355,.unit 364 355,.unit 365 355,.unit 366 355,.unit 367 355,.unit 368 355,.unit 333 333]
  | 1 => [.unit 11 11,.unit 12 12,.unit 13 13,.unit 14 14,.unit 15 15,.unit 16 16,.unit 17 17,.unit 18 18,.unit 19 19,.unit 20 20,.unit 21 21,.unit 356 356,.unit 355 356,.unit 357 356,.unit 358 356,.unit 359 356,.unit 360 356,.unit 361 356,.unit 362 356,.unit 363 356,.unit 364 356,.unit 365 356,.unit 366 356,.unit 367 356,.unit 368 356,.unit 334 334]
  | 2 => [.unit 22 22,.unit 23 23,.unit 24 24,.unit 25 25,.unit 26 26,.unit 27 27,.unit 28 28,.unit 29 29,.unit 30 30,.unit 31 31,.unit 32 32,.unit 357 357,.unit 355 357,.unit 356 357,.unit 358 357,.unit 359 357,.unit 360 357,.unit 361 357,.unit 362 357,.unit 363 357,.unit 364 357,.unit 365 357,.unit 366 357,.unit 367 357,.unit 368 357,.unit 335 335]
  | 3 => [.unit 33 33,.unit 34 34,.unit 35 35,.unit 36 36,.unit 37 37,.unit 38 38,.unit 39 39,.unit 40 40,.unit 41 41,.unit 42 42,.unit 43 43,.unit 358 358,.unit 355 358,.unit 356 358,.unit 357 358,.unit 359 358,.unit 360 358,.unit 361 358,.unit 362 358,.unit 363 358,.unit 364 358,.unit 365 358,.unit 366 358,.unit 367 358,.unit 368 358,.unit 336 336]
  | 4 => [.unit 44 44,.unit 45 45,.unit 46 46,.unit 47 47,.unit 48 48,.unit 49 49,.unit 50 50,.unit 51 51,.unit 52 52,.unit 53 53,.unit 54 54,.unit 359 359,.unit 355 359,.unit 356 359,.unit 357 359,.unit 358 359,.unit 360 359,.unit 361 359,.unit 362 359,.unit 363 359,.unit 364 359,.unit 365 359,.unit 366 359,.unit 367 359,.unit 368 359,.unit 337 337]
  | 5 => [.unit 55 55,.unit 56 56,.unit 57 57,.unit 58 58,.unit 59 59,.unit 60 60,.unit 61 61,.unit 62 62,.unit 63 63,.unit 64 64,.unit 65 65,.unit 360 360,.unit 355 360,.unit 356 360,.unit 357 360,.unit 358 360,.unit 359 360,.unit 361 360,.unit 362 360,.unit 363 360,.unit 364 360,.unit 365 360,.unit 366 360,.unit 367 360,.unit 368 360,.unit 338 338]
  | 6 => [.unit 66 66,.unit 67 67,.unit 68 68,.unit 69 69,.unit 70 70,.unit 71 71,.unit 72 72,.unit 73 73,.unit 74 74,.unit 75 75,.unit 76 76,.unit 361 361,.unit 355 361,.unit 356 361,.unit 357 361,.unit 358 361,.unit 359 361,.unit 360 361,.unit 362 361,.unit 363 361,.unit 364 361,.unit 365 361,.unit 366 361,.unit 367 361,.unit 368 361,.unit 339 339]
  | 7 => [.unit 77 77,.unit 78 78,.unit 79 79,.unit 80 80,.unit 81 81,.unit 82 82,.unit 83 83,.unit 84 84,.unit 85 85,.unit 86 86,.unit 87 87,.unit 362 362,.unit 355 362,.unit 356 362,.unit 357 362,.unit 358 362,.unit 359 362,.unit 360 362,.unit 361 362,.unit 363 362,.unit 364 362,.unit 365 362,.unit 366 362,.unit 367 362,.unit 368 362,.unit 340 340]
  | 8 => [.unit 88 88,.unit 89 89,.unit 90 90,.unit 91 91,.unit 92 92,.unit 93 93,.unit 94 94,.unit 95 95,.unit 96 96,.unit 97 97,.unit 98 98,.unit 363 363,.unit 355 363,.unit 356 363,.unit 357 363,.unit 358 363,.unit 359 363,.unit 360 363,.unit 361 363,.unit 362 363,.unit 364 363,.unit 365 363,.unit 366 363,.unit 367 363,.unit 368 363,.unit 341 341]
  | 9 => [.unit 99 99,.unit 100 100,.unit 101 101,.unit 102 102,.unit 103 103,.unit 104 104,.unit 105 105,.unit 106 106,.unit 107 107,.unit 108 108,.unit 109 109,.unit 369 369,.combo 9 0 0 369,.combo 9 0 1 369,.combo 9 0 2 369,.combo 9 0 3 369,.combo 9 0 4 369,.combo 9 0 5 369,.combo 9 0 6 369,.combo 9 0 7 369,.combo 9 0 8 369,.combo 9 0 9 369,.combo 9 0 10 369,.combo 9 0 11 369,.combo 9 0 12 369,.unit 342 342]
  | 10 => [.unit 110 110,.unit 111 111,.unit 112 112,.unit 113 113,.unit 114 114,.unit 115 115,.unit 116 116,.unit 117 117,.unit 118 118,.unit 119 119,.unit 120 120,.unit 370 370,.unit 369 370,.combo 9 1 1 370,.combo 9 1 2 370,.combo 9 1 3 370,.combo 9 1 4 370,.combo 9 1 5 370,.combo 9 1 6 370,.combo 9 1 7 370,.combo 9 1 8 370,.combo 9 1 9 370,.combo 9 1 10 370,.combo 9 1 11 370,.combo 9 1 12 370,.unit 343 343]
  | 11 => [.unit 121 121,.unit 122 122,.unit 123 123,.unit 124 124,.unit 125 125,.unit 126 126,.unit 127 127,.unit 128 128,.unit 129 129,.unit 130 130,.unit 131 131,.unit 371 371,.unit 369 371,.unit 370 371,.combo 9 2 2 371,.combo 9 2 3 371,.combo 9 2 4 371,.combo 9 2 5 371,.combo 9 2 6 371,.combo 9 2 7 371,.combo 9 2 8 371,.combo 9 2 9 371,.combo 9 2 10 371,.combo 9 2 11 371,.combo 9 2 12 371,.unit 344 344]
  | 12 => [.unit 132 132,.unit 133 133,.unit 134 134,.unit 135 135,.unit 136 136,.unit 137 137,.unit 138 138,.unit 139 139,.unit 140 140,.unit 141 141,.unit 142 142,.unit 372 372,.unit 369 372,.unit 370 372,.unit 371 372,.combo 9 3 3 372,.combo 9 3 4 372,.combo 9 3 5 372,.combo 9 3 6 372,.combo 9 3 7 372,.combo 9 3 8 372,.combo 9 3 9 372,.combo 9 3 10 372,.combo 9 3 11 372,.combo 9 3 12 372,.unit 345 345]
  | 13 => [.unit 143 143,.unit 144 144,.unit 145 145,.unit 146 146,.unit 147 147,.unit 148 148,.unit 149 149,.unit 150 150,.unit 151 151,.unit 152 152,.unit 153 153,.unit 373 373,.unit 369 373,.unit 370 373,.unit 371 373,.unit 372 373,.combo 9 4 4 373,.combo 9 4 5 373,.combo 9 4 6 373,.combo 9 4 7 373,.combo 9 4 8 373,.combo 9 4 9 373,.combo 9 4 10 373,.combo 9 4 11 373,.combo 9 4 12 373,.unit 346 346]
  | 14 => [.unit 154 154,.unit 155 155,.unit 156 156,.unit 157 157,.unit 158 158,.unit 159 159,.unit 160 160,.unit 161 161,.unit 162 162,.unit 163 163,.unit 164 164,.unit 374 374,.unit 369 374,.unit 370 374,.unit 371 374,.unit 372 374,.unit 373 374,.combo 9 5 5 374,.combo 9 5 6 374,.combo 9 5 7 374,.combo 9 5 8 374,.combo 9 5 9 374,.combo 9 5 10 374,.combo 9 5 11 374,.combo 9 5 12 374,.unit 347 347]
  | 15 => [.unit 165 165,.unit 166 166,.unit 167 167,.unit 168 168,.unit 169 169,.unit 170 170,.unit 171 171,.unit 172 172,.unit 173 173,.unit 174 174,.unit 175 175,.unit 375 375,.unit 369 375,.unit 370 375,.unit 371 375,.unit 372 375,.unit 373 375,.unit 374 375,.combo 9 6 6 375,.combo 9 6 7 375,.combo 9 6 8 375,.combo 9 6 9 375,.combo 9 6 10 375,.combo 9 6 11 375,.combo 9 6 12 375,.unit 348 348]
  | 16 => [.unit 176 176,.unit 177 177,.unit 178 178,.unit 179 179,.unit 180 180,.unit 181 181,.unit 182 182,.unit 183 183,.unit 184 184,.unit 185 185,.unit 186 186,.unit 376 376,.unit 369 376,.unit 370 376,.unit 371 376,.unit 372 376,.unit 373 376,.unit 374 376,.unit 375 376,.combo 9 7 7 376,.combo 9 7 8 376,.combo 9 7 9 376,.combo 9 7 10 376,.combo 9 7 11 376,.combo 9 7 12 376,.unit 349 349]
  | 17 => [.unit 187 187,.unit 188 188,.unit 189 189,.unit 190 190,.unit 191 191,.unit 192 192,.unit 193 193,.unit 194 194,.unit 195 195,.unit 196 196,.unit 197 197,.unit 377 377,.unit 369 377,.unit 370 377,.unit 371 377,.unit 372 377,.unit 373 377,.unit 374 377,.unit 375 377,.unit 376 377,.combo 9 8 8 377,.combo 9 8 9 377,.combo 9 8 10 377,.combo 9 8 11 377,.combo 9 8 12 377,.unit 350 350]
  | 18 => [.unit 198 198,.unit 364 364,.unit 355 364,.unit 356 364,.unit 357 364,.unit 358 364,.unit 359 364,.unit 360 364,.unit 361 364,.unit 362 364,.unit 363 364,.unit 325 325,.unit 394 394,.unit 381 394,.unit 382 394,.unit 383 394,.unit 384 394,.unit 385 394,.unit 386 394,.unit 387 394,.unit 388 394,.unit 389 394,.unit 390 394,.unit 391 394,.unit 392 394,.unit 393 394]
  | 19 => [.unit 199 199,.unit 200 200,.unit 201 201,.unit 202 202,.unit 203 203,.unit 204 204,.unit 205 205,.unit 206 206,.unit 207 207,.unit 208 208,.unit 209 209,.unit 210 210,.unit 211 211,.unit 212 212,.unit 213 213,.unit 365 365,.unit 355 365,.unit 356 365,.unit 357 365,.unit 358 365,.unit 359 365,.unit 360 365,.unit 361 365,.unit 362 365,.unit 363 365,.unit 326 326]
  | 20 => [.unit 214 214,.unit 215 215,.unit 216 216,.unit 217 217,.unit 218 218,.unit 219 219,.unit 220 220,.unit 221 221,.unit 222 222,.unit 223 223,.unit 224 224,.unit 225 225,.unit 226 226,.unit 227 227,.unit 228 228,.unit 366 366,.unit 355 366,.unit 356 366,.unit 357 366,.unit 358 366,.unit 359 366,.unit 360 366,.unit 361 366,.unit 362 366,.unit 363 366,.unit 327 327]
  | 21 => [.unit 229 229,.unit 230 230,.unit 231 231,.unit 232 232,.unit 233 233,.unit 234 234,.unit 235 235,.unit 236 236,.unit 237 237,.unit 238 238,.unit 239 239,.unit 240 240,.unit 241 241,.unit 242 242,.unit 243 243,.unit 367 367,.unit 355 367,.unit 356 367,.unit 357 367,.unit 358 367,.unit 359 367,.unit 360 367,.unit 361 367,.unit 362 367,.unit 363 367,.unit 328 328]
  | 22 => [.unit 244 244,.unit 245 245,.unit 246 246,.unit 247 247,.unit 248 248,.unit 249 249,.unit 250 250,.unit 251 251,.unit 252 252,.unit 253 253,.unit 254 254,.unit 255 255,.unit 256 256,.unit 257 257,.unit 258 258,.unit 368 368,.unit 355 368,.unit 356 368,.unit 357 368,.unit 358 368,.unit 359 368,.unit 360 368,.unit 361 368,.unit 362 368,.unit 363 368,.unit 329 329]
  | 23 => [.unit 259 259,.unit 260 260,.unit 261 261,.unit 262 262,.unit 263 263,.unit 264 264,.unit 265 265,.unit 266 266,.unit 267 267,.unit 268 268,.unit 269 269,.unit 270 270,.unit 271 271,.unit 272 272,.unit 273 273,.unit 378 378,.unit 369 378,.unit 370 378,.unit 371 378,.unit 372 378,.unit 373 378,.unit 374 378,.unit 375 378,.unit 376 378,.unit 377 378,.unit 330 330]
  | 24 => [.unit 274 274,.unit 275 275,.unit 276 276,.unit 277 277,.unit 278 278,.unit 279 279,.unit 280 280,.unit 281 281,.unit 282 282,.unit 283 283,.unit 284 284,.unit 285 285,.unit 286 286,.unit 287 287,.unit 288 288,.unit 379 379,.unit 369 379,.unit 370 379,.unit 371 379,.unit 372 379,.unit 373 379,.unit 374 379,.unit 375 379,.unit 376 379,.unit 377 379,.unit 331 331]
  | 25 => [.unit 289 289,.unit 290 290,.unit 291 291,.unit 292 292,.unit 293 293,.unit 294 294,.unit 295 295,.unit 296 296,.unit 297 297,.unit 298 298,.unit 299 299,.unit 300 300,.unit 301 301,.unit 302 302,.unit 303 303,.unit 380 380,.unit 369 380,.unit 370 380,.unit 371 380,.unit 372 380,.unit 373 380,.unit 374 380,.unit 375 380,.unit 376 380,.unit 377 380,.unit 332 332]
  | 26 => [.unit 304 304,.unit 305 305,.unit 306 306,.unit 307 307,.unit 308 308,.unit 309 309,.unit 310 310,.unit 351 351,.combo 8 9 9 351,.combo 8 9 10 351,.combo 8 9 11 351,.combo 8 9 12 351,.unit 392 392,.unit 381 392,.unit 382 392,.unit 383 392,.unit 384 392,.unit 385 392,.unit 386 392,.unit 387 392,.unit 388 392,.unit 389 392,.unit 390 392,.unit 391 392,.unit 393 392,.unit 394 392]
  | 27 => [.unit 311 311,.unit 312 312,.unit 313 313,.unit 314 314,.unit 315 315,.unit 474 474,.unit 475 475,.unit 352 352,.unit 351 352,.combo 8 10 10 352,.combo 8 10 11 352,.combo 8 10 12 352,.unit 393 393,.unit 381 393,.unit 382 393,.unit 383 393,.unit 384 393,.unit 385 393,.unit 386 393,.unit 387 393,.unit 388 393,.unit 389 393,.unit 390 393,.unit 391 393,.unit 392 393,.unit 394 393]
  | 28 => [.unit 476 476,.unit 477 477,.unit 478 478,.unit 479 479,.unit 480 480,.unit 481 481,.unit 482 482,.unit 483 483,.unit 484 484,.unit 353 353,.unit 351 353,.unit 352 353,.unit 390 390,.unit 381 390,.unit 382 390,.unit 383 390,.unit 384 390,.unit 385 390,.unit 386 390,.unit 387 390,.unit 388 390,.unit 389 390,.unit 391 390,.unit 392 390,.unit 393 390,.unit 394 390]
  | 29 => [.unit 485 485,.unit 486 486,.unit 487 487,.unit 488 488,.unit 489 489,.unit 490 490,.unit 491 491,.unit 492 492,.unit 493 493,.unit 354 354,.unit 351 354,.unit 352 354,.unit 391 391,.unit 381 391,.unit 382 391,.unit 383 391,.unit 384 391,.unit 385 391,.unit 386 391,.unit 387 391,.unit 388 391,.unit 389 391,.unit 390 391,.unit 392 391,.unit 393 391,.unit 394 391]
  | 30 => [.unit 494 494,.unit 495 495,.unit 496 496,.unit 497 497,.unit 498 498,.unit 499 499,.unit 500 500,.unit 501 501,.unit 502 502,.unit 503 503,.unit 504 504,.unit 316 316,.unit 381 381,.unit 382 381,.unit 383 381,.unit 384 381,.unit 385 381,.unit 386 381,.unit 387 381,.unit 388 381,.unit 389 381,.unit 390 381,.unit 391 381,.unit 392 381,.unit 393 381,.unit 394 381]
  | 31 => [.unit 505 505,.unit 506 506,.unit 507 507,.unit 508 508,.unit 509 509,.unit 510 510,.unit 511 511,.unit 512 512,.unit 513 513,.unit 514 514,.unit 515 515,.unit 317 317,.unit 382 382,.unit 381 382,.unit 383 382,.unit 384 382,.unit 385 382,.unit 386 382,.unit 387 382,.unit 388 382,.unit 389 382,.unit 390 382,.unit 391 382,.unit 392 382,.unit 393 382,.unit 394 382]
  | 32 => [.unit 516 516,.unit 517 517,.unit 518 518,.unit 519 519,.unit 520 520,.unit 521 521,.unit 522 522,.unit 523 523,.unit 524 524,.unit 525 525,.unit 526 526,.unit 318 318,.unit 383 383,.unit 381 383,.unit 382 383,.unit 384 383,.unit 385 383,.unit 386 383,.unit 387 383,.unit 388 383,.unit 389 383,.unit 390 383,.unit 391 383,.unit 392 383,.unit 393 383,.unit 394 383]
  | 33 => [.unit 527 527,.unit 528 528,.unit 529 529,.unit 530 530,.unit 531 531,.unit 532 532,.unit 533 533,.unit 534 534,.unit 535 535,.unit 536 536,.unit 537 537,.unit 319 319,.unit 384 384,.unit 381 384,.unit 382 384,.unit 383 384,.unit 385 384,.unit 386 384,.unit 387 384,.unit 388 384,.unit 389 384,.unit 390 384,.unit 391 384,.unit 392 384,.unit 393 384,.unit 394 384]
  | 34 => [.unit 538 538,.unit 539 539,.unit 540 540,.unit 541 541,.unit 542 542,.unit 543 543,.unit 544 544,.unit 545 545,.unit 546 546,.unit 547 547,.unit 548 548,.unit 320 320,.unit 385 385,.unit 381 385,.unit 382 385,.unit 383 385,.unit 384 385,.unit 386 385,.unit 387 385,.unit 388 385,.unit 389 385,.unit 390 385,.unit 391 385,.unit 392 385,.unit 393 385,.unit 394 385]
  | 35 => [.unit 549 549,.unit 550 550,.unit 551 551,.unit 552 552,.unit 553 553,.unit 554 554,.unit 555 555,.unit 556 556,.unit 557 557,.unit 558 558,.unit 559 559,.unit 321 321,.unit 386 386,.unit 381 386,.unit 382 386,.unit 383 386,.unit 384 386,.unit 385 386,.unit 387 386,.unit 388 386,.unit 389 386,.unit 390 386,.unit 391 386,.unit 392 386,.unit 393 386,.unit 394 386]
  | 36 => [.unit 560 560,.unit 561 561,.unit 562 562,.unit 563 563,.unit 564 564,.unit 565 565,.unit 566 566,.unit 567 567,.unit 568 568,.unit 569 569,.unit 570 570,.unit 322 322,.unit 387 387,.unit 381 387,.unit 382 387,.unit 383 387,.unit 384 387,.unit 385 387,.unit 386 387,.unit 388 387,.unit 389 387,.unit 390 387,.unit 391 387,.unit 392 387,.unit 393 387,.unit 394 387]
  | 37 => [.unit 571 571,.unit 572 572,.unit 573 573,.unit 574 574,.unit 575 575,.unit 576 576,.unit 577 577,.unit 578 578,.unit 579 579,.unit 580 580,.unit 581 581,.unit 323 323,.unit 388 388,.unit 381 388,.unit 382 388,.unit 383 388,.unit 384 388,.unit 385 388,.unit 386 388,.unit 387 388,.unit 389 388,.unit 390 388,.unit 391 388,.unit 392 388,.unit 393 388,.unit 394 388]
  | 38 => [.unit 582 582,.unit 583 583,.unit 584 584,.unit 585 585,.unit 586 586,.unit 587 587,.unit 588 588,.unit 589 589,.unit 590 590,.unit 591 591,.unit 592 592,.unit 324 324,.unit 389 389,.unit 381 389,.unit 382 389,.unit 383 389,.unit 384 389,.unit 385 389,.unit 386 389,.unit 387 389,.unit 388 389,.unit 390 389,.unit 391 389,.unit 392 389,.unit 393 389,.unit 394 389]
  | _ => []

def R11Desc.third : R11Desc → ℕ
  | .unit _ e | .combo _ _ _ e => e

def R11Desc.valid : R11Desc → Prop
  | .unit m e => m<593 ∧ e<593 ∧ r11UnitRule m e
  | .combo i t k e => t≤k ∧ k<13 ∧ e<593 ∧
      ((i=8 ∧ e=342+t ∧ (103079215104 : ℕ).testBit (26+t)=true) ∨
       (i=9 ∧ t<12 ∧ e=369+t ∧ (58727936 : ℕ).testBit (14+t)=false))

instance (r : R11Desc) : Decidable r.valid := by cases r <;> unfold R11Desc.valid <;> infer_instance

set_option maxHeartbeats 4000000 in
theorem r11PhysicalChecks (s : Fin 39) :
    (r11PhysicalRows s).length=26 ∧ (r11PhysicalRows s).all (fun r => decide r.valid)=true := by
  fin_cases s <;> decide +kernel

def r11PhysicalRow (s : Fin 39) (j : Fin 26) : R11Desc :=
  (r11PhysicalRows s)[j.val]'(Nat.lt_of_lt_of_eq j.isLt (r11PhysicalChecks s).1.symm)

theorem r11PhysicalRow_valid (s : Fin 39) (j : Fin 26) :
    (r11PhysicalRow s j).valid :=
  of_decide_eq_true (List.all_eq_true.mp (r11PhysicalChecks s).2 _
    (List.getElem_mem (Nat.lt_of_lt_of_eq j.isLt (r11PhysicalChecks s).1.symm)))

theorem R11Desc.third_lt (r : R11Desc) (h : r.valid) : r.third<593 := by
  cases r with
  | unit m e => exact h.2.1
  | combo i t k e => exact h.2.2.1

def r11PhysicalThird (s : Fin 39) (j : Fin 26) : Fin 593 :=
  ⟨(r11PhysicalRow s j).third, (r11PhysicalRow s j).third_lt (r11PhysicalRow_valid s j)⟩

#print axioms r11PhysicalChecks
#print axioms r11PhysicalThird

end
end RectangularH3.SmallWide.Split182

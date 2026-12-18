import SplitR10Recognize181

namespace RectangularH3.SmallWide.Split181
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split168
noncomputable section

inductive R10Desc where
  | unit (middle third : ℕ)
  | combo (owner offset frame third : ℕ)
  deriving Inhabited
def r10PhysicalRows (s : Fin 39) : List R10Desc :=
  match s.val with
  | 0 => [.unit 0 0,.unit 1 1,.unit 2 2,.unit 3 3,.unit 4 4,.unit 5 5,.unit 6 6,.unit 316 316,.unit 317 316,.unit 318 316,.unit 319 316,.unit 320 316,.unit 321 316,.unit 322 316,.unit 323 316,.unit 324 316,.unit 325 316,.unit 326 316,.unit 327 316,.unit 328 316,.unit 329 316,.unit 288 288,.unit 284 288,.unit 285 288,.unit 286 288,.unit 287 288,.unit 289 288]
  | 1 => [.unit 7 7,.unit 8 8,.unit 9 9,.unit 10 10,.unit 11 11,.unit 12 12,.unit 13 13,.unit 317 317,.unit 316 317,.unit 318 317,.unit 319 317,.unit 320 317,.unit 321 317,.unit 322 317,.unit 323 317,.unit 324 317,.unit 325 317,.unit 326 317,.unit 327 317,.unit 328 317,.unit 329 317,.unit 289 289,.unit 284 289,.unit 285 289,.unit 286 289,.unit 287 289,.unit 288 289]
  | 2 => [.unit 14 14,.unit 15 15,.unit 16 16,.unit 17 17,.unit 18 18,.unit 19 19,.unit 20 20,.unit 318 318,.unit 316 318,.unit 317 318,.unit 319 318,.unit 320 318,.unit 321 318,.unit 322 318,.unit 323 318,.unit 324 318,.unit 325 318,.unit 326 318,.unit 327 318,.unit 328 318,.unit 329 318,.unit 298 298,.combo 7 8 8 298,.combo 7 8 9 298,.combo 7 8 10 298,.combo 7 8 11 298,.combo 7 8 12 298]
  | 3 => [.unit 21 21,.unit 22 22,.unit 23 23,.unit 24 24,.unit 25 25,.unit 26 26,.unit 27 27,.unit 28 28,.unit 319 319,.unit 316 319,.unit 317 319,.unit 318 319,.unit 320 319,.unit 321 319,.unit 322 319,.unit 323 319,.unit 324 319,.unit 325 319,.unit 326 319,.unit 327 319,.unit 328 319,.unit 329 319,.unit 300 300,.unit 298 300,.combo 7 10 10 300,.combo 7 10 11 300,.combo 7 10 12 300]
  | 4 => [.unit 29 29,.unit 30 30,.unit 31 31,.unit 32 32,.unit 33 33,.unit 34 34,.unit 35 35,.unit 36 36,.unit 320 320,.unit 316 320,.unit 317 320,.unit 318 320,.unit 319 320,.unit 321 320,.unit 322 320,.unit 323 320,.unit 324 320,.unit 325 320,.unit 326 320,.unit 327 320,.unit 328 320,.unit 329 320,.unit 301 301,.unit 298 301,.unit 300 301,.combo 7 11 11 301,.combo 7 11 12 301]
  | 5 => [.unit 37 37,.unit 38 38,.unit 39 39,.unit 40 40,.unit 41 41,.unit 42 42,.unit 43 43,.unit 44 44,.unit 45 45,.unit 46 46,.unit 47 47,.unit 321 321,.unit 316 321,.unit 317 321,.unit 318 321,.unit 319 321,.unit 320 321,.unit 322 321,.unit 323 321,.unit 324 321,.unit 325 321,.unit 326 321,.unit 327 321,.unit 328 321,.unit 329 321,.unit 299 299,.unit 298 299]
  | 6 => [.unit 48 48,.unit 49 49,.unit 50 50,.unit 51 51,.unit 52 52,.unit 53 53,.unit 54 54,.unit 55 55,.unit 56 56,.unit 57 57,.unit 58 58,.unit 59 59,.unit 322 322,.unit 316 322,.unit 317 322,.unit 318 322,.unit 319 322,.unit 320 322,.unit 321 322,.unit 323 322,.unit 324 322,.unit 325 322,.unit 326 322,.unit 327 322,.unit 328 322,.unit 329 322,.unit 276 276]
  | 7 => [.unit 60 60,.unit 61 61,.unit 62 62,.unit 63 63,.unit 64 64,.unit 65 65,.unit 66 66,.unit 67 67,.unit 68 68,.unit 69 69,.unit 70 70,.unit 71 71,.unit 323 323,.unit 316 323,.unit 317 323,.unit 318 323,.unit 319 323,.unit 320 323,.unit 321 323,.unit 322 323,.unit 324 323,.unit 325 323,.unit 326 323,.unit 327 323,.unit 328 323,.unit 329 323,.unit 277 277]
  | 8 => [.unit 72 72,.unit 73 73,.unit 74 74,.unit 75 75,.unit 76 76,.unit 77 77,.unit 78 78,.unit 79 79,.unit 80 80,.unit 81 81,.unit 82 82,.unit 83 83,.unit 324 324,.unit 316 324,.unit 317 324,.unit 318 324,.unit 319 324,.unit 320 324,.unit 321 324,.unit 322 324,.unit 323 324,.unit 325 324,.unit 326 324,.unit 327 324,.unit 328 324,.unit 329 324,.unit 278 278]
  | 9 => [.unit 84 84,.unit 85 85,.unit 86 86,.unit 87 87,.unit 88 88,.unit 89 89,.unit 90 90,.unit 91 91,.unit 92 92,.unit 93 93,.unit 94 94,.unit 95 95,.unit 325 325,.unit 316 325,.unit 317 325,.unit 318 325,.unit 319 325,.unit 320 325,.unit 321 325,.unit 322 325,.unit 323 325,.unit 324 325,.unit 326 325,.unit 327 325,.unit 328 325,.unit 329 325,.unit 279 279]
  | 10 => [.unit 96 96,.unit 97 97,.unit 98 98,.unit 99 99,.unit 100 100,.unit 101 101,.unit 102 102,.unit 103 103,.unit 104 104,.unit 105 105,.unit 106 106,.unit 107 107,.unit 326 326,.unit 316 326,.unit 317 326,.unit 318 326,.unit 319 326,.unit 320 326,.unit 321 326,.unit 322 326,.unit 323 326,.unit 324 326,.unit 325 326,.unit 327 326,.unit 328 326,.unit 329 326,.unit 280 280]
  | 11 => [.unit 108 108,.unit 109 109,.unit 110 110,.unit 111 111,.unit 112 112,.unit 113 113,.unit 114 114,.unit 115 115,.unit 116 116,.unit 117 117,.unit 118 118,.unit 119 119,.unit 327 327,.unit 316 327,.unit 317 327,.unit 318 327,.unit 319 327,.unit 320 327,.unit 321 327,.unit 322 327,.unit 323 327,.unit 324 327,.unit 325 327,.unit 326 327,.unit 328 327,.unit 329 327,.unit 281 281]
  | 12 => [.unit 120 120,.unit 121 121,.unit 122 122,.unit 123 123,.unit 124 124,.unit 125 125,.unit 126 126,.unit 127 127,.unit 128 128,.unit 129 129,.unit 130 130,.unit 131 131,.unit 328 328,.unit 316 328,.unit 317 328,.unit 318 328,.unit 319 328,.unit 320 328,.unit 321 328,.unit 322 328,.unit 323 328,.unit 324 328,.unit 325 328,.unit 326 328,.unit 327 328,.unit 329 328,.unit 282 282]
  | 13 => [.unit 132 132,.unit 133 133,.unit 134 134,.unit 135 135,.unit 136 136,.unit 137 137,.unit 138 138,.unit 139 139,.unit 140 140,.unit 141 141,.unit 142 142,.unit 143 143,.unit 329 329,.unit 316 329,.unit 317 329,.unit 318 329,.unit 319 329,.unit 320 329,.unit 321 329,.unit 322 329,.unit 323 329,.unit 324 329,.unit 325 329,.unit 326 329,.unit 327 329,.unit 328 329,.unit 283 283]
  | 14 => [.unit 144 144,.unit 145 145,.unit 146 146,.unit 147 147,.unit 148 148,.unit 149 149,.unit 150 150,.unit 151 151,.unit 152 152,.unit 153 153,.unit 154 154,.unit 155 155,.unit 330 330,.unit 316 330,.unit 317 330,.unit 318 330,.unit 319 330,.unit 320 330,.unit 321 330,.unit 322 330,.unit 323 330,.unit 324 330,.unit 325 330,.unit 326 330,.unit 327 330,.unit 328 330,.unit 290 290]
  | 15 => [.unit 156 156,.unit 157 157,.unit 158 158,.unit 159 159,.unit 160 160,.unit 161 161,.unit 162 162,.unit 163 163,.unit 164 164,.unit 165 165,.unit 166 166,.unit 167 167,.unit 331 331,.unit 316 331,.unit 317 331,.unit 318 331,.unit 319 331,.unit 320 331,.unit 321 331,.unit 322 331,.unit 323 331,.unit 324 331,.unit 325 331,.unit 326 331,.unit 327 331,.unit 328 331,.unit 291 291]
  | 16 => [.unit 168 168,.unit 169 169,.unit 170 170,.unit 171 171,.unit 172 172,.unit 173 173,.unit 174 174,.unit 175 175,.unit 176 176,.unit 177 177,.unit 178 178,.unit 179 179,.unit 332 332,.unit 316 332,.unit 317 332,.unit 318 332,.unit 319 332,.unit 320 332,.unit 321 332,.unit 322 332,.unit 323 332,.unit 324 332,.unit 325 332,.unit 326 332,.unit 327 332,.unit 328 332,.unit 292 292]
  | 17 => [.unit 180 180,.unit 181 181,.unit 182 182,.unit 183 183,.unit 184 184,.unit 185 185,.unit 186 186,.unit 187 187,.unit 188 188,.unit 189 189,.unit 190 190,.unit 191 191,.unit 333 333,.unit 316 333,.unit 317 333,.unit 318 333,.unit 319 333,.unit 320 333,.unit 321 333,.unit 322 333,.unit 323 333,.unit 324 333,.unit 325 333,.unit 326 333,.unit 327 333,.unit 328 333,.unit 293 293]
  | 18 => [.unit 192 192,.unit 193 193,.unit 194 194,.unit 195 195,.unit 196 196,.unit 197 197,.unit 198 198,.unit 199 199,.unit 200 200,.unit 201 201,.unit 202 202,.unit 203 203,.unit 334 334,.unit 316 334,.unit 317 334,.unit 318 334,.unit 319 334,.unit 320 334,.unit 321 334,.unit 322 334,.unit 323 334,.unit 324 334,.unit 325 334,.unit 326 334,.unit 327 334,.unit 328 334,.unit 294 294]
  | 19 => [.unit 204 204,.unit 205 205,.unit 206 206,.unit 207 207,.unit 208 208,.unit 209 209,.unit 210 210,.unit 211 211,.unit 212 212,.unit 213 213,.unit 214 214,.unit 215 215,.unit 335 335,.unit 316 335,.unit 317 335,.unit 318 335,.unit 319 335,.unit 320 335,.unit 321 335,.unit 322 335,.unit 323 335,.unit 324 335,.unit 325 335,.unit 326 335,.unit 327 335,.unit 328 335,.unit 295 295]
  | 20 => [.unit 216 216,.unit 217 217,.unit 218 218,.unit 219 219,.unit 220 220,.unit 221 221,.unit 222 222,.unit 223 223,.unit 224 224,.unit 225 225,.unit 226 226,.unit 227 227,.unit 336 336,.unit 316 336,.unit 317 336,.unit 318 336,.unit 319 336,.unit 320 336,.unit 321 336,.unit 322 336,.unit 323 336,.unit 324 336,.unit 325 336,.unit 326 336,.unit 327 336,.unit 328 336,.unit 296 296]
  | 21 => [.unit 228 228,.unit 229 229,.unit 230 230,.unit 231 231,.unit 232 232,.unit 233 233,.unit 234 234,.unit 235 235,.unit 236 236,.unit 237 237,.unit 238 238,.unit 239 239,.unit 337 337,.unit 316 337,.unit 317 337,.unit 318 337,.unit 319 337,.unit 320 337,.unit 321 337,.unit 322 337,.unit 323 337,.unit 324 337,.unit 325 337,.unit 326 337,.unit 327 337,.unit 328 337,.unit 297 297]
  | 22 => [.unit 240 240,.unit 241 241,.unit 242 242,.unit 243 243,.unit 244 244,.unit 245 245,.unit 246 246,.unit 247 247,.unit 248 248,.unit 249 249,.unit 250 250,.unit 251 251,.unit 252 252,.unit 338 338,.unit 316 338,.unit 317 338,.unit 318 338,.unit 319 338,.unit 320 338,.unit 321 338,.unit 322 338,.unit 323 338,.unit 324 338,.unit 325 338,.unit 326 338,.unit 327 338,.unit 328 338]
  | 23 => [.unit 253 253,.unit 254 254,.unit 255 255,.unit 256 256,.unit 257 257,.unit 258 258,.unit 259 259,.unit 260 260,.unit 261 261,.unit 262 262,.unit 263 263,.unit 264 264,.unit 265 265,.unit 339 339,.unit 316 339,.unit 317 339,.unit 318 339,.unit 319 339,.unit 320 339,.unit 321 339,.unit 322 339,.unit 323 339,.unit 324 339,.unit 325 339,.unit 326 339,.unit 327 339,.unit 328 339]
  | 24 => [.unit 266 266,.unit 267 267,.unit 268 268,.unit 269 269,.unit 270 270,.unit 271 271,.unit 272 272,.unit 273 273,.unit 274 274,.unit 275 275,.unit 302 302,.unit 303 303,.unit 304 304,.unit 340 340,.unit 316 340,.unit 317 340,.unit 318 340,.unit 319 340,.unit 320 340,.unit 321 340,.unit 322 340,.unit 323 340,.unit 324 340,.unit 325 340,.unit 326 340,.unit 327 340,.unit 328 340]
  | 25 => [.unit 305 305,.unit 306 306,.unit 307 307,.unit 308 308,.unit 309 309,.unit 310 310,.unit 311 311,.unit 312 312,.unit 313 313,.unit 314 314,.unit 315 315,.unit 434 434,.unit 435 435,.unit 341 341,.unit 316 341,.unit 317 341,.unit 318 341,.unit 319 341,.unit 320 341,.unit 321 341,.unit 322 341,.unit 323 341,.unit 324 341,.unit 325 341,.unit 326 341,.unit 327 341,.unit 328 341]
  | 26 => [.unit 436 436,.unit 437 437,.unit 438 438,.unit 439 439,.unit 440 440,.unit 441 441,.unit 442 442,.unit 443 443,.unit 444 444,.unit 445 445,.unit 446 446,.unit 447 447,.unit 448 448,.unit 342 342,.combo 8 0 0 342,.combo 8 0 1 342,.combo 8 0 2 342,.combo 8 0 3 342,.combo 8 0 4 342,.combo 8 0 5 342,.combo 8 0 6 342,.combo 8 0 7 342,.combo 8 0 8 342,.combo 8 0 9 342,.combo 8 0 10 342,.combo 8 0 11 342,.combo 8 0 12 342]
  | 27 => [.unit 449 449,.unit 450 450,.unit 451 451,.unit 452 452,.unit 453 453,.unit 454 454,.unit 455 455,.unit 456 456,.unit 457 457,.unit 458 458,.unit 459 459,.unit 460 460,.unit 461 461,.unit 343 343,.unit 342 343,.combo 8 1 1 343,.combo 8 1 2 343,.combo 8 1 3 343,.combo 8 1 4 343,.combo 8 1 5 343,.combo 8 1 6 343,.combo 8 1 7 343,.combo 8 1 8 343,.combo 8 1 9 343,.combo 8 1 10 343,.combo 8 1 11 343,.combo 8 1 12 343]
  | 28 => [.unit 462 462,.unit 463 463,.unit 464 464,.unit 465 465,.unit 466 466,.unit 467 467,.unit 468 468,.unit 469 469,.unit 470 470,.unit 471 471,.unit 472 472,.unit 473 473,.unit 474 474,.unit 344 344,.unit 342 344,.unit 343 344,.combo 8 2 2 344,.combo 8 2 3 344,.combo 8 2 4 344,.combo 8 2 5 344,.combo 8 2 6 344,.combo 8 2 7 344,.combo 8 2 8 344,.combo 8 2 9 344,.combo 8 2 10 344,.combo 8 2 11 344,.combo 8 2 12 344]
  | 29 => [.unit 475 475,.unit 476 476,.unit 477 477,.unit 478 478,.unit 479 479,.unit 480 480,.unit 481 481,.unit 482 482,.unit 483 483,.unit 484 484,.unit 485 485,.unit 486 486,.unit 487 487,.unit 345 345,.unit 342 345,.unit 343 345,.unit 344 345,.combo 8 3 3 345,.combo 8 3 4 345,.combo 8 3 5 345,.combo 8 3 6 345,.combo 8 3 7 345,.combo 8 3 8 345,.combo 8 3 9 345,.combo 8 3 10 345,.combo 8 3 11 345,.combo 8 3 12 345]
  | 30 => [.unit 488 488,.unit 489 489,.unit 490 490,.unit 491 491,.unit 492 492,.unit 493 493,.unit 494 494,.unit 495 495,.unit 496 496,.unit 497 497,.unit 498 498,.unit 499 499,.unit 500 500,.unit 346 346,.unit 342 346,.unit 343 346,.unit 344 346,.unit 345 346,.combo 8 4 4 346,.combo 8 4 5 346,.combo 8 4 6 346,.combo 8 4 7 346,.combo 8 4 8 346,.combo 8 4 9 346,.combo 8 4 10 346,.combo 8 4 11 346,.combo 8 4 12 346]
  | 31 => [.unit 501 501,.unit 502 502,.unit 503 503,.unit 504 504,.unit 505 505,.unit 506 506,.unit 507 507,.unit 508 508,.unit 509 509,.unit 510 510,.unit 511 511,.unit 512 512,.unit 513 513,.unit 347 347,.unit 342 347,.unit 343 347,.unit 344 347,.unit 345 347,.unit 346 347,.combo 8 5 5 347,.combo 8 5 6 347,.combo 8 5 7 347,.combo 8 5 8 347,.combo 8 5 9 347,.combo 8 5 10 347,.combo 8 5 11 347,.combo 8 5 12 347]
  | 32 => [.unit 514 514,.unit 515 515,.unit 516 516,.unit 517 517,.unit 518 518,.unit 519 519,.unit 520 520,.unit 521 521,.unit 522 522,.unit 523 523,.unit 524 524,.unit 525 525,.unit 526 526,.unit 348 348,.unit 342 348,.unit 343 348,.unit 344 348,.unit 345 348,.unit 346 348,.unit 347 348,.combo 8 6 6 348,.combo 8 6 7 348,.combo 8 6 8 348,.combo 8 6 9 348,.combo 8 6 10 348,.combo 8 6 11 348,.combo 8 6 12 348]
  | 33 => [.unit 527 527,.unit 528 528,.unit 529 529,.unit 530 530,.unit 531 531,.unit 532 532,.unit 533 533,.unit 534 534,.unit 535 535,.unit 536 536,.unit 537 537,.unit 538 538,.unit 539 539,.unit 349 349,.unit 342 349,.unit 343 349,.unit 344 349,.unit 345 349,.unit 346 349,.unit 347 349,.unit 348 349,.combo 8 7 7 349,.combo 8 7 8 349,.combo 8 7 9 349,.combo 8 7 10 349,.combo 8 7 11 349,.combo 8 7 12 349]
  | 34 => [.unit 540 540,.unit 541 541,.unit 542 542,.unit 543 543,.unit 544 544,.unit 545 545,.unit 546 546,.unit 547 547,.unit 548 548,.unit 549 549,.unit 550 550,.unit 551 551,.unit 552 552,.unit 350 350,.unit 342 350,.unit 343 350,.unit 344 350,.unit 345 350,.unit 346 350,.unit 347 350,.unit 348 350,.unit 349 350,.combo 8 8 8 350,.combo 8 8 9 350,.combo 8 8 10 350,.combo 8 8 11 350,.combo 8 8 12 350]
  | 35 => [.unit 553 553,.unit 554 554,.unit 555 555,.unit 556 556,.unit 557 557,.unit 558 558,.unit 559 559,.unit 560 560,.unit 561 561,.unit 353 353,.unit 342 353,.unit 343 353,.unit 344 353,.unit 345 353,.unit 346 353,.unit 347 353,.unit 348 353,.unit 349 353,.unit 350 353,.combo 8 11 11 353,.combo 8 11 12 353,.unit 286 286,.unit 284 286,.unit 285 286,.unit 287 286,.unit 288 286,.unit 289 286]
  | 36 => [.unit 562 562,.unit 563 563,.unit 564 564,.unit 565 565,.unit 566 566,.unit 567 567,.unit 568 568,.unit 569 569,.unit 570 570,.unit 354 354,.unit 342 354,.unit 343 354,.unit 344 354,.unit 345 354,.unit 346 354,.unit 347 354,.unit 348 354,.unit 349 354,.unit 350 354,.unit 353 354,.combo 8 12 12 354,.unit 287 287,.unit 284 287,.unit 285 287,.unit 286 287,.unit 288 287,.unit 289 287]
  | 37 => [.unit 571 571,.unit 572 572,.unit 573 573,.unit 574 574,.unit 575 575,.unit 576 576,.unit 577 577,.unit 578 578,.unit 579 579,.unit 580 580,.unit 581 581,.unit 351 351,.unit 342 351,.unit 343 351,.unit 344 351,.unit 345 351,.unit 346 351,.unit 347 351,.unit 348 351,.unit 349 351,.unit 350 351,.unit 284 284,.unit 285 284,.unit 286 284,.unit 287 284,.unit 288 284,.unit 289 284]
  | 38 => [.unit 582 582,.unit 583 583,.unit 584 584,.unit 585 585,.unit 586 586,.unit 587 587,.unit 588 588,.unit 589 589,.unit 590 590,.unit 591 591,.unit 592 592,.unit 352 352,.unit 342 352,.unit 343 352,.unit 344 352,.unit 345 352,.unit 346 352,.unit 347 352,.unit 348 352,.unit 349 352,.unit 350 352,.unit 285 285,.unit 284 285,.unit 286 285,.unit 287 285,.unit 288 285,.unit 289 285]
  | _ => []

def R10Desc.third : R10Desc → ℕ
  | .unit _ e | .combo _ _ _ e => e

def R10Desc.valid : R10Desc → Prop
  | .unit m e => m<593 ∧ e<593 ∧ r10UnitRule m e
  | .combo i t k e => t≤k ∧ k<13 ∧ e<593 ∧
      ((i=7 ∧ t<12 ∧ e=290+t ∧ (54533888 : ℕ).testBit (14+t)=true) ∨
       (i=8 ∧ e=342+t ∧ (103079215104 : ℕ).testBit (26+t)=false))

instance (r : R10Desc) : Decidable r.valid := by cases r <;> unfold R10Desc.valid <;> infer_instance

set_option maxHeartbeats 4000000 in
theorem r10PhysicalChecks (s : Fin 39) :
    (r10PhysicalRows s).length=27 ∧ (r10PhysicalRows s).all (fun r => decide r.valid)=true := by
  fin_cases s <;> decide +kernel

def r10PhysicalRow (s : Fin 39) (j : Fin 27) : R10Desc :=
  (r10PhysicalRows s)[j.val]'(Nat.lt_of_lt_of_eq j.isLt (r10PhysicalChecks s).1.symm)

theorem r10PhysicalRow_valid (s : Fin 39) (j : Fin 27) :
    (r10PhysicalRow s j).valid :=
  of_decide_eq_true (List.all_eq_true.mp (r10PhysicalChecks s).2 _
    (List.getElem_mem (Nat.lt_of_lt_of_eq j.isLt (r10PhysicalChecks s).1.symm)))

theorem R10Desc.third_lt (r : R10Desc) (h : r.valid) : r.third<593 := by
  cases r with
  | unit m e => exact h.2.1
  | combo i t k e => exact h.2.2.1

def r10PhysicalThird (s : Fin 39) (j : Fin 27) : Fin 593 :=
  ⟨(r10PhysicalRow s j).third, (r10PhysicalRow s j).third_lt (r10PhysicalRow_valid s j)⟩

#print axioms r10PhysicalChecks
#print axioms r10PhysicalThird
end
end RectangularH3.SmallWide.Split181

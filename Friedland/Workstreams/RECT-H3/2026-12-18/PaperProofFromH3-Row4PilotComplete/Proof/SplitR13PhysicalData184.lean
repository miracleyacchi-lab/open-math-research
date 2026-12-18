import SplitR13Recognize184

namespace RectangularH3.SmallWide.Split184
noncomputable section

inductive R13Desc where
  | unit (middle third : ℕ)
  | combo (owner offset frame third : ℕ)
  deriving Inhabited

def r13PhysicalRows (s : Fin 39) : List R13Desc :=
  match s.val with
  | 0 => [.unit 0 0,.unit 1 1,.unit 2 2,.unit 3 3,.unit 4 4,.unit 5 5,.unit 6 6,.unit 7 7,.unit 8 8,.unit 9 9,.unit 10 10,.unit 434 434,.unit 435 434,.unit 436 434,.unit 437 434,.unit 438 434,.unit 439 434,.unit 440 434,.unit 441 434,.unit 442 434,.unit 443 434,.unit 444 434,.unit 445 434,.unit 446 434,.unit 447 434,.unit 415 415]
  | 1 => [.unit 11 11,.unit 12 12,.unit 13 13,.unit 14 14,.unit 15 15,.unit 16 16,.unit 17 17,.unit 18 18,.unit 19 19,.unit 20 20,.unit 21 21,.unit 435 435,.unit 434 435,.unit 436 435,.unit 437 435,.unit 438 435,.unit 439 435,.unit 440 435,.unit 441 435,.unit 442 435,.unit 443 435,.unit 444 435,.unit 445 435,.unit 446 435,.unit 447 435,.unit 416 416]
  | 2 => [.unit 22 22,.unit 23 23,.unit 24 24,.unit 25 25,.unit 26 26,.unit 27 27,.unit 28 28,.unit 29 29,.unit 30 30,.unit 31 31,.unit 32 32,.unit 436 436,.unit 434 436,.unit 435 436,.unit 437 436,.unit 438 436,.unit 439 436,.unit 440 436,.unit 441 436,.unit 442 436,.unit 443 436,.unit 444 436,.unit 445 436,.unit 446 436,.unit 447 436,.unit 417 417]
  | 3 => [.unit 33 33,.unit 34 34,.unit 35 35,.unit 36 36,.unit 37 37,.unit 38 38,.unit 39 39,.unit 40 40,.unit 41 41,.unit 42 42,.unit 43 43,.unit 437 437,.unit 434 437,.unit 435 437,.unit 436 437,.unit 438 437,.unit 439 437,.unit 440 437,.unit 441 437,.unit 442 437,.unit 443 437,.unit 444 437,.unit 445 437,.unit 446 437,.unit 447 437,.unit 418 418]
  | 4 => [.unit 44 44,.unit 45 45,.unit 46 46,.unit 47 47,.unit 48 48,.unit 49 49,.unit 50 50,.unit 51 51,.unit 52 52,.unit 53 53,.unit 54 54,.unit 438 438,.unit 434 438,.unit 435 438,.unit 436 438,.unit 437 438,.unit 439 438,.unit 440 438,.unit 441 438,.unit 442 438,.unit 443 438,.unit 444 438,.unit 445 438,.unit 446 438,.unit 447 438,.unit 419 419]
  | 5 => [.unit 55 55,.unit 56 56,.unit 57 57,.unit 58 58,.unit 59 59,.unit 60 60,.unit 61 61,.unit 62 62,.unit 63 63,.unit 64 64,.unit 65 65,.unit 439 439,.unit 434 439,.unit 435 439,.unit 436 439,.unit 437 439,.unit 438 439,.unit 440 439,.unit 441 439,.unit 442 439,.unit 443 439,.unit 444 439,.unit 445 439,.unit 446 439,.unit 447 439,.unit 420 420]
  | 6 => [.unit 66 66,.unit 67 67,.unit 68 68,.unit 69 69,.unit 70 70,.unit 71 71,.unit 72 72,.unit 73 73,.unit 74 74,.unit 75 75,.unit 76 76,.unit 440 440,.unit 434 440,.unit 435 440,.unit 436 440,.unit 437 440,.unit 438 440,.unit 439 440,.unit 441 440,.unit 442 440,.unit 443 440,.unit 444 440,.unit 445 440,.unit 446 440,.unit 447 440,.unit 421 421]
  | 7 => [.unit 77 77,.unit 78 78,.unit 79 79,.unit 80 80,.unit 81 81,.unit 82 82,.unit 83 83,.unit 84 84,.unit 85 85,.unit 86 86,.unit 87 87,.unit 441 441,.unit 434 441,.unit 435 441,.unit 436 441,.unit 437 441,.unit 438 441,.unit 439 441,.unit 440 441,.unit 442 441,.unit 443 441,.unit 444 441,.unit 445 441,.unit 446 441,.unit 447 441,.unit 422 422]
  | 8 => [.unit 88 88,.unit 89 89,.unit 90 90,.unit 91 91,.unit 92 92,.unit 93 93,.unit 94 94,.unit 95 95,.unit 96 96,.unit 97 97,.unit 98 98,.unit 442 442,.unit 434 442,.unit 435 442,.unit 436 442,.unit 437 442,.unit 438 442,.unit 439 442,.unit 440 442,.unit 441 442,.unit 443 442,.unit 444 442,.unit 445 442,.unit 446 442,.unit 447 442,.unit 423 423]
  | 9 => [.unit 99 99,.unit 100 100,.unit 101 101,.unit 102 102,.unit 103 103,.unit 104 104,.unit 105 105,.unit 106 106,.unit 107 107,.unit 108 108,.unit 109 109,.unit 443 443,.unit 434 443,.unit 435 443,.unit 436 443,.unit 437 443,.unit 438 443,.unit 439 443,.unit 440 443,.unit 441 443,.unit 442 443,.unit 444 443,.unit 445 443,.unit 446 443,.unit 447 443,.unit 424 424]
  | 10 => [.unit 110 110,.unit 111 111,.unit 112 112,.unit 113 113,.unit 114 114,.unit 115 115,.unit 116 116,.unit 117 117,.unit 118 118,.unit 119 119,.unit 120 120,.unit 448 448,.combo 11 0 0 448,.combo 11 0 1 448,.combo 11 0 2 448,.combo 11 0 3 448,.combo 11 0 4 448,.combo 11 0 5 448,.combo 11 0 6 448,.combo 11 0 7 448,.combo 11 0 8 448,.combo 11 0 9 448,.combo 11 0 10 448,.combo 11 0 11 448,.combo 11 0 12 448,.unit 425 425]
  | 11 => [.unit 121 121,.unit 122 122,.unit 123 123,.unit 124 124,.unit 125 125,.unit 126 126,.unit 127 127,.unit 128 128,.unit 129 129,.unit 130 130,.unit 131 131,.unit 449 449,.unit 448 449,.combo 11 1 1 449,.combo 11 1 2 449,.combo 11 1 3 449,.combo 11 1 4 449,.combo 11 1 5 449,.combo 11 1 6 449,.combo 11 1 7 449,.combo 11 1 8 449,.combo 11 1 9 449,.combo 11 1 10 449,.combo 11 1 11 449,.combo 11 1 12 449,.unit 426 426]
  | 12 => [.unit 132 132,.unit 133 133,.unit 134 134,.unit 135 135,.unit 136 136,.unit 137 137,.unit 138 138,.unit 139 139,.unit 140 140,.unit 141 141,.unit 142 142,.unit 450 450,.unit 448 450,.unit 449 450,.combo 11 2 2 450,.combo 11 2 3 450,.combo 11 2 4 450,.combo 11 2 5 450,.combo 11 2 6 450,.combo 11 2 7 450,.combo 11 2 8 450,.combo 11 2 9 450,.combo 11 2 10 450,.combo 11 2 11 450,.combo 11 2 12 450,.unit 427 427]
  | 13 => [.unit 143 143,.unit 144 144,.unit 145 145,.unit 146 146,.unit 147 147,.unit 148 148,.unit 149 149,.unit 150 150,.unit 151 151,.unit 152 152,.unit 153 153,.unit 451 451,.unit 448 451,.unit 449 451,.unit 450 451,.combo 11 3 3 451,.combo 11 3 4 451,.combo 11 3 5 451,.combo 11 3 6 451,.combo 11 3 7 451,.combo 11 3 8 451,.combo 11 3 9 451,.combo 11 3 10 451,.combo 11 3 11 451,.combo 11 3 12 451,.unit 428 428]
  | 14 => [.unit 154 154,.unit 155 155,.unit 156 156,.unit 157 157,.unit 158 158,.unit 159 159,.unit 160 160,.unit 161 161,.unit 162 162,.unit 163 163,.unit 164 164,.unit 452 452,.unit 448 452,.unit 449 452,.unit 450 452,.unit 451 452,.combo 11 4 4 452,.combo 11 4 5 452,.combo 11 4 6 452,.combo 11 4 7 452,.combo 11 4 8 452,.combo 11 4 9 452,.combo 11 4 10 452,.combo 11 4 11 452,.combo 11 4 12 452,.unit 429 429]
  | 15 => [.unit 165 165,.unit 166 166,.unit 167 167,.unit 168 168,.unit 169 169,.unit 170 170,.unit 171 171,.unit 172 172,.unit 173 173,.unit 174 174,.unit 175 175,.unit 453 453,.unit 448 453,.unit 449 453,.unit 450 453,.unit 451 453,.unit 452 453,.combo 11 5 5 453,.combo 11 5 6 453,.combo 11 5 7 453,.combo 11 5 8 453,.combo 11 5 9 453,.combo 11 5 10 453,.combo 11 5 11 453,.combo 11 5 12 453,.unit 430 430]
  | 16 => [.unit 176 176,.unit 177 177,.unit 178 178,.unit 179 179,.unit 180 180,.unit 181 181,.unit 182 182,.unit 183 183,.unit 184 184,.unit 185 185,.unit 186 186,.unit 454 454,.unit 448 454,.unit 449 454,.unit 450 454,.unit 451 454,.unit 452 454,.unit 453 454,.combo 11 6 6 454,.combo 11 6 7 454,.combo 11 6 8 454,.combo 11 6 9 454,.combo 11 6 10 454,.combo 11 6 11 454,.combo 11 6 12 454,.unit 431 431]
  | 17 => [.unit 187 187,.unit 188 188,.unit 189 189,.unit 190 190,.unit 191 191,.unit 192 192,.unit 193 193,.unit 194 194,.unit 195 195,.unit 196 196,.unit 197 197,.unit 455 455,.unit 448 455,.unit 449 455,.unit 450 455,.unit 451 455,.unit 452 455,.unit 453 455,.unit 454 455,.combo 11 7 7 455,.combo 11 7 8 455,.combo 11 7 9 455,.combo 11 7 10 455,.combo 11 7 11 455,.combo 11 7 12 455,.unit 432 432]
  | 18 => [.unit 198 198,.unit 199 199,.unit 200 200,.unit 201 201,.unit 202 202,.unit 203 203,.unit 204 204,.unit 205 205,.unit 206 206,.unit 207 207,.unit 208 208,.unit 456 456,.unit 448 456,.unit 449 456,.unit 450 456,.unit 451 456,.unit 452 456,.unit 453 456,.unit 454 456,.unit 455 456,.combo 11 8 8 456,.combo 11 8 9 456,.combo 11 8 10 456,.combo 11 8 11 456,.combo 11 8 12 456,.unit 433 433]
  | 19 => [.unit 209 209,.unit 210 210,.unit 211 211,.unit 212 212,.unit 213 213,.unit 214 214,.unit 215 215,.unit 216 216,.unit 217 217,.unit 218 218,.unit 219 219,.unit 220 220,.unit 458 458,.unit 448 458,.unit 449 458,.unit 450 458,.unit 451 458,.unit 452 458,.unit 453 458,.unit 454 458,.unit 455 458,.unit 456 458,.combo 11 10 10 458,.combo 11 10 11 458,.combo 11 10 12 458,.unit 414 414]
  | 20 => [.unit 221 221,.unit 222 222,.unit 223 223,.unit 224 224,.unit 225 225,.unit 226 226,.unit 227 227,.unit 228 228,.unit 229 229,.unit 230 230,.unit 231 231,.unit 232 232,.unit 233 233,.unit 234 234,.unit 444 444,.unit 434 444,.unit 435 444,.unit 436 444,.unit 437 444,.unit 438 444,.unit 439 444,.unit 440 444,.unit 441 444,.unit 442 444,.unit 443 444,.unit 409 409]
  | 21 => [.unit 235 235,.unit 236 236,.unit 237 237,.unit 238 238,.unit 239 239,.unit 240 240,.unit 241 241,.unit 242 242,.unit 243 243,.unit 244 244,.unit 245 245,.unit 246 246,.unit 247 247,.unit 248 248,.unit 445 445,.unit 434 445,.unit 435 445,.unit 436 445,.unit 437 445,.unit 438 445,.unit 439 445,.unit 440 445,.unit 441 445,.unit 442 445,.unit 443 445,.unit 410 410]
  | 22 => [.unit 249 249,.unit 250 250,.unit 251 251,.unit 252 252,.unit 253 253,.unit 254 254,.unit 255 255,.unit 256 256,.unit 257 257,.unit 258 258,.unit 259 259,.unit 260 260,.unit 261 261,.unit 262 262,.unit 446 446,.unit 434 446,.unit 435 446,.unit 436 446,.unit 437 446,.unit 438 446,.unit 439 446,.unit 440 446,.unit 441 446,.unit 442 446,.unit 443 446,.unit 411 411]
  | 23 => [.unit 263 263,.unit 264 264,.unit 265 265,.unit 266 266,.unit 267 267,.unit 268 268,.unit 269 269,.unit 270 270,.unit 271 271,.unit 272 272,.unit 273 273,.unit 274 274,.unit 275 275,.unit 276 276,.unit 447 447,.unit 434 447,.unit 435 447,.unit 436 447,.unit 437 447,.unit 438 447,.unit 439 447,.unit 440 447,.unit 441 447,.unit 442 447,.unit 443 447,.unit 412 412]
  | 24 => [.unit 277 277,.unit 278 278,.unit 279 279,.unit 280 280,.unit 281 281,.unit 282 282,.unit 283 283,.unit 284 284,.unit 285 285,.unit 286 286,.unit 287 287,.unit 288 288,.unit 289 289,.unit 290 290,.unit 459 459,.unit 448 459,.unit 449 459,.unit 450 459,.unit 451 459,.unit 452 459,.unit 453 459,.unit 454 459,.unit 455 459,.unit 456 459,.unit 458 459,.unit 413 413]
  | 25 => [.unit 291 291,.unit 457 457,.unit 448 457,.unit 449 457,.unit 450 457,.unit 451 457,.unit 452 457,.unit 453 457,.unit 454 457,.unit 455 457,.unit 456 457,.unit 408 408,.unit 473 473,.unit 460 473,.unit 461 473,.unit 462 473,.unit 463 473,.unit 464 473,.unit 465 473,.unit 466 473,.unit 467 473,.unit 468 473,.unit 469 473,.unit 470 473,.unit 471 473,.unit 472 473]
  | 26 => [.unit 292 292,.unit 293 293,.unit 294 294,.unit 295 295,.unit 296 296,.unit 297 297,.unit 298 298,.unit 299 299,.unit 300 300,.unit 301 301,.unit 302 302,.unit 395 395,.unit 460 460,.unit 461 460,.unit 462 460,.unit 463 460,.unit 464 460,.unit 465 460,.unit 466 460,.unit 467 460,.unit 468 460,.unit 469 460,.unit 470 460,.unit 471 460,.unit 472 460,.unit 473 460]
  | 27 => [.unit 303 303,.unit 304 304,.unit 305 305,.unit 306 306,.unit 307 307,.unit 308 308,.unit 309 309,.unit 310 310,.unit 311 311,.unit 312 312,.unit 313 313,.unit 396 396,.unit 461 461,.unit 460 461,.unit 462 461,.unit 463 461,.unit 464 461,.unit 465 461,.unit 466 461,.unit 467 461,.unit 468 461,.unit 469 461,.unit 470 461,.unit 471 461,.unit 472 461,.unit 473 461]
  | 28 => [.unit 314 314,.unit 315 315,.unit 316 316,.unit 317 317,.unit 318 318,.unit 319 319,.unit 320 320,.unit 321 321,.unit 322 322,.unit 323 323,.unit 324 324,.unit 397 397,.unit 462 462,.unit 460 462,.unit 461 462,.unit 463 462,.unit 464 462,.unit 465 462,.unit 466 462,.unit 467 462,.unit 468 462,.unit 469 462,.unit 470 462,.unit 471 462,.unit 472 462,.unit 473 462]
  | 29 => [.unit 325 325,.unit 326 326,.unit 327 327,.unit 328 328,.unit 329 329,.unit 330 330,.unit 331 331,.unit 332 332,.unit 333 333,.unit 334 334,.unit 335 335,.unit 398 398,.unit 463 463,.unit 460 463,.unit 461 463,.unit 462 463,.unit 464 463,.unit 465 463,.unit 466 463,.unit 467 463,.unit 468 463,.unit 469 463,.unit 470 463,.unit 471 463,.unit 472 463,.unit 473 463]
  | 30 => [.unit 336 336,.unit 337 337,.unit 338 338,.unit 339 339,.unit 340 340,.unit 341 341,.unit 342 342,.unit 343 343,.unit 344 344,.unit 345 345,.unit 346 346,.unit 399 399,.unit 464 464,.unit 460 464,.unit 461 464,.unit 462 464,.unit 463 464,.unit 465 464,.unit 466 464,.unit 467 464,.unit 468 464,.unit 469 464,.unit 470 464,.unit 471 464,.unit 472 464,.unit 473 464]
  | 31 => [.unit 347 347,.unit 348 348,.unit 349 349,.unit 350 350,.unit 351 351,.unit 352 352,.unit 353 353,.unit 354 354,.unit 355 355,.unit 356 356,.unit 357 357,.unit 400 400,.unit 465 465,.unit 460 465,.unit 461 465,.unit 462 465,.unit 463 465,.unit 464 465,.unit 466 465,.unit 467 465,.unit 468 465,.unit 469 465,.unit 470 465,.unit 471 465,.unit 472 465,.unit 473 465]
  | 32 => [.unit 358 358,.unit 359 359,.unit 360 360,.unit 361 361,.unit 362 362,.unit 363 363,.unit 364 364,.unit 365 365,.unit 366 366,.unit 367 367,.unit 368 368,.unit 401 401,.unit 466 466,.unit 460 466,.unit 461 466,.unit 462 466,.unit 463 466,.unit 464 466,.unit 465 466,.unit 467 466,.unit 468 466,.unit 469 466,.unit 470 466,.unit 471 466,.unit 472 466,.unit 473 466]
  | 33 => [.unit 369 369,.unit 370 370,.unit 371 371,.unit 372 372,.unit 373 373,.unit 374 374,.unit 375 375,.unit 376 376,.unit 377 377,.unit 378 378,.unit 379 379,.unit 402 402,.unit 467 467,.unit 460 467,.unit 461 467,.unit 462 467,.unit 463 467,.unit 464 467,.unit 465 467,.unit 466 467,.unit 468 467,.unit 469 467,.unit 470 467,.unit 471 467,.unit 472 467,.unit 473 467]
  | 34 => [.unit 380 380,.unit 381 381,.unit 382 382,.unit 383 383,.unit 384 384,.unit 385 385,.unit 386 386,.unit 387 387,.unit 388 388,.unit 389 389,.unit 390 390,.unit 403 403,.unit 468 468,.unit 460 468,.unit 461 468,.unit 462 468,.unit 463 468,.unit 464 468,.unit 465 468,.unit 466 468,.unit 467 468,.unit 469 468,.unit 470 468,.unit 471 468,.unit 472 468,.unit 473 468]
  | 35 => [.unit 391 391,.unit 392 392,.unit 393 393,.unit 394 394,.unit 553 553,.unit 554 554,.unit 555 555,.unit 556 556,.unit 557 557,.unit 558 558,.unit 559 559,.unit 404 404,.unit 469 469,.unit 460 469,.unit 461 469,.unit 462 469,.unit 463 469,.unit 464 469,.unit 465 469,.unit 466 469,.unit 467 469,.unit 468 469,.unit 470 469,.unit 471 469,.unit 472 469,.unit 473 469]
  | 36 => [.unit 560 560,.unit 561 561,.unit 562 562,.unit 563 563,.unit 564 564,.unit 565 565,.unit 566 566,.unit 567 567,.unit 568 568,.unit 569 569,.unit 570 570,.unit 405 405,.unit 470 470,.unit 460 470,.unit 461 470,.unit 462 470,.unit 463 470,.unit 464 470,.unit 465 470,.unit 466 470,.unit 467 470,.unit 468 470,.unit 469 470,.unit 471 470,.unit 472 470,.unit 473 470]
  | 37 => [.unit 571 571,.unit 572 572,.unit 573 573,.unit 574 574,.unit 575 575,.unit 576 576,.unit 577 577,.unit 578 578,.unit 579 579,.unit 580 580,.unit 581 581,.unit 406 406,.unit 471 471,.unit 460 471,.unit 461 471,.unit 462 471,.unit 463 471,.unit 464 471,.unit 465 471,.unit 466 471,.unit 467 471,.unit 468 471,.unit 469 471,.unit 470 471,.unit 472 471,.unit 473 471]
  | 38 => [.unit 582 582,.unit 583 583,.unit 584 584,.unit 585 585,.unit 586 586,.unit 587 587,.unit 588 588,.unit 589 589,.unit 590 590,.unit 591 591,.unit 592 592,.unit 407 407,.unit 472 472,.unit 460 472,.unit 461 472,.unit 462 472,.unit 463 472,.unit 464 472,.unit 465 472,.unit 466 472,.unit 467 472,.unit 468 472,.unit 469 472,.unit 470 472,.unit 471 472,.unit 473 472]
  | _ => []

def R13Desc.third : R13Desc → ℕ
  | .unit _ e | .combo _ _ _ e => e

def R13Desc.valid : R13Desc → Prop
  | .unit m e => m<593 ∧ e<593 ∧ r13UnitRule m e
  | .combo i t k e => t≤k ∧ k<13 ∧ e<593 ∧
      ((i=11 ∧ t<12 ∧ e=448+t ∧ (41950208 : ℕ).testBit (14+t)=false))

instance (r : R13Desc) : Decidable r.valid := by cases r <;> unfold R13Desc.valid <;> infer_instance

set_option maxHeartbeats 4000000 in
theorem r13PhysicalChecks (s : Fin 39) :
    (r13PhysicalRows s).length=26 ∧ (r13PhysicalRows s).all (fun r => decide r.valid)=true := by
  fin_cases s <;> decide +kernel

def r13PhysicalRow (s : Fin 39) (j : Fin 26) : R13Desc :=
  (r13PhysicalRows s)[j.val]'(Nat.lt_of_lt_of_eq j.isLt (r13PhysicalChecks s).1.symm)

theorem r13PhysicalRow_valid (s : Fin 39) (j : Fin 26) :
    (r13PhysicalRow s j).valid :=
  of_decide_eq_true (List.all_eq_true.mp (r13PhysicalChecks s).2 _
    (List.getElem_mem (Nat.lt_of_lt_of_eq j.isLt (r13PhysicalChecks s).1.symm)))

theorem R13Desc.third_lt (r : R13Desc) (h : r.valid) : r.third<593 := by
  cases r with
  | unit m e => exact h.2.1
  | combo i t k e => exact h.2.2.1

def r13PhysicalThird (s : Fin 39) (j : Fin 26) : Fin 593 :=
  ⟨(r13PhysicalRow s j).third, (r13PhysicalRow s j).third_lt (r13PhysicalRow_valid s j)⟩

#print axioms r13PhysicalChecks
#print axioms r13PhysicalThird

end
end RectangularH3.SmallWide.Split184

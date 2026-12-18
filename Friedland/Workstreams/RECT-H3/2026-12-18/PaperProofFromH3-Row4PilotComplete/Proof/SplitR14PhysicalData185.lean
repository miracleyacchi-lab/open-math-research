import SplitR14Recognize185

namespace RectangularH3.SmallWide.Split185
noncomputable section

inductive R14Desc where
  | unit (middle third : ℕ)
  | combo (owner offset frame third : ℕ)
  deriving Inhabited

def r14PhysicalRows (s : Fin 38) : List R14Desc :=
  match s.val with
  | 0 => [.unit 0 0,.unit 1 1,.unit 2 2,.unit 3 3,.unit 4 4,.unit 5 5,.unit 6 6,.unit 7 7,.unit 8 8,.unit 9 9,.unit 10 10,.unit 474 474,.unit 475 474,.unit 476 474,.unit 477 474,.unit 478 474,.unit 479 474,.unit 480 474,.unit 481 474,.unit 482 474,.unit 483 474,.unit 484 474,.unit 485 474,.unit 486 474,.unit 487 474,.unit 454 454]
  | 1 => [.unit 11 11,.unit 12 12,.unit 13 13,.unit 14 14,.unit 15 15,.unit 16 16,.unit 17 17,.unit 18 18,.unit 19 19,.unit 20 20,.unit 21 21,.unit 475 475,.unit 474 475,.unit 476 475,.unit 477 475,.unit 478 475,.unit 479 475,.unit 480 475,.unit 481 475,.unit 482 475,.unit 483 475,.unit 484 475,.unit 485 475,.unit 486 475,.unit 487 475,.unit 455 455]
  | 2 => [.unit 22 22,.unit 23 23,.unit 24 24,.unit 25 25,.unit 26 26,.unit 27 27,.unit 28 28,.unit 29 29,.unit 30 30,.unit 31 31,.unit 32 32,.unit 476 476,.unit 474 476,.unit 475 476,.unit 477 476,.unit 478 476,.unit 479 476,.unit 480 476,.unit 481 476,.unit 482 476,.unit 483 476,.unit 484 476,.unit 485 476,.unit 486 476,.unit 487 476,.unit 456 456]
  | 3 => [.unit 33 33,.unit 34 34,.unit 35 35,.unit 36 36,.unit 37 37,.unit 38 38,.unit 39 39,.unit 40 40,.unit 41 41,.unit 42 42,.unit 43 43,.unit 44 44,.unit 477 477,.unit 474 477,.unit 475 477,.unit 476 477,.unit 478 477,.unit 479 477,.unit 480 477,.unit 481 477,.unit 482 477,.unit 483 477,.unit 484 477,.unit 485 477,.unit 486 477,.unit 487 477]
  | 4 => [.unit 45 45,.unit 46 46,.unit 47 47,.unit 48 48,.unit 49 49,.unit 50 50,.unit 51 51,.unit 52 52,.unit 53 53,.unit 54 54,.unit 55 55,.unit 56 56,.unit 478 478,.unit 474 478,.unit 475 478,.unit 476 478,.unit 477 478,.unit 479 478,.unit 480 478,.unit 481 478,.unit 482 478,.unit 483 478,.unit 484 478,.unit 485 478,.unit 486 478,.unit 487 478]
  | 5 => [.unit 57 57,.unit 58 58,.unit 59 59,.unit 60 60,.unit 61 61,.unit 62 62,.unit 63 63,.unit 64 64,.unit 65 65,.unit 66 66,.unit 67 67,.unit 68 68,.unit 479 479,.unit 474 479,.unit 475 479,.unit 476 479,.unit 477 479,.unit 478 479,.unit 480 479,.unit 481 479,.unit 482 479,.unit 483 479,.unit 484 479,.unit 485 479,.unit 486 479,.unit 487 479]
  | 6 => [.unit 69 69,.unit 70 70,.unit 71 71,.unit 72 72,.unit 73 73,.unit 74 74,.unit 75 75,.unit 76 76,.unit 77 77,.unit 78 78,.unit 79 79,.unit 80 80,.unit 480 480,.unit 474 480,.unit 475 480,.unit 476 480,.unit 477 480,.unit 478 480,.unit 479 480,.unit 481 480,.unit 482 480,.unit 483 480,.unit 484 480,.unit 485 480,.unit 486 480,.unit 487 480]
  | 7 => [.unit 81 81,.unit 82 82,.unit 83 83,.unit 84 84,.unit 85 85,.unit 86 86,.unit 87 87,.unit 88 88,.unit 89 89,.unit 90 90,.unit 91 91,.unit 92 92,.unit 481 481,.unit 474 481,.unit 475 481,.unit 476 481,.unit 477 481,.unit 478 481,.unit 479 481,.unit 480 481,.unit 482 481,.unit 483 481,.unit 484 481,.unit 485 481,.unit 486 481,.unit 487 481]
  | 8 => [.unit 93 93,.unit 94 94,.unit 95 95,.unit 96 96,.unit 97 97,.unit 98 98,.unit 99 99,.unit 100 100,.unit 101 101,.unit 102 102,.unit 103 103,.unit 104 104,.unit 488 488,.combo 12 0 0 488,.combo 12 0 1 488,.combo 12 0 2 488,.combo 12 0 3 488,.combo 12 0 4 488,.combo 12 0 5 488,.combo 12 0 6 488,.combo 12 0 7 488,.combo 12 0 8 488,.combo 12 0 9 488,.combo 12 0 10 488,.combo 12 0 11 488,.combo 12 0 12 488]
  | 9 => [.unit 105 105,.unit 106 106,.unit 107 107,.unit 108 108,.unit 109 109,.unit 110 110,.unit 111 111,.unit 112 112,.unit 113 113,.unit 114 114,.unit 115 115,.unit 116 116,.unit 489 489,.unit 488 489,.combo 12 1 1 489,.combo 12 1 2 489,.combo 12 1 3 489,.combo 12 1 4 489,.combo 12 1 5 489,.combo 12 1 6 489,.combo 12 1 7 489,.combo 12 1 8 489,.combo 12 1 9 489,.combo 12 1 10 489,.combo 12 1 11 489,.combo 12 1 12 489]
  | 10 => [.unit 117 117,.unit 118 118,.unit 119 119,.unit 120 120,.unit 121 121,.unit 122 122,.unit 123 123,.unit 124 124,.unit 125 125,.unit 126 126,.unit 127 127,.unit 128 128,.unit 490 490,.unit 488 490,.unit 489 490,.combo 12 2 2 490,.combo 12 2 3 490,.combo 12 2 4 490,.combo 12 2 5 490,.combo 12 2 6 490,.combo 12 2 7 490,.combo 12 2 8 490,.combo 12 2 9 490,.combo 12 2 10 490,.combo 12 2 11 490,.combo 12 2 12 490]
  | 11 => [.unit 129 129,.unit 130 130,.unit 131 131,.unit 132 132,.unit 133 133,.unit 134 134,.unit 135 135,.unit 136 136,.unit 137 137,.unit 138 138,.unit 139 139,.unit 140 140,.unit 491 491,.unit 488 491,.unit 489 491,.unit 490 491,.combo 12 3 3 491,.combo 12 3 4 491,.combo 12 3 5 491,.combo 12 3 6 491,.combo 12 3 7 491,.combo 12 3 8 491,.combo 12 3 9 491,.combo 12 3 10 491,.combo 12 3 11 491,.combo 12 3 12 491]
  | 12 => [.unit 141 141,.unit 142 142,.unit 143 143,.unit 144 144,.unit 145 145,.unit 146 146,.unit 147 147,.unit 148 148,.unit 149 149,.unit 150 150,.unit 151 151,.unit 152 152,.unit 492 492,.unit 488 492,.unit 489 492,.unit 490 492,.unit 491 492,.combo 12 4 4 492,.combo 12 4 5 492,.combo 12 4 6 492,.combo 12 4 7 492,.combo 12 4 8 492,.combo 12 4 9 492,.combo 12 4 10 492,.combo 12 4 11 492,.combo 12 4 12 492]
  | 13 => [.unit 153 153,.unit 154 154,.unit 155 155,.unit 156 156,.unit 157 157,.unit 158 158,.unit 159 159,.unit 160 160,.unit 161 161,.unit 162 162,.unit 163 163,.unit 164 164,.unit 493 493,.unit 488 493,.unit 489 493,.unit 490 493,.unit 491 493,.unit 492 493,.combo 12 5 5 493,.combo 12 5 6 493,.combo 12 5 7 493,.combo 12 5 8 493,.combo 12 5 9 493,.combo 12 5 10 493,.combo 12 5 11 493,.combo 12 5 12 493]
  | 14 => [.unit 165 165,.unit 166 166,.unit 167 167,.unit 168 168,.unit 169 169,.unit 170 170,.unit 171 171,.unit 172 172,.unit 173 173,.unit 174 174,.unit 175 175,.unit 176 176,.unit 494 494,.unit 488 494,.unit 489 494,.unit 490 494,.unit 491 494,.unit 492 494,.unit 493 494,.combo 12 6 6 494,.combo 12 6 7 494,.combo 12 6 8 494,.combo 12 6 9 494,.combo 12 6 10 494,.combo 12 6 11 494,.combo 12 6 12 494]
  | 15 => [.unit 177 177,.unit 178 178,.unit 179 179,.unit 180 180,.unit 181 181,.unit 182 182,.unit 183 183,.unit 184 184,.unit 185 185,.unit 186 186,.unit 187 187,.unit 188 188,.unit 189 189,.unit 190 190,.unit 498 498,.unit 488 498,.unit 489 498,.unit 490 498,.unit 491 498,.unit 492 498,.unit 493 498,.unit 494 498,.combo 12 10 10 498,.combo 12 10 11 498,.combo 12 10 12 498,.unit 453 453]
  | 16 => [.unit 191 191,.unit 192 192,.unit 193 193,.unit 194 194,.unit 195 195,.unit 196 196,.unit 197 197,.unit 198 198,.unit 199 199,.unit 200 200,.unit 201 201,.unit 202 202,.unit 203 203,.unit 204 204,.unit 205 205,.unit 206 206,.unit 482 482,.unit 474 482,.unit 475 482,.unit 476 482,.unit 477 482,.unit 478 482,.unit 479 482,.unit 480 482,.unit 481 482,.unit 443 443]
  | 17 => [.unit 207 207,.unit 208 208,.unit 209 209,.unit 210 210,.unit 211 211,.unit 212 212,.unit 213 213,.unit 214 214,.unit 215 215,.unit 216 216,.unit 217 217,.unit 218 218,.unit 219 219,.unit 220 220,.unit 221 221,.unit 222 222,.unit 483 483,.unit 474 483,.unit 475 483,.unit 476 483,.unit 477 483,.unit 478 483,.unit 479 483,.unit 480 483,.unit 481 483,.unit 448 448]
  | 18 => [.unit 223 223,.unit 224 224,.unit 225 225,.unit 226 226,.unit 227 227,.unit 228 228,.unit 229 229,.unit 230 230,.unit 231 231,.unit 232 232,.unit 233 233,.unit 234 234,.unit 235 235,.unit 236 236,.unit 237 237,.unit 238 238,.unit 484 484,.unit 474 484,.unit 475 484,.unit 476 484,.unit 477 484,.unit 478 484,.unit 479 484,.unit 480 484,.unit 481 484,.unit 449 449]
  | 19 => [.unit 239 239,.unit 240 240,.unit 241 241,.unit 242 242,.unit 243 243,.unit 244 244,.unit 245 245,.unit 246 246,.unit 247 247,.unit 248 248,.unit 249 249,.unit 250 250,.unit 251 251,.unit 252 252,.unit 253 253,.unit 254 254,.unit 485 485,.unit 474 485,.unit 475 485,.unit 476 485,.unit 477 485,.unit 478 485,.unit 479 485,.unit 480 485,.unit 481 485,.unit 450 450]
  | 20 => [.unit 255 255,.unit 256 256,.unit 257 257,.unit 258 258,.unit 259 259,.unit 260 260,.unit 261 261,.unit 262 262,.unit 263 263,.unit 264 264,.unit 265 265,.unit 266 266,.unit 267 267,.unit 268 268,.unit 269 269,.unit 270 270,.unit 486 486,.unit 474 486,.unit 475 486,.unit 476 486,.unit 477 486,.unit 478 486,.unit 479 486,.unit 480 486,.unit 481 486,.unit 451 451]
  | 21 => [.unit 271 271,.unit 272 272,.unit 273 273,.unit 274 274,.unit 275 275,.unit 276 276,.unit 277 277,.unit 278 278,.unit 279 279,.unit 280 280,.unit 281 281,.unit 282 282,.unit 283 283,.unit 284 284,.unit 285 285,.unit 286 286,.unit 487 487,.unit 474 487,.unit 475 487,.unit 476 487,.unit 477 487,.unit 478 487,.unit 479 487,.unit 480 487,.unit 481 487,.unit 452 452]
  | 22 => [.unit 287 287,.unit 288 288,.unit 289 289,.unit 495 495,.unit 488 495,.unit 489 495,.unit 490 495,.unit 491 495,.unit 492 495,.unit 493 495,.unit 494 495,.unit 440 440,.unit 512 512,.unit 499 512,.unit 500 512,.unit 501 512,.unit 502 512,.unit 503 512,.unit 504 512,.unit 505 512,.unit 506 512,.unit 507 512,.unit 508 512,.unit 509 512,.unit 510 512,.unit 511 512]
  | 23 => [.unit 290 290,.unit 291 291,.unit 292 292,.unit 293 293,.unit 294 294,.unit 295 295,.unit 296 296,.unit 297 297,.unit 298 298,.unit 299 299,.unit 300 300,.unit 301 301,.unit 302 302,.unit 303 303,.unit 304 304,.unit 305 305,.unit 306 306,.unit 496 496,.unit 488 496,.unit 489 496,.unit 490 496,.unit 491 496,.unit 492 496,.unit 493 496,.unit 494 496,.unit 441 441]
  | 24 => [.unit 307 307,.unit 308 308,.unit 309 309,.unit 310 310,.unit 311 311,.unit 312 312,.unit 313 313,.unit 314 314,.unit 315 315,.unit 316 316,.unit 317 317,.unit 318 318,.unit 319 319,.unit 320 320,.unit 321 321,.unit 322 322,.unit 323 323,.unit 497 497,.unit 488 497,.unit 489 497,.unit 490 497,.unit 491 497,.unit 492 497,.unit 493 497,.unit 494 497,.unit 442 442]
  | 25 => [.unit 324 324,.unit 325 325,.unit 326 326,.unit 327 327,.unit 328 328,.unit 329 329,.unit 330 330,.unit 457 457,.combo 11 9 9 457,.combo 11 9 10 457,.combo 11 9 11 457,.combo 11 9 12 457,.unit 511 511,.unit 499 511,.unit 500 511,.unit 501 511,.unit 502 511,.unit 503 511,.unit 504 511,.unit 505 511,.unit 506 511,.unit 507 511,.unit 508 511,.unit 509 511,.unit 510 511,.unit 512 511]
  | 26 => [.unit 331 331,.unit 332 332,.unit 333 333,.unit 334 334,.unit 335 335,.unit 336 336,.unit 337 337,.unit 338 338,.unit 444 444,.unit 445 444,.unit 446 444,.unit 447 444,.unit 506 506,.unit 499 506,.unit 500 506,.unit 501 506,.unit 502 506,.unit 503 506,.unit 504 506,.unit 505 506,.unit 507 506,.unit 508 506,.unit 509 506,.unit 510 506,.unit 511 506,.unit 512 506]
  | 27 => [.unit 339 339,.unit 340 340,.unit 341 341,.unit 342 342,.unit 343 343,.unit 344 344,.unit 345 345,.unit 346 346,.unit 445 445,.unit 444 445,.unit 446 445,.unit 447 445,.unit 507 507,.unit 499 507,.unit 500 507,.unit 501 507,.unit 502 507,.unit 503 507,.unit 504 507,.unit 505 507,.unit 506 507,.unit 508 507,.unit 509 507,.unit 510 507,.unit 511 507,.unit 512 507]
  | 28 => [.unit 347 347,.unit 348 348,.unit 349 349,.unit 350 350,.unit 351 351,.unit 352 352,.unit 353 353,.unit 354 354,.unit 446 446,.unit 444 446,.unit 445 446,.unit 447 446,.unit 508 508,.unit 499 508,.unit 500 508,.unit 501 508,.unit 502 508,.unit 503 508,.unit 504 508,.unit 505 508,.unit 506 508,.unit 507 508,.unit 509 508,.unit 510 508,.unit 511 508,.unit 512 508]
  | 29 => [.unit 355 355,.unit 356 356,.unit 357 357,.unit 358 358,.unit 359 359,.unit 360 360,.unit 361 361,.unit 362 362,.unit 447 447,.unit 444 447,.unit 445 447,.unit 446 447,.unit 509 509,.unit 499 509,.unit 500 509,.unit 501 509,.unit 502 509,.unit 503 509,.unit 504 509,.unit 505 509,.unit 506 509,.unit 507 509,.unit 508 509,.unit 510 509,.unit 511 509,.unit 512 509]
  | 30 => [.unit 363 363,.unit 364 364,.unit 365 365,.unit 366 366,.unit 367 367,.unit 368 368,.unit 369 369,.unit 370 370,.unit 459 459,.unit 457 459,.combo 11 11 11 459,.combo 11 11 12 459,.unit 510 510,.unit 499 510,.unit 500 510,.unit 501 510,.unit 502 510,.unit 503 510,.unit 504 510,.unit 505 510,.unit 506 510,.unit 507 510,.unit 508 510,.unit 509 510,.unit 511 510,.unit 512 510]
  | 31 => [.unit 371 371,.unit 372 372,.unit 373 373,.unit 374 374,.unit 375 375,.unit 376 376,.unit 377 377,.unit 378 378,.unit 379 379,.unit 380 380,.unit 458 458,.unit 457 458,.unit 505 505,.unit 499 505,.unit 500 505,.unit 501 505,.unit 502 505,.unit 503 505,.unit 504 505,.unit 506 505,.unit 507 505,.unit 508 505,.unit 509 505,.unit 510 505,.unit 511 505,.unit 512 505]
  | 32 => [.unit 381 381,.unit 382 382,.unit 383 383,.unit 384 384,.unit 385 385,.unit 386 386,.unit 387 387,.unit 388 388,.unit 389 389,.unit 390 390,.unit 391 391,.unit 434 434,.unit 499 499,.unit 500 499,.unit 501 499,.unit 502 499,.unit 503 499,.unit 504 499,.unit 505 499,.unit 506 499,.unit 507 499,.unit 508 499,.unit 509 499,.unit 510 499,.unit 511 499,.unit 512 499]
  | 33 => [.unit 392 392,.unit 393 393,.unit 394 394,.unit 395 395,.unit 396 396,.unit 397 397,.unit 398 398,.unit 399 399,.unit 400 400,.unit 401 401,.unit 402 402,.unit 435 435,.unit 500 500,.unit 499 500,.unit 501 500,.unit 502 500,.unit 503 500,.unit 504 500,.unit 505 500,.unit 506 500,.unit 507 500,.unit 508 500,.unit 509 500,.unit 510 500,.unit 511 500,.unit 512 500]
  | 34 => [.unit 403 403,.unit 404 404,.unit 405 405,.unit 406 406,.unit 407 407,.unit 408 408,.unit 409 409,.unit 410 410,.unit 411 411,.unit 412 412,.unit 413 413,.unit 436 436,.unit 501 501,.unit 499 501,.unit 500 501,.unit 502 501,.unit 503 501,.unit 504 501,.unit 505 501,.unit 506 501,.unit 507 501,.unit 508 501,.unit 509 501,.unit 510 501,.unit 511 501,.unit 512 501]
  | 35 => [.unit 414 414,.unit 415 415,.unit 416 416,.unit 417 417,.unit 418 418,.unit 419 419,.unit 420 420,.unit 421 421,.unit 422 422,.unit 423 423,.unit 424 424,.unit 437 437,.unit 502 502,.unit 499 502,.unit 500 502,.unit 501 502,.unit 503 502,.unit 504 502,.unit 505 502,.unit 506 502,.unit 507 502,.unit 508 502,.unit 509 502,.unit 510 502,.unit 511 502,.unit 512 502]
  | 36 => [.unit 425 425,.unit 426 426,.unit 427 427,.unit 428 428,.unit 429 429,.unit 430 430,.unit 431 431,.unit 432 432,.unit 433 433,.unit 460 460,.unit 461 461,.unit 438 438,.unit 503 503,.unit 499 503,.unit 500 503,.unit 501 503,.unit 502 503,.unit 504 503,.unit 505 503,.unit 506 503,.unit 507 503,.unit 508 503,.unit 509 503,.unit 510 503,.unit 511 503,.unit 512 503]
  | 37 => [.unit 462 462,.unit 463 463,.unit 464 464,.unit 465 465,.unit 466 466,.unit 467 467,.unit 468 468,.unit 469 469,.unit 470 470,.unit 471 471,.unit 472 472,.unit 439 439,.unit 504 504,.unit 499 504,.unit 500 504,.unit 501 504,.unit 502 504,.unit 503 504,.unit 505 504,.unit 506 504,.unit 507 504,.unit 508 504,.unit 509 504,.unit 510 504,.unit 511 504,.unit 512 504]
  | _ => []

def R14Desc.third : R14Desc → ℕ
  | .unit _ e | .combo _ _ _ e => e

def R14Desc.valid : R14Desc → Prop
  | .unit m e => m<593 ∧ e<593 ∧ r14UnitRule m e
  | .combo i t k e => t≤k ∧ k<13 ∧ e<593 ∧
      ((i=11 ∧ t<12 ∧ e=448+t ∧ (41950208 : ℕ).testBit (14+t)=true) ∨
       (i=12 ∧ t<11 ∧ e=488+t ∧ (14688000 : ℕ).testBit (14+t)=false))

instance (r : R14Desc) : Decidable r.valid := by cases r <;> unfold R14Desc.valid <;> infer_instance

set_option maxHeartbeats 4000000 in
theorem r14PhysicalChecks (s : Fin 38) :
    (r14PhysicalRows s).length=26 ∧ (r14PhysicalRows s).all (fun r => decide r.valid)=true := by
  fin_cases s <;> decide +kernel

def r14PhysicalRow (s : Fin 38) (j : Fin 26) : R14Desc :=
  (r14PhysicalRows s)[j.val]'(Nat.lt_of_lt_of_eq j.isLt (r14PhysicalChecks s).1.symm)

theorem r14PhysicalRow_valid (s : Fin 38) (j : Fin 26) :
    (r14PhysicalRow s j).valid :=
  of_decide_eq_true (List.all_eq_true.mp (r14PhysicalChecks s).2 _
    (List.getElem_mem (Nat.lt_of_lt_of_eq j.isLt (r14PhysicalChecks s).1.symm)))

theorem R14Desc.third_lt (r : R14Desc) (h : r.valid) : r.third<593 := by
  cases r with
  | unit m e => exact h.2.1
  | combo i t k e => exact h.2.2.1

def r14PhysicalThird (s : Fin 38) (j : Fin 26) : Fin 593 :=
  ⟨(r14PhysicalRow s j).third, (r14PhysicalRow s j).third_lt (r14PhysicalRow_valid s j)⟩

#print axioms r14PhysicalChecks
#print axioms r14PhysicalThird

end
end RectangularH3.SmallWide.Split185

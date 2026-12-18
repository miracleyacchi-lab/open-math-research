import SplitR12Recognize183

namespace RectangularH3.SmallWide.Split183
noncomputable section

inductive R12Desc where
  | unit (middle third : ℕ)
  | combo (owner offset frame third : ℕ)
  deriving Inhabited

def r12PhysicalRows (s : Fin 39) : List R12Desc :=
  match s.val with
  | 0 => [.unit 0 0,.unit 1 1,.unit 2 2,.unit 3 3,.unit 4 4,.unit 5 5,.unit 6 6,.unit 7 7,.unit 395 395,.unit 396 395,.unit 397 395,.unit 398 395,.unit 399 395,.unit 400 395,.unit 401 395,.unit 402 395,.unit 403 395,.unit 404 395,.unit 405 395,.unit 406 395,.unit 407 395,.unit 408 395,.unit 364 364,.unit 365 364,.unit 366 364,.unit 367 364,.unit 368 364]
  | 1 => [.unit 8 8,.unit 9 9,.unit 10 10,.unit 11 11,.unit 12 12,.unit 13 13,.unit 14 14,.unit 15 15,.unit 396 396,.unit 395 396,.unit 397 396,.unit 398 396,.unit 399 396,.unit 400 396,.unit 401 396,.unit 402 396,.unit 403 396,.unit 404 396,.unit 405 396,.unit 406 396,.unit 407 396,.unit 408 396,.unit 365 365,.unit 364 365,.unit 366 365,.unit 367 365,.unit 368 365]
  | 2 => [.unit 16 16,.unit 17 17,.unit 18 18,.unit 19 19,.unit 20 20,.unit 21 21,.unit 22 22,.unit 23 23,.unit 397 397,.unit 395 397,.unit 396 397,.unit 398 397,.unit 399 397,.unit 400 397,.unit 401 397,.unit 402 397,.unit 403 397,.unit 404 397,.unit 405 397,.unit 406 397,.unit 407 397,.unit 408 397,.unit 366 366,.unit 364 366,.unit 365 366,.unit 367 366,.unit 368 366]
  | 3 => [.unit 24 24,.unit 25 25,.unit 26 26,.unit 27 27,.unit 28 28,.unit 29 29,.unit 30 30,.unit 31 31,.unit 398 398,.unit 395 398,.unit 396 398,.unit 397 398,.unit 399 398,.unit 400 398,.unit 401 398,.unit 402 398,.unit 403 398,.unit 404 398,.unit 405 398,.unit 406 398,.unit 407 398,.unit 408 398,.unit 367 367,.unit 364 367,.unit 365 367,.unit 366 367,.unit 368 367]
  | 4 => [.unit 32 32,.unit 33 33,.unit 34 34,.unit 35 35,.unit 36 36,.unit 37 37,.unit 38 38,.unit 39 39,.unit 399 399,.unit 395 399,.unit 396 399,.unit 397 399,.unit 398 399,.unit 400 399,.unit 401 399,.unit 402 399,.unit 403 399,.unit 404 399,.unit 405 399,.unit 406 399,.unit 407 399,.unit 408 399,.unit 368 368,.unit 364 368,.unit 365 368,.unit 366 368,.unit 367 368]
  | 5 => [.unit 40 40,.unit 41 41,.unit 42 42,.unit 43 43,.unit 44 44,.unit 45 45,.unit 46 46,.unit 47 47,.unit 400 400,.unit 395 400,.unit 396 400,.unit 397 400,.unit 398 400,.unit 399 400,.unit 401 400,.unit 402 400,.unit 403 400,.unit 404 400,.unit 405 400,.unit 406 400,.unit 407 400,.unit 408 400,.unit 378 378,.combo 9 9 9 378,.combo 9 9 10 378,.combo 9 9 11 378,.combo 9 9 12 378]
  | 6 => [.unit 48 48,.unit 49 49,.unit 50 50,.unit 51 51,.unit 52 52,.unit 53 53,.unit 54 54,.unit 55 55,.unit 401 401,.unit 395 401,.unit 396 401,.unit 397 401,.unit 398 401,.unit 399 401,.unit 400 401,.unit 402 401,.unit 403 401,.unit 404 401,.unit 405 401,.unit 406 401,.unit 407 401,.unit 408 401,.unit 379 379,.unit 378 379,.combo 9 10 10 379,.combo 9 10 11 379,.combo 9 10 12 379]
  | 7 => [.unit 56 56,.unit 57 57,.unit 58 58,.unit 59 59,.unit 60 60,.unit 61 61,.unit 62 62,.unit 63 63,.unit 402 402,.unit 395 402,.unit 396 402,.unit 397 402,.unit 398 402,.unit 399 402,.unit 400 402,.unit 401 402,.unit 403 402,.unit 404 402,.unit 405 402,.unit 406 402,.unit 407 402,.unit 408 402,.unit 380 380,.unit 378 380,.unit 379 380,.combo 9 11 11 380,.combo 9 11 12 380]
  | 8 => [.unit 64 64,.unit 65 65,.unit 66 66,.unit 67 67,.unit 68 68,.unit 69 69,.unit 70 70,.unit 71 71,.unit 72 72,.unit 73 73,.unit 74 74,.unit 75 75,.unit 403 403,.unit 395 403,.unit 396 403,.unit 397 403,.unit 398 403,.unit 399 403,.unit 400 403,.unit 401 403,.unit 402 403,.unit 404 403,.unit 405 403,.unit 406 403,.unit 407 403,.unit 408 403,.unit 355 355]
  | 9 => [.unit 76 76,.unit 77 77,.unit 78 78,.unit 79 79,.unit 80 80,.unit 81 81,.unit 82 82,.unit 83 83,.unit 84 84,.unit 85 85,.unit 86 86,.unit 87 87,.unit 404 404,.unit 395 404,.unit 396 404,.unit 397 404,.unit 398 404,.unit 399 404,.unit 400 404,.unit 401 404,.unit 402 404,.unit 403 404,.unit 405 404,.unit 406 404,.unit 407 404,.unit 408 404,.unit 356 356]
  | 10 => [.unit 88 88,.unit 89 89,.unit 90 90,.unit 91 91,.unit 92 92,.unit 93 93,.unit 94 94,.unit 95 95,.unit 96 96,.unit 97 97,.unit 98 98,.unit 99 99,.unit 405 405,.unit 395 405,.unit 396 405,.unit 397 405,.unit 398 405,.unit 399 405,.unit 400 405,.unit 401 405,.unit 402 405,.unit 403 405,.unit 404 405,.unit 406 405,.unit 407 405,.unit 408 405,.unit 357 357]
  | 11 => [.unit 100 100,.unit 101 101,.unit 102 102,.unit 103 103,.unit 104 104,.unit 105 105,.unit 106 106,.unit 107 107,.unit 108 108,.unit 109 109,.unit 110 110,.unit 111 111,.unit 406 406,.unit 395 406,.unit 396 406,.unit 397 406,.unit 398 406,.unit 399 406,.unit 400 406,.unit 401 406,.unit 402 406,.unit 403 406,.unit 404 406,.unit 405 406,.unit 407 406,.unit 408 406,.unit 358 358]
  | 12 => [.unit 112 112,.unit 113 113,.unit 114 114,.unit 115 115,.unit 116 116,.unit 117 117,.unit 118 118,.unit 119 119,.unit 120 120,.unit 121 121,.unit 122 122,.unit 123 123,.unit 407 407,.unit 395 407,.unit 396 407,.unit 397 407,.unit 398 407,.unit 399 407,.unit 400 407,.unit 401 407,.unit 402 407,.unit 403 407,.unit 404 407,.unit 405 407,.unit 406 407,.unit 408 407,.unit 359 359]
  | 13 => [.unit 124 124,.unit 125 125,.unit 126 126,.unit 127 127,.unit 128 128,.unit 129 129,.unit 130 130,.unit 131 131,.unit 132 132,.unit 133 133,.unit 134 134,.unit 135 135,.unit 408 408,.unit 395 408,.unit 396 408,.unit 397 408,.unit 398 408,.unit 399 408,.unit 400 408,.unit 401 408,.unit 402 408,.unit 403 408,.unit 404 408,.unit 405 408,.unit 406 408,.unit 407 408,.unit 360 360]
  | 14 => [.unit 136 136,.unit 137 137,.unit 138 138,.unit 139 139,.unit 140 140,.unit 141 141,.unit 142 142,.unit 143 143,.unit 144 144,.unit 145 145,.unit 146 146,.unit 147 147,.unit 409 409,.unit 395 409,.unit 396 409,.unit 397 409,.unit 398 409,.unit 399 409,.unit 400 409,.unit 401 409,.unit 402 409,.unit 403 409,.unit 404 409,.unit 405 409,.unit 406 409,.unit 407 409,.unit 361 361]
  | 15 => [.unit 148 148,.unit 149 149,.unit 150 150,.unit 151 151,.unit 152 152,.unit 153 153,.unit 154 154,.unit 155 155,.unit 156 156,.unit 157 157,.unit 158 158,.unit 159 159,.unit 410 410,.unit 395 410,.unit 396 410,.unit 397 410,.unit 398 410,.unit 399 410,.unit 400 410,.unit 401 410,.unit 402 410,.unit 403 410,.unit 404 410,.unit 405 410,.unit 406 410,.unit 407 410,.unit 362 362]
  | 16 => [.unit 160 160,.unit 161 161,.unit 162 162,.unit 163 163,.unit 164 164,.unit 165 165,.unit 166 166,.unit 167 167,.unit 168 168,.unit 169 169,.unit 170 170,.unit 171 171,.unit 411 411,.unit 395 411,.unit 396 411,.unit 397 411,.unit 398 411,.unit 399 411,.unit 400 411,.unit 401 411,.unit 402 411,.unit 403 411,.unit 404 411,.unit 405 411,.unit 406 411,.unit 407 411,.unit 363 363]
  | 17 => [.unit 172 172,.unit 173 173,.unit 174 174,.unit 175 175,.unit 176 176,.unit 177 177,.unit 178 178,.unit 179 179,.unit 180 180,.unit 181 181,.unit 182 182,.unit 183 183,.unit 412 412,.unit 395 412,.unit 396 412,.unit 397 412,.unit 398 412,.unit 399 412,.unit 400 412,.unit 401 412,.unit 402 412,.unit 403 412,.unit 404 412,.unit 405 412,.unit 406 412,.unit 407 412,.unit 369 369]
  | 18 => [.unit 184 184,.unit 185 185,.unit 186 186,.unit 187 187,.unit 188 188,.unit 189 189,.unit 190 190,.unit 191 191,.unit 192 192,.unit 193 193,.unit 194 194,.unit 195 195,.unit 413 413,.unit 395 413,.unit 396 413,.unit 397 413,.unit 398 413,.unit 399 413,.unit 400 413,.unit 401 413,.unit 402 413,.unit 403 413,.unit 404 413,.unit 405 413,.unit 406 413,.unit 407 413,.unit 370 370]
  | 19 => [.unit 196 196,.unit 197 197,.unit 198 198,.unit 199 199,.unit 200 200,.unit 201 201,.unit 202 202,.unit 203 203,.unit 204 204,.unit 205 205,.unit 206 206,.unit 207 207,.unit 414 414,.unit 395 414,.unit 396 414,.unit 397 414,.unit 398 414,.unit 399 414,.unit 400 414,.unit 401 414,.unit 402 414,.unit 403 414,.unit 404 414,.unit 405 414,.unit 406 414,.unit 407 414,.unit 371 371]
  | 20 => [.unit 208 208,.unit 209 209,.unit 210 210,.unit 211 211,.unit 212 212,.unit 213 213,.unit 214 214,.unit 215 215,.unit 216 216,.unit 217 217,.unit 218 218,.unit 219 219,.unit 415 415,.unit 395 415,.unit 396 415,.unit 397 415,.unit 398 415,.unit 399 415,.unit 400 415,.unit 401 415,.unit 402 415,.unit 403 415,.unit 404 415,.unit 405 415,.unit 406 415,.unit 407 415,.unit 372 372]
  | 21 => [.unit 220 220,.unit 221 221,.unit 222 222,.unit 223 223,.unit 224 224,.unit 225 225,.unit 226 226,.unit 227 227,.unit 228 228,.unit 229 229,.unit 230 230,.unit 231 231,.unit 416 416,.unit 395 416,.unit 396 416,.unit 397 416,.unit 398 416,.unit 399 416,.unit 400 416,.unit 401 416,.unit 402 416,.unit 403 416,.unit 404 416,.unit 405 416,.unit 406 416,.unit 407 416,.unit 373 373]
  | 22 => [.unit 232 232,.unit 233 233,.unit 234 234,.unit 235 235,.unit 236 236,.unit 237 237,.unit 238 238,.unit 239 239,.unit 240 240,.unit 241 241,.unit 242 242,.unit 243 243,.unit 417 417,.unit 395 417,.unit 396 417,.unit 397 417,.unit 398 417,.unit 399 417,.unit 400 417,.unit 401 417,.unit 402 417,.unit 403 417,.unit 404 417,.unit 405 417,.unit 406 417,.unit 407 417,.unit 374 374]
  | 23 => [.unit 244 244,.unit 245 245,.unit 246 246,.unit 247 247,.unit 248 248,.unit 249 249,.unit 250 250,.unit 251 251,.unit 252 252,.unit 253 253,.unit 254 254,.unit 255 255,.unit 418 418,.unit 395 418,.unit 396 418,.unit 397 418,.unit 398 418,.unit 399 418,.unit 400 418,.unit 401 418,.unit 402 418,.unit 403 418,.unit 404 418,.unit 405 418,.unit 406 418,.unit 407 418,.unit 375 375]
  | 24 => [.unit 256 256,.unit 257 257,.unit 258 258,.unit 259 259,.unit 260 260,.unit 261 261,.unit 262 262,.unit 263 263,.unit 264 264,.unit 265 265,.unit 266 266,.unit 267 267,.unit 419 419,.unit 395 419,.unit 396 419,.unit 397 419,.unit 398 419,.unit 399 419,.unit 400 419,.unit 401 419,.unit 402 419,.unit 403 419,.unit 404 419,.unit 405 419,.unit 406 419,.unit 407 419,.unit 376 376]
  | 25 => [.unit 268 268,.unit 269 269,.unit 270 270,.unit 271 271,.unit 272 272,.unit 273 273,.unit 274 274,.unit 275 275,.unit 276 276,.unit 277 277,.unit 278 278,.unit 279 279,.unit 420 420,.unit 395 420,.unit 396 420,.unit 397 420,.unit 398 420,.unit 399 420,.unit 400 420,.unit 401 420,.unit 402 420,.unit 403 420,.unit 404 420,.unit 405 420,.unit 406 420,.unit 407 420,.unit 377 377]
  | 26 => [.unit 280 280,.unit 281 281,.unit 282 282,.unit 283 283,.unit 284 284,.unit 285 285,.unit 286 286,.unit 287 287,.unit 288 288,.unit 289 289,.unit 290 290,.unit 291 291,.unit 292 292,.unit 421 421,.combo 10 0 0 421,.combo 10 0 1 421,.combo 10 0 2 421,.combo 10 0 3 421,.combo 10 0 4 421,.combo 10 0 5 421,.combo 10 0 6 421,.combo 10 0 7 421,.combo 10 0 8 421,.combo 10 0 9 421,.combo 10 0 10 421,.combo 10 0 11 421,.combo 10 0 12 421]
  | 27 => [.unit 293 293,.unit 294 294,.unit 295 295,.unit 296 296,.unit 297 297,.unit 298 298,.unit 299 299,.unit 300 300,.unit 301 301,.unit 302 302,.unit 303 303,.unit 304 304,.unit 305 305,.unit 422 422,.unit 421 422,.combo 10 1 1 422,.combo 10 1 2 422,.combo 10 1 3 422,.combo 10 1 4 422,.combo 10 1 5 422,.combo 10 1 6 422,.combo 10 1 7 422,.combo 10 1 8 422,.combo 10 1 9 422,.combo 10 1 10 422,.combo 10 1 11 422,.combo 10 1 12 422]
  | 28 => [.unit 306 306,.unit 307 307,.unit 308 308,.unit 309 309,.unit 310 310,.unit 311 311,.unit 312 312,.unit 313 313,.unit 314 314,.unit 315 315,.unit 316 316,.unit 317 317,.unit 318 318,.unit 423 423,.unit 421 423,.unit 422 423,.combo 10 2 2 423,.combo 10 2 3 423,.combo 10 2 4 423,.combo 10 2 5 423,.combo 10 2 6 423,.combo 10 2 7 423,.combo 10 2 8 423,.combo 10 2 9 423,.combo 10 2 10 423,.combo 10 2 11 423,.combo 10 2 12 423]
  | 29 => [.unit 319 319,.unit 320 320,.unit 321 321,.unit 322 322,.unit 323 323,.unit 324 324,.unit 325 325,.unit 326 326,.unit 327 327,.unit 328 328,.unit 329 329,.unit 330 330,.unit 331 331,.unit 424 424,.unit 421 424,.unit 422 424,.unit 423 424,.combo 10 3 3 424,.combo 10 3 4 424,.combo 10 3 5 424,.combo 10 3 6 424,.combo 10 3 7 424,.combo 10 3 8 424,.combo 10 3 9 424,.combo 10 3 10 424,.combo 10 3 11 424,.combo 10 3 12 424]
  | 30 => [.unit 332 332,.unit 333 333,.unit 334 334,.unit 335 335,.unit 336 336,.unit 337 337,.unit 338 338,.unit 339 339,.unit 340 340,.unit 341 341,.unit 342 342,.unit 343 343,.unit 344 344,.unit 425 425,.unit 421 425,.unit 422 425,.unit 423 425,.unit 424 425,.combo 10 4 4 425,.combo 10 4 5 425,.combo 10 4 6 425,.combo 10 4 7 425,.combo 10 4 8 425,.combo 10 4 9 425,.combo 10 4 10 425,.combo 10 4 11 425,.combo 10 4 12 425]
  | 31 => [.unit 345 345,.unit 346 346,.unit 347 347,.unit 348 348,.unit 349 349,.unit 350 350,.unit 351 351,.unit 352 352,.unit 353 353,.unit 354 354,.unit 381 381,.unit 382 382,.unit 383 383,.unit 426 426,.unit 421 426,.unit 422 426,.unit 423 426,.unit 424 426,.unit 425 426,.combo 10 5 5 426,.combo 10 5 6 426,.combo 10 5 7 426,.combo 10 5 8 426,.combo 10 5 9 426,.combo 10 5 10 426,.combo 10 5 11 426,.combo 10 5 12 426]
  | 32 => [.unit 384 384,.unit 385 385,.unit 386 386,.unit 387 387,.unit 388 388,.unit 389 389,.unit 390 390,.unit 391 391,.unit 392 392,.unit 393 393,.unit 394 394,.unit 513 513,.unit 514 514,.unit 427 427,.unit 421 427,.unit 422 427,.unit 423 427,.unit 424 427,.unit 425 427,.unit 426 427,.combo 10 6 6 427,.combo 10 6 7 427,.combo 10 6 8 427,.combo 10 6 9 427,.combo 10 6 10 427,.combo 10 6 11 427,.combo 10 6 12 427]
  | 33 => [.unit 515 515,.unit 516 516,.unit 517 517,.unit 518 518,.unit 519 519,.unit 520 520,.unit 521 521,.unit 522 522,.unit 523 523,.unit 524 524,.unit 525 525,.unit 526 526,.unit 527 527,.unit 428 428,.unit 421 428,.unit 422 428,.unit 423 428,.unit 424 428,.unit 425 428,.unit 426 428,.unit 427 428,.combo 10 7 7 428,.combo 10 7 8 428,.combo 10 7 9 428,.combo 10 7 10 428,.combo 10 7 11 428,.combo 10 7 12 428]
  | 34 => [.unit 528 528,.unit 529 529,.unit 530 530,.unit 531 531,.unit 532 532,.unit 533 533,.unit 534 534,.unit 535 535,.unit 536 536,.unit 537 537,.unit 538 538,.unit 539 539,.unit 540 540,.unit 429 429,.unit 421 429,.unit 422 429,.unit 423 429,.unit 424 429,.unit 425 429,.unit 426 429,.unit 427 429,.unit 428 429,.combo 10 8 8 429,.combo 10 8 9 429,.combo 10 8 10 429,.combo 10 8 11 429,.combo 10 8 12 429]
  | 35 => [.unit 541 541,.unit 542 542,.unit 543 543,.unit 544 544,.unit 545 545,.unit 546 546,.unit 547 547,.unit 548 548,.unit 549 549,.unit 550 550,.unit 551 551,.unit 552 552,.unit 553 553,.unit 430 430,.unit 421 430,.unit 422 430,.unit 423 430,.unit 424 430,.unit 425 430,.unit 426 430,.unit 427 430,.unit 428 430,.unit 429 430,.combo 10 9 9 430,.combo 10 9 10 430,.combo 10 9 11 430,.combo 10 9 12 430]
  | 36 => [.unit 554 554,.unit 555 555,.unit 556 556,.unit 557 557,.unit 558 558,.unit 559 559,.unit 560 560,.unit 561 561,.unit 562 562,.unit 563 563,.unit 564 564,.unit 565 565,.unit 566 566,.unit 431 431,.unit 421 431,.unit 422 431,.unit 423 431,.unit 424 431,.unit 425 431,.unit 426 431,.unit 427 431,.unit 428 431,.unit 429 431,.unit 430 431,.combo 10 10 10 431,.combo 10 10 11 431,.combo 10 10 12 431]
  | 37 => [.unit 567 567,.unit 568 568,.unit 569 569,.unit 570 570,.unit 571 571,.unit 572 572,.unit 573 573,.unit 574 574,.unit 575 575,.unit 576 576,.unit 577 577,.unit 578 578,.unit 579 579,.unit 432 432,.unit 421 432,.unit 422 432,.unit 423 432,.unit 424 432,.unit 425 432,.unit 426 432,.unit 427 432,.unit 428 432,.unit 429 432,.unit 430 432,.unit 431 432,.combo 10 11 11 432,.combo 10 11 12 432]
  | 38 => [.unit 580 580,.unit 581 581,.unit 582 582,.unit 583 583,.unit 584 584,.unit 585 585,.unit 586 586,.unit 587 587,.unit 588 588,.unit 589 589,.unit 590 590,.unit 591 591,.unit 592 592,.unit 433 433,.unit 421 433,.unit 422 433,.unit 423 433,.unit 424 433,.unit 425 433,.unit 426 433,.unit 427 433,.unit 428 433,.unit 429 433,.unit 430 433,.unit 431 433,.unit 432 433,.combo 10 12 12 433]
  | _ => []

def R12Desc.third : R12Desc → ℕ
  | .unit _ e | .combo _ _ _ e => e

def R12Desc.valid : R12Desc → Prop
  | .unit m e => m<593 ∧ e<593 ∧ r12UnitRule m e
  | .combo i t k e => t≤k ∧ k<13 ∧ e<593 ∧
      ((i=9 ∧ t<12 ∧ e=369+t ∧ (58727936 : ℕ).testBit (14+t)=true) ∨
       (i=10 ∧ e=421+t))

instance (r : R12Desc) : Decidable r.valid := by cases r <;> unfold R12Desc.valid <;> infer_instance

set_option maxHeartbeats 4000000 in
theorem r12PhysicalChecks (s : Fin 39) :
    (r12PhysicalRows s).length=27 ∧ (r12PhysicalRows s).all (fun r => decide r.valid)=true := by
  fin_cases s <;> decide +kernel

def r12PhysicalRow (s : Fin 39) (j : Fin 27) : R12Desc :=
  (r12PhysicalRows s)[j.val]'(Nat.lt_of_lt_of_eq j.isLt (r12PhysicalChecks s).1.symm)

theorem r12PhysicalRow_valid (s : Fin 39) (j : Fin 27) :
    (r12PhysicalRow s j).valid :=
  of_decide_eq_true (List.all_eq_true.mp (r12PhysicalChecks s).2 _
    (List.getElem_mem (Nat.lt_of_lt_of_eq j.isLt (r12PhysicalChecks s).1.symm)))

theorem R12Desc.third_lt (r : R12Desc) (h : r.valid) : r.third<593 := by
  cases r with
  | unit m e => exact h.2.1
  | combo i t k e => exact h.2.2.1

def r12PhysicalThird (s : Fin 39) (j : Fin 27) : Fin 593 :=
  ⟨(r12PhysicalRow s j).third, (r12PhysicalRow s j).third_lt (r12PhysicalRow_valid s j)⟩

#print axioms r12PhysicalChecks
#print axioms r12PhysicalThird

end
end RectangularH3.SmallWide.Split183

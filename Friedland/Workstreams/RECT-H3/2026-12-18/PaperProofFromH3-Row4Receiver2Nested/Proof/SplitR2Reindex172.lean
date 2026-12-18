import SplitReceiver2NestedThird170

namespace RectangularH3.SmallWide.Split169
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split163

def r2SlotDecode (s : Fin 39) : Fin 27 ⊕ Fin 12 :=
  ( #[.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inl 11,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inl 12,.inr 6,.inr 7,.inr 8,.inr 9,.inr 10,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inl 20,.inr 11,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26] : Array (Fin 27 ⊕ Fin 12))[s.val]!

def r2SlotEncode : Fin 27 ⊕ Fin 12 → Fin 39 := Sum.elim r2UnitSlots r2NestedSlots

theorem r2_decode_unit (s : Fin 27) : r2SlotDecode (r2UnitSlots s)=.inl s := by
  fin_cases s <;> decide +kernel

theorem r2_decode_nested (s : Fin 12) : r2SlotDecode (r2NestedSlots s)=.inr s := by
  fin_cases s <;> decide +kernel

theorem r2_encode_decode (s : Fin 39) : r2SlotEncode (r2SlotDecode s)=s := by
  fin_cases s <;> decide +kernel

def r2SlotsEquiv : (Fin 27 ⊕ Fin 12) ≃ Fin 39 where
  toFun := r2SlotEncode
  invFun := r2SlotDecode
  left_inv := by rintro (s|s); exact r2_decode_unit s; exact r2_decode_nested s
  right_inv := r2_encode_decode

/-- Canonical column order used here: nested pure earlier, nested ordinary,
nested combinations, other ticket ordinary then pure, and completion last.
A later literal rank chart may use another order and must give its permutation. -/
def r2CanonicalIndex (s : Fin 12) (j : Fin 27) : Fin 27 :=
  let A : Array (Array (Fin 27)) := #[#[13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,11,12],#[14,13,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,11,12],#[14,15,13,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,11,12],#[14,15,16,13,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,11,12],#[14,15,16,17,13,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,11,12],#[14,15,16,17,18,13,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,11,12],#[19,20,21,22,23,24,25,26,6,7,8,9,10,11,12,13,14,15,16,17,18,0,1,2,3,4,5],#[20,19,21,22,23,24,25,26,6,7,8,9,10,11,12,13,14,15,16,17,18,0,1,2,3,4,5],#[20,21,19,22,23,24,25,26,6,7,8,9,10,11,12,13,14,15,16,17,18,0,1,2,3,4,5],#[21,22,23,20,24,25,26,7,8,9,10,11,12,13,14,15,16,17,18,19,0,1,2,3,4,5,6],#[21,22,23,24,20,25,26,7,8,9,10,11,12,13,14,15,16,17,18,19,0,1,2,3,4,5,6],#[11,12,13,14,15,16,10,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9]]
  (A[s.val]!)[j.val]!

def r2ReceiptIndex (s : Fin 12) (j : Fin 27) : Fin 27 :=
  let A : Array (Array (Fin 27)) := #[#[14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,11,12,13],#[14,15,16,17,18,19,20,21,22,23,24,25,26,1,0,2,3,4,5,6,7,8,9,10,11,12,13],#[14,15,16,17,18,19,20,21,22,23,24,25,26,2,0,1,3,4,5,6,7,8,9,10,11,12,13],#[14,15,16,17,18,19,20,21,22,23,24,25,26,3,0,1,2,4,5,6,7,8,9,10,11,12,13],#[14,15,16,17,18,19,20,21,22,23,24,25,26,4,0,1,2,3,5,6,7,8,9,10,11,12,13],#[14,15,16,17,18,19,20,21,22,23,24,25,26,5,0,1,2,3,4,6,7,8,9,10,11,12,13],#[21,22,23,24,25,26,8,9,10,11,12,13,14,15,16,17,18,19,20,0,1,2,3,4,5,6,7],#[21,22,23,24,25,26,8,9,10,11,12,13,14,15,16,17,18,19,20,1,0,2,3,4,5,6,7],#[21,22,23,24,25,26,8,9,10,11,12,13,14,15,16,17,18,19,20,2,0,1,3,4,5,6,7],#[20,21,22,23,24,25,26,7,8,9,10,11,12,13,14,15,16,17,18,19,3,0,1,2,4,5,6],#[20,21,22,23,24,25,26,7,8,9,10,11,12,13,14,15,16,17,18,19,4,0,1,2,3,5,6],#[17,18,19,20,21,22,23,24,25,26,6,0,1,2,3,4,5,7,8,9,10,11,12,13,14,15,16]]
  (A[s.val]!)[j.val]!

def r2CanonicalThirdLiteral (s : Fin 12) (j : Fin 27) : ℕ :=
  let A : Array (Array ℕ) := #[#[26,26,26,26,26,26,26,26,26,26,26,26,26,26,269,270,271,272,273,274,275,276,277,278,279,280,281],#[27,27,27,27,27,27,27,27,27,27,27,27,27,27,282,283,284,285,286,287,288,289,290,291,292,293,294],#[28,28,28,28,28,28,28,28,28,28,28,28,28,28,295,296,297,298,299,300,301,302,303,304,305,306,307],#[29,29,29,29,29,29,29,29,29,29,29,29,29,29,308,309,310,311,312,313,314,315,316,317,318,319,320],#[30,30,30,30,30,30,30,30,30,30,30,30,30,30,321,322,323,324,325,326,327,328,329,330,331,332,333],#[31,31,31,31,31,31,31,31,31,31,31,31,31,31,334,335,336,337,338,339,340,341,342,343,344,345,346],#[573,573,573,573,573,573,573,573,13,13,13,13,13,13,13,13,13,13,13,13,13,353,354,355,356,357,358],#[574,574,574,574,574,574,574,574,14,14,14,14,14,14,14,14,14,14,14,14,14,359,360,361,362,363,364],#[575,575,575,575,575,575,575,575,15,15,15,15,15,15,15,15,15,15,15,15,15,365,366,367,368,369,370],#[577,577,577,577,577,577,577,16,16,16,16,16,16,16,16,16,16,16,16,16,371,372,373,374,375,376,377],#[578,578,578,578,578,578,578,17,17,17,17,17,17,17,17,17,17,17,17,17,378,379,380,381,382,383,384],#[37,37,37,37,37,37,37,37,37,565,565,565,565,565,565,565,565,486,487,488,489,490,491,492,493,494,495]]
  (A[s.val]!)[j.val]!

def r2CanonicalMiddleLiteral (s : Fin 12) (j : Fin 27) : Option ℕ :=
  let A : Array (Array (Option ℕ)) := #[#[some 26,none,none,none,none,none,none,none,none,none,none,none,none,none,some 269,some 270,some 271,some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 279,some 280,some 281],#[some 26,some 27,none,none,none,none,none,none,none,none,none,none,none,none,some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294],#[some 26,some 27,some 28,none,none,none,none,none,none,none,none,none,none,none,some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 305,some 306,some 307],#[some 26,some 27,some 28,some 29,none,none,none,none,none,none,none,none,none,none,some 308,some 309,some 310,some 311,some 312,some 313,some 314,some 315,some 316,some 317,some 318,some 319,some 320],#[some 26,some 27,some 28,some 29,some 30,none,none,none,none,none,none,none,none,none,some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 330,some 331,some 332,some 333],#[some 26,some 27,some 28,some 29,some 30,some 31,none,none,none,none,none,none,none,none,some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346],#[some 573,none,none,none,none,none,none,none,some 13,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 353,some 354,some 355,some 356,some 357,some 358],#[some 573,some 574,none,none,none,none,none,none,some 14,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 359,some 360,some 361,some 362,some 363,some 364],#[some 573,some 574,some 575,none,none,none,none,none,some 15,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 365,some 366,some 367,some 368,some 369,some 370],#[some 573,some 574,some 575,some 577,none,none,none,some 16,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 371,some 372,some 373,some 374,some 375,some 376,some 377],#[some 573,some 574,some 575,some 577,some 578,none,none,some 17,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 378,some 379,some 380,some 381,some 382,some 383,some 384],#[some 26,some 27,some 28,some 29,some 30,some 31,some 37,none,none,some 565,some 559,some 560,some 561,some 562,some 563,some 564,some 566,some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495]]
  (A[s.val]!)[j.val]!

def r2ReceiptMiddleLiteral (s : Fin 12) (j : Fin 27) : Option ℕ :=
  let A : Array (Array (Option ℕ)) := #[#[some 269,some 270,some 271,some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 26,none,none,none,none,none,none,none,none,none,none,none,none,none],#[some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 27,some 26,none,none,none,none,none,none,none,none,none,none,none,none],#[some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 28,some 26,some 27,none,none,none,none,none,none,none,none,none,none,none],#[some 308,some 309,some 310,some 311,some 312,some 313,some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 29,some 26,some 27,some 28,none,none,none,none,none,none,none,none,none,none],#[some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 330,some 331,some 332,some 333,some 30,some 26,some 27,some 28,some 29,none,none,none,none,none,none,none,none,none],#[some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 31,some 26,some 27,some 28,some 29,some 30,none,none,none,none,none,none,none,none],#[some 353,some 354,some 355,some 356,some 357,some 358,some 13,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 573,none,none,none,none,none,none,none],#[some 359,some 360,some 361,some 362,some 363,some 364,some 14,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 574,some 573,none,none,none,none,none,none],#[some 365,some 366,some 367,some 368,some 369,some 370,some 15,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 575,some 573,some 574,none,none,none,none,none],#[some 371,some 372,some 373,some 374,some 375,some 376,some 377,some 16,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 577,some 573,some 574,some 575,none,none,none],#[some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 17,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 578,some 573,some 574,some 575,some 577,none,none],#[some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 37,some 26,some 27,some 28,some 29,some 30,some 31,none,none,some 565,some 559,some 560,some 561,some 562,some 563,some 564,some 566]]
  (A[s.val]!)[j.val]!


set_option maxHeartbeats 3000000 in
theorem r2_column_inverse1 (s : Fin 12) :
    ∀ j : Fin 27, r2ReceiptIndex s (r2CanonicalIndex s j)=j := by
  fin_cases s <;> decide +kernel

set_option maxHeartbeats 3000000 in
theorem r2_column_inverse2 (s : Fin 12) :
    ∀ j : Fin 27, r2CanonicalIndex s (r2ReceiptIndex s j)=j := by
  fin_cases s <;> decide +kernel

def r2ColumnEquiv (s : Fin 12) : Fin 27 ≃ Fin 27 where
  toFun := r2CanonicalIndex s
  invFun := r2ReceiptIndex s
  left_inv := r2_column_inverse1 s
  right_inv := r2_column_inverse2 s

set_option maxHeartbeats 3000000 in
theorem r2_column_receipt_exact (s : Fin 12) :
    ∀ j : Fin 27,
      r2ReceiptMiddleLiteral s (r2CanonicalIndex s j)=r2CanonicalMiddleLiteral s j ∧
      (r2NestedThirdReceipt s)[(r2CanonicalIndex s j).val]! =r2CanonicalThirdLiteral s j := by
  fin_cases s <;> decide +kernel

def r2CanonicalThird (s : Fin 12) (j : Fin 27) : Fin 593 :=
  r2NestedThird s (r2ColumnEquiv s j)

theorem r2_canonical_third_exact (s : Fin 12) (j : Fin 27) :
    (r2CanonicalThird s j).val=r2CanonicalThirdLiteral s j :=
  (r2_nested_third_mark_receipt s _).trans (r2_column_receipt_exact s j).2

theorem r2_canonical_third_of_full
    (z : ListOf 593 118) (G : Matrix (Fin 118) (Fin 39) ℂ)
    (h : ∀ t : Exterior roster next 2, vecMul (z t.val) G=axis (thirdAssigned 2 t.val))
    (s : Fin 12) (j : Fin 27) :
    vecMul (z (r2CanonicalThird s j)) G=axis (r2NestedSlots s) :=
  r2_nested_third_of_full z G h s _

#print axioms r2SlotsEquiv
#print axioms r2_column_receipt_exact
#print axioms r2_canonical_third_of_full
end RectangularH3.SmallWide.Split169

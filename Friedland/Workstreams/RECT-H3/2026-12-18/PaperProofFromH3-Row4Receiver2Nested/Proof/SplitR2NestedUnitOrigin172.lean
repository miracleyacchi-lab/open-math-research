import SplitR2UnitOrigin171
import SplitReceiver2NestedThird170

namespace RectangularH3.SmallWide.Split171
open RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split169
open RectangularH3.SmallWide.Split168
noncomputable section

/-- None denotes an actual masked core combination, not a unit label. -/
def r2NestedUnitList (s : Fin 12) : List (Option ℕ) := match s.val with
  | 0 => [some 269,some 270,some 271,some 272,some 273,some 274,some 275,some 276,some 277,some 278,some 279,some 280,some 281,some 26,none,none,none,none,none,none,none,none,none,none,none,none,none]
  | 1 => [some 282,some 283,some 284,some 285,some 286,some 287,some 288,some 289,some 290,some 291,some 292,some 293,some 294,some 27,some 26,none,none,none,none,none,none,none,none,none,none,none,none]
  | 2 => [some 295,some 296,some 297,some 298,some 299,some 300,some 301,some 302,some 303,some 304,some 305,some 306,some 307,some 28,some 26,some 27,none,none,none,none,none,none,none,none,none,none,none]
  | 3 => [some 308,some 309,some 310,some 311,some 312,some 313,some 314,some 315,some 316,some 317,some 318,some 319,some 320,some 29,some 26,some 27,some 28,none,none,none,none,none,none,none,none,none,none]
  | 4 => [some 321,some 322,some 323,some 324,some 325,some 326,some 327,some 328,some 329,some 330,some 331,some 332,some 333,some 30,some 26,some 27,some 28,some 29,none,none,none,none,none,none,none,none,none]
  | 5 => [some 334,some 335,some 336,some 337,some 338,some 339,some 340,some 341,some 342,some 343,some 344,some 345,some 346,some 31,some 26,some 27,some 28,some 29,some 30,none,none,none,none,none,none,none,none]
  | 6 => [some 353,some 354,some 355,some 356,some 357,some 358,some 13,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 573,none,none,none,none,none,none,none]
  | 7 => [some 359,some 360,some 361,some 362,some 363,some 364,some 14,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 574,some 573,none,none,none,none,none,none]
  | 8 => [some 365,some 366,some 367,some 368,some 369,some 370,some 15,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 575,some 573,some 574,none,none,none,none,none]
  | 9 => [some 371,some 372,some 373,some 374,some 375,some 376,some 377,some 16,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 577,some 573,some 574,some 575,none,none,none]
  | 10 => [some 378,some 379,some 380,some 381,some 382,some 383,some 384,some 17,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,some 578,some 573,some 574,some 575,some 577,none,none]
  | 11 => [some 486,some 487,some 488,some 489,some 490,some 491,some 492,some 493,some 494,some 495,some 37,some 26,some 27,some 28,some 29,some 30,some 31,none,none,some 565,some 559,some 560,some 561,some 562,some 563,some 564,some 566]
  | _ => []

def nestedUnitOK : Option ℕ × ℕ → Bool
  | (none,_) => true
  | (some n,e) => decide (n<593 ∧ rule2 n e)

theorem r2NestedUnitCheck (s : Fin 12) :
    (r2NestedUnitList s).length=27 ∧
    ((r2NestedUnitList s).zip (r2NestedThirdReceipt s)).all nestedUnitOK=true := by
  fin_cases s <;> decide +kernel

def r2NestedUnitLabel (s : Fin 12) (j : Fin 27) : Option ℕ :=
  (r2NestedUnitList s)[j.val]'(Nat.lt_of_lt_of_eq j.isLt (r2NestedUnitCheck s).1.symm)

theorem r2_nested_unit_ok (s : Fin 12) (j : Fin 27) (n : ℕ)
    (hn : r2NestedUnitLabel s j=some n) :
    n<593 ∧ rule2 n (r2NestedThird s j).val := by
  have hthird : (r2NestedThirdReceipt s).length=27 := by fin_cases s <;> decide +kernel
  have hj : j.val<((r2NestedUnitList s).zip (r2NestedThirdReceipt s)).length := by
    rw [List.length_zip,(r2NestedUnitCheck s).1,hthird,min_self]
    exact j.isLt
  have h := List.all_eq_true.mp (r2NestedUnitCheck s).2 _ (List.getElem_mem hj)
  rw [List.getElem_zip] at h
  change nestedUnitOK (r2NestedUnitLabel s j,_) = true at h
  rw [hn] at h
  rw [r2_nested_third_mark_receipt,
    getElem!_pos (r2NestedThirdReceipt s) j.val (Nat.lt_of_lt_of_eq j.isLt hthird.symm)]
  exact of_decide_eq_true h

/-- Genuine origins for every unit column inside the 12 mixed/nested
seats, in the receipt order; the same raw middle and third tuples are used. -/
theorem r2_nested_unit_origin (F : Frames) (x : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw x) (lab roster g)) (Hc F x g))
    (hP : ∀ i (j : Pick i),
      (((labels (midRaw x) (lab roster i))*Hc F x (next i)).submatrix j id).det≠0)
    (s : Fin 12) (j : Fin 27) (n : ℕ) (hn : r2NestedUnitLabel s j=some n) :
    box (axis (2 : Fin 15)) (midRaw x ⟨n,(r2_nested_unit_ok s j n hn).1⟩)
      (z (r2NestedThird s j)) ∈ sameRaw roster next address (midRaw x) z :=
  recognized_origin 2 F x z hF hP _ _ (recognize2 (r2_nested_unit_ok s j n hn).2)

#print axioms r2_nested_unit_origin
end
end RectangularH3.SmallWide.Split171

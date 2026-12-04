import Std

namespace Erdos1052.SparseTag

/-- The value at the fixed positive base is the tag. -/
structure Calibration where
  multiplier : Nat
  offset : Nat
  base : Nat
  offset_lt : offset < multiplier
  base_pos : 0 < base

def Calibration.affine (c : Calibration) (z : Nat) : Nat :=
  c.multiplier * z - c.offset

def Calibration.tag (c : Calibration) : Nat := c.affine c.base

theorem Calibration.affine_pos (c : Calibration) {z : Nat} (hz : 0 < z) :
    0 < c.affine z := by
  have h : c.multiplier ≤ c.multiplier * z := by
    simpa using Nat.mul_le_mul_left c.multiplier (show 1 ≤ z from hz)
  have := c.offset_lt
  unfold Calibration.affine
  omega

theorem Calibration.tag_pos (c : Calibration) : 0 < c.tag :=
  c.affine_pos c.base_pos

/-- The signed rewriting must precede removing the varying multiplier. -/
theorem rewrite_calibrated (m u b x : Int) :
    m * x - u = (m * b - u) + m * (x - b) := by
  rw [Int.mul_sub]
  omega

/-- This identifies the natural model with the signed map for positive inputs. -/
theorem Calibration.cast_affine (c : Calibration) {x : Nat} (hx : 0 < x) :
    (c.affine x : Int) = (c.multiplier : Int) * x - c.offset := by
  have hm : c.multiplier ≤ c.multiplier * x := by
    simpa using Nat.mul_le_mul_left c.multiplier (show 1 ≤ x from hx)
  unfold Calibration.affine
  rw [Int.ofNat_sub (Nat.le_trans (Nat.le_of_lt c.offset_lt) hm), Int.natCast_mul]

/-- Setting the signed slope to zero means returning the original tag, even
    when the calibration base exceeds the recursively pruned child. -/
theorem Calibration.reset_signed (c : Calibration) (cut : Bool) {x : Nat} (hx : 0 < x) :
    ((if cut then c.tag else c.affine x : Nat) : Int) =
      (c.tag : Int) + (if cut then 0 else (c.multiplier : Int)) * ((x : Int) - c.base) := by
  cases cut with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Calibration.cast_affine c hx]
    change _ = ((c.affine c.base : Nat) : Int) + _
    rw [Calibration.cast_affine c c.base_pos]
    exact rewrite_calibrated _ _ _ _
  | true => simp

/-- Multiplications encode products of arbitrarily many children, including none.
    The row's two-exponent is h+1. Word labels may repeat or be nested. -/
inductive ForestExpr (ι : Type) where
  | one
  | tip (label : Nat) (positive : 0 < label)
  | times (left right : ForestExpr ι)
  | row (h w : Nat) (children : ForestExpr ι)
  | word (i : ι) (child : ForestExpr ι)

def eval {ι : Type} (c : ι → Calibration) (reset : ι → Bool) : ForestExpr ι → Nat
  | .one => 1
  | .tip n _ => n
  | .times l r => eval c reset l * eval c reset r
  | .row h w children => 2^(h+1) * 5^w * eval c reset children - 1
  | .word i child => if reset i then (c i).tag else (c i).affine (eval c reset child)

theorem row_pos (h w z : Nat) (hz : 0 < z) : 0 < 2^(h+1) * 5^w * z - 1 := by
  have hprod : 0 < 2^h * 5^w * z :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) hz
  have heq : 2^(h+1) * 5^w * z = (2^h * 5^w * z) * 2 := by
    rw [Nat.pow_succ]
    ac_rfl
  rw [heq]
  omega

theorem eval_pos {ι : Type} (c : ι → Calibration) (reset : ι → Bool) (e : ForestExpr ι) :
    0 < eval c reset e := by
  induction e with
  | one => exact Nat.zero_lt_one
  | tip n hn => exact hn
  | times l r hl hr => exact Nat.mul_pos hl hr
  | row h w e ih => exact row_pos h w _ ih
  | word i e ih =>
    simp only [eval]
    split
    · exact (c i).tag_pos
    · exact (c i).affine_pos ih

def rootProduct {ι : Type} (c : ι → Calibration) (reset : ι → Bool)
    (roots : List (ForestExpr ι)) : Nat := (roots.map (eval c reset)).prod

theorem rootProduct_pos {ι : Type} (c : ι → Calibration) (reset : ι → Bool)
    (roots : List (ForestExpr ι)) : 0 < rootProduct c reset roots := by
  induction roots with
  | nil => exact Nat.zero_lt_one
  | cons r rs ih => exact Nat.mul_pos (eval_pos c reset r) ih

theorem truncated_ne_one {ι : Type} (c : ι → Calibration) (reset : ι → Bool)
    (roots : List (ForestExpr ι)) (C : Nat) (hC : 2 ≤ C) :
    C * rootProduct c reset roots ≠ 1 := by
  have hp := rootProduct_pos c reset roots
  have h : C ≤ C * rootProduct c reset roots := by
    simpa using Nat.mul_le_mul_left C (show 1 ≤ rootProduct c reset roots from hp)
  omega

#print axioms rewrite_calibrated
#print axioms Calibration.cast_affine
#print axioms Calibration.reset_signed
#print axioms eval_pos
#print axioms truncated_ne_one

end Erdos1052.SparseTag

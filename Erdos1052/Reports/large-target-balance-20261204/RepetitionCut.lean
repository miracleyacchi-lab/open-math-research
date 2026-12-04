import Std

namespace Erdos1052.RepetitionCut

/-- A signed cleared expression in the localization of the integers at 2. -/
structure OddFraction where
  num : Int
  den : Int
  odd : den % 2 = 1

theorem odd_product {a b : Int} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    (a * b) % 2 = 1 := by
  rw [Int.mul_emod, ha, hb]
  decide

def literal (n : Int) : OddFraction := ⟨n, 1, by decide⟩

def minus (u v : OddFraction) : OddFraction :=
  ⟨u.num * v.den - v.num * u.den, u.den * v.den, odd_product u.odd v.odd⟩

def times (u v : OddFraction) : OddFraction :=
  ⟨u.num * v.num, u.den * v.den, odd_product u.odd v.odd⟩

theorem retained_or_deleted_predecessor (cut : Bool) (h : Int) :
    ((if cut then 0 else 2 * h) - 1) % 2 = 1 := by
  cases cut <;> simp <;> omega

def dividePredecessor (u : OddFraction) (cut : Bool) (h : Int) : OddFraction :=
  ⟨u.num, u.den * ((if cut then 0 else 2 * h) - 1),
    odd_product u.odd (retained_or_deleted_predecessor cut h)⟩

/-- After clearing the odd denominator this is twice the truncated product
    being different from one. Numerators may have either sign. -/
theorem twice_ne_one (u : OddFraction) : 2 * u.num ≠ u.den := by
  have := u.odd
  omega

#print axioms odd_product
#print axioms retained_or_deleted_predecessor
#print axioms dividePredecessor
#print axioms twice_ne_one
end Erdos1052.RepetitionCut

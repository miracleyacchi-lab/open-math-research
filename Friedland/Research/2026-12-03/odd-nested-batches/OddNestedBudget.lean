import Mathlib

namespace ResearchVerification

/-- Exact bounds on the even remainder in a width 2h+1 block. -/
theorem oddNestedEvenRemainder (h m : ℤ) (hh : 1 ≤ h) (hm : 1 ≤ m)
    (hmh : m ≤ h) :
    (m-1)*(2*h+1) ≤ 2*m*h ∧ 2*m*h < m*(2*h+1) := by
  constructor
  · nlinarith
  · nlinarith

/-- Exact bounds on the odd remainder in a width 2h+1 block. -/
theorem oddNestedOddRemainder (h m : ℤ) (hm : 0 ≤ m) (hmh : m < h) :
    m*(2*h+1) ≤ (2*m+1)*h ∧ (2*m+1)*h < (m+1)*(2*h+1) := by
  constructor
  · nlinarith
  · nlinarith

/-- At a nested stage, a deletion and previous pairs leave two available labels. -/
theorem oddNestedPairCapacity (j : ℤ) :
    (2*j+1)-1-2*(j-1) = 2 := by ring

/-- Dimension count for the odd-core perfect family. -/
theorem oddNestedFamilyPerfect (h L b : ℤ)
    (hb : 2*b = (h+1)*(h+1+(2*h+1)*L)) :
    let a := h+3
    let c := (2*h+1)*L
    let r := (h+1)*c
    r*(a+b+c-2) = a*b*c := by
  dsimp
  linear_combination -((2*h+1)*L) * hb

end ResearchVerification

import Mathlib

namespace ResearchVerification

theorem evenSquareMixedTailIdentity (s m : ℤ) :
    s * m ^ 2 = s * (m - (s - 1)) * (m + (s - 1)) + s * (s - 1) ^ 2 := by
  ring

theorem evenSquareMixedTailBounds (s m : ℤ) (hs : 2 ≤ s)
    (h : s * (s - 1) ^ 2 ≤ m + (s - 1)) :
    s * (m - (s - 1)) * (m + (s - 1)) < s * m ^ 2 ∧
      s * m ^ 2 ≤ (s * (m - (s - 1)) + 1) * (m + (s - 1)) := by
  have hs0 : 0 < s := by omega
  have hs1 : 0 < s - 1 := by omega
  have hp : 0 < s * (s - 1) ^ 2 := by positivity
  constructor
  · calc
      _ < s * (m - (s - 1)) * (m + (s - 1)) + s * (s - 1) ^ 2 := by
        linarith only [hp]
      _ = s * m ^ 2 := (evenSquareMixedTailIdentity s m).symm
  · calc
      s * m ^ 2 = s * (m - (s - 1)) * (m + (s - 1)) + s * (s - 1) ^ 2 :=
        evenSquareMixedTailIdentity s m
      _ ≤ s * (m - (s - 1)) * (m + (s - 1)) + (m + (s - 1)) := by
        linarith only [h]
      _ = _ := by ring

end ResearchVerification

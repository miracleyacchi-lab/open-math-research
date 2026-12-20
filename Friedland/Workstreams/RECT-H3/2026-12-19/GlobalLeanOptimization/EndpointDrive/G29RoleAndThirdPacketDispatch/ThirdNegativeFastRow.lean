import ThirdNegativeFastThreshold
namespace RectangularH3.ThirdNegativeArithmetic

def fastCandidate (a b : Nat) : Bool :=
  decide (9≤a ∧ a≤b ∧ a<116 ∧ b≤upper a) &&
  decide (literalRank a b % a ≠ 0) &&
  !isFour a b &&
  decide (17≤b → literalRank a b ≠ (a*(2*b+3)+3)/4) &&
  fastBand a b

theorem fastCandidate_eq (a b : Nat) : fastCandidate a b = negativeCandidate a b := by
  by_cases h : 9≤a ∧ a≤b ∧ a<116 ∧ b≤upper a
  · simp only [fastCandidate, negativeCandidate, fastBand_eq_any h.1 h.2.1]
  · simp [fastCandidate, negativeCandidate, h]

def fastRowMatches (a : Nat) : Bool :=
  (List.range (upper a+1)).all
    (fun b => (fastCandidate a b && !(unifiedMasks[a]!).testBit b && !(wingMasks[a]!).testBit b)
      == (remainingMasks[a]!).testBit b)

theorem fastRowMatches_eq (a : Nat) : fastRowMatches a = rowMatches a := by
  simp only [fastRowMatches, rowMatches, unresolvedCandidate, fastCandidate_eq]

#print axioms fastCandidate_eq
#print axioms fastRowMatches_eq
end RectangularH3.ThirdNegativeArithmetic

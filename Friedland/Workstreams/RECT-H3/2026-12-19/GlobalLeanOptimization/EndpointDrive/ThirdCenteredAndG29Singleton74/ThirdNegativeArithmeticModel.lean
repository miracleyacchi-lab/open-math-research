import ThirdNegativeArithmeticData
import Mathlib.Data.Nat.Basic
namespace RectangularH3.ThirdNegativeArithmetic

def upper (a : Nat) : Nat := if a < 25 then (3*a-1)*(2*a-1)/2 else 695
def literalRank (a b : Nat) : Nat :=
  let c := a+b+1
  (a*b*c+(a+b+c-2)-1)/(a+b+c-2)
def isFour (a b : Nat) : Bool :=
  [(10,10),(11,16),(12,12),(12,14)].contains (a,b)
def negativeAt (a b s : Nat) : Bool :=
  let r := literalRank a b
  let L := a+b-2
  let E := a*b-r
  decide (s*(L-s+1)≤E ∧ E<(s+1)*(L-s) ∧ s*L<E)

def negativeCandidate (a b : Nat) : Bool :=
  decide (9≤a ∧ a≤b ∧ a<116 ∧ b≤upper a) &&
  decide (literalRank a b % a ≠ 0) &&
  !isFour a b &&
  decide (17≤b → literalRank a b ≠ (a*(2*b+3)+3)/4) &&
  (List.range a).any (negativeAt a b)

def unresolvedCandidate (a b : Nat) : Bool :=
  negativeCandidate a b && !(unifiedMasks[a]!).testBit b && !(wingMasks[a]!).testBit b

def rowMatches (a : Nat) : Bool :=
  (List.range (upper a+1)).all
    (fun b => unresolvedCandidate a b == (remainingMasks[a]!).testBit b)

theorem readback_of_rowMatches {a b : Nat}
    (h : rowMatches a = true) (hb : b ≤ upper a) :
    unresolvedCandidate a b = (remainingMasks[a]!).testBit b := by
  exact beq_iff_eq.mp (List.all_eq_true.mp h b (List.mem_range.mpr (by omega)))

#print axioms readback_of_rowMatches
end RectangularH3.ThirdNegativeArithmetic

namespace RectangularH3.ThirdNegativeArithmetic

theorem negativeCandidate_iff {a b : Nat} :
    negativeCandidate a b = true ↔
      (9≤a ∧ a≤b ∧ a<116 ∧ b≤upper a) ∧
      literalRank a b % a ≠ 0 ∧ isFour a b = false ∧
      (17≤b → literalRank a b ≠ (a*(2*b+3)+3)/4) ∧
      ∃ s, s<a ∧ s*(a+b-2-s+1) ≤ a*b-literalRank a b ∧
        a*b-literalRank a b < (s+1)*(a+b-2-s) ∧ s*(a+b-2)<a*b-literalRank a b := by
  simp only [negativeCandidate, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true, List.mem_range, negativeAt]
  cases h : isFour a b <;> simp [and_assoc]

theorem window_iff {a b : Nat} :
    a<116 ∧ b≤upper a ↔
      ((a<25 ∧ 2*b≤(3*a-1)*(2*a-1)) ∨ (25≤a ∧ a<116 ∧ b<696)) := by
  unfold upper
  by_cases h : a<25 <;> simp [h] <;> omega

#print axioms negativeCandidate_iff
#print axioms window_iff
end RectangularH3.ThirdNegativeArithmetic

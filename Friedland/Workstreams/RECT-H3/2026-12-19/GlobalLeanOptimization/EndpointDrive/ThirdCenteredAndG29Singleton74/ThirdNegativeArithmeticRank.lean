import ThirdNegativeArithmeticModel
import Target
namespace RectangularH3.ThirdNegativeArithmetic

/-- The arithmetic checker uses the original expected rank, not a
nearby real quotient or a rounded surrogate. -/
theorem literalRank_eq_expected (a b : Nat) :
    literalRank a b = RectangularH3.expected a b (a+b+1) := by rfl

#print axioms literalRank_eq_expected
end RectangularH3.ThirdNegativeArithmetic

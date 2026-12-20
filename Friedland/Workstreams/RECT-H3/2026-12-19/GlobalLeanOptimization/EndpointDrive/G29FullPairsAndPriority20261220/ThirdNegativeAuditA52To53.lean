import ThirdNegativeArithmeticModel
namespace RectangularH3.ThirdNegativeArithmetic
set_option maxRecDepth 22000
set_option maxHeartbeats 26000000
theorem auditedRows52To53 : ([52, 53] : List Nat).all rowMatches = true := by decide +kernel
#print axioms auditedRows52To53
end RectangularH3.ThirdNegativeArithmetic

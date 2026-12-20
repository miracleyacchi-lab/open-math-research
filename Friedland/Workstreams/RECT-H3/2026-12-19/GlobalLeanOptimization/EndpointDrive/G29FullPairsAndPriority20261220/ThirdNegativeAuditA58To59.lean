import ThirdNegativeArithmeticModel
namespace RectangularH3.ThirdNegativeArithmetic
set_option maxRecDepth 22000
set_option maxHeartbeats 26000000
theorem auditedRows58To59 : ([58, 59] : List Nat).all rowMatches = true := by decide +kernel
#print axioms auditedRows58To59
end RectangularH3.ThirdNegativeArithmetic

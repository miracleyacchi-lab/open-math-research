import ThirdNegativeArithmeticModel
namespace RectangularH3.ThirdNegativeArithmetic
set_option maxRecDepth 22000
set_option maxHeartbeats 26000000
theorem auditedRows66To67 : ([66, 67] : List Nat).all rowMatches = true := by decide +kernel
#print axioms auditedRows66To67
end RectangularH3.ThirdNegativeArithmetic

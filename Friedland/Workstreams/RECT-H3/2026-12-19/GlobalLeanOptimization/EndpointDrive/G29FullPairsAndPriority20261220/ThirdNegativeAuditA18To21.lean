import ThirdNegativeArithmeticModel
namespace RectangularH3.ThirdNegativeArithmetic
set_option maxRecDepth 22000
set_option maxHeartbeats 26000000
theorem auditedRows18To21 : ([18, 19, 20, 21] : List Nat).all rowMatches = true := by decide +kernel
#print axioms auditedRows18To21
end RectangularH3.ThirdNegativeArithmetic

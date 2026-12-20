import ThirdNegativeArithmeticModel
namespace RectangularH3.ThirdNegativeArithmetic
set_option maxRecDepth 22000
set_option maxHeartbeats 26000000
theorem auditedRows22To25 : ([22, 23, 25] : List Nat).all rowMatches = true := by decide +kernel
#print axioms auditedRows22To25
end RectangularH3.ThirdNegativeArithmetic

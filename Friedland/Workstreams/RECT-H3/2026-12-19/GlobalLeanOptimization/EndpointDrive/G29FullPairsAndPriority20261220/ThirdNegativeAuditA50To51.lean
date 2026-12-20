import ThirdNegativeArithmeticModel
namespace RectangularH3.ThirdNegativeArithmetic
set_option maxRecDepth 22000
set_option maxHeartbeats 26000000
theorem auditedRows50To51 : ([50, 51] : List Nat).all rowMatches = true := by decide +kernel
#print axioms auditedRows50To51
end RectangularH3.ThirdNegativeArithmetic

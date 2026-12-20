import ThirdNegativeArithmeticModel
namespace RectangularH3.ThirdNegativeArithmetic
set_option maxRecDepth 22000
set_option maxHeartbeats 26000000
theorem auditedRows10To13 : ([10, 11, 12, 13] : List Nat).all rowMatches = true := by decide +kernel
#print axioms auditedRows10To13
end RectangularH3.ThirdNegativeArithmetic

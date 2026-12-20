import ThirdNegativeArithmeticModel
namespace RectangularH3.ThirdNegativeArithmetic
set_option maxRecDepth 22000
set_option maxHeartbeats 26000000
theorem auditedRows48To49 : ([48, 49] : List Nat).all rowMatches = true := by decide +kernel
#print axioms auditedRows48To49
end RectangularH3.ThirdNegativeArithmetic

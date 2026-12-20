import ThirdNegativeArithmeticModel
namespace RectangularH3.ThirdNegativeArithmetic
set_option maxRecDepth 22000
set_option maxHeartbeats 26000000
theorem auditedRows62To63 : ([62, 63] : List Nat).all rowMatches = true := by decide +kernel
#print axioms auditedRows62To63
end RectangularH3.ThirdNegativeArithmetic

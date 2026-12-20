import ThirdNegativeArithmeticModel
namespace RectangularH3.ThirdNegativeArithmetic
set_option maxRecDepth 22000
set_option maxHeartbeats 26000000
theorem auditedRows68To69 : ([68, 69] : List Nat).all rowMatches = true := by decide +kernel
#print axioms auditedRows68To69
end RectangularH3.ThirdNegativeArithmetic

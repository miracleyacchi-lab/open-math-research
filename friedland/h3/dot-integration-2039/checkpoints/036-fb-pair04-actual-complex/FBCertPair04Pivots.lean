import FBCertPair04InvS
open Matrix
open scoped BigOperators
namespace RectangularH3.FBOriginalV24.FBCertPair04
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 32000000
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
theorem pivotANat : ∀ (i : Fin 19) (j : Fin 19), ANat (pA i) j%1009=IAA i j := by decide +kernel
theorem pivotA : (A0).submatrix pA id = natZMatrix 1009 IAA := by
  ext i j
  have h := congrArg (fun t : Nat => (t : K)) (pivotANat i j)
  simpa [A0,natRectMatrix,natZMatrix] using h

theorem pivotBNat : ∀ (i : Fin 20) (j : Fin 20), BNat (pB i) j%1009=IBA i j := by decide +kernel
theorem pivotB : (BT).submatrix pB id = natZMatrix 1009 IBA := by
  ext i j
  have h := congrArg (fun t : Nat => (t : K)) (pivotBNat i j)
  simpa [BT,natRectMatrix,natZMatrix] using h

theorem pivotSNat : ∀ (i : Fin 20) (j : Fin 20), SNat (pS i) j%1009=ISA i j := by decide +kernel
theorem pivotS : (natRectMatrix 1009 SNat).submatrix pS id = natZMatrix 1009 ISA := by
  ext i j
  have h := congrArg (fun t : Nat => (t : K)) (pivotSNat i j)
  simpa [natRectMatrix,natZMatrix] using h

end RectangularH3.FBOriginalV24.FBCertPair04

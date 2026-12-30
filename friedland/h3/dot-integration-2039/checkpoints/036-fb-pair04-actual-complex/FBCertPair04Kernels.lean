import FBCertPair04AnnB
open Matrix
open scoped BigOperators
namespace RectangularH3.FBOriginalV24.FBCertPair04
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 32000000
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
theorem identityANat : ∀ (i : Fin 1) (j : Fin 1), J i (fA j) = (if i=j then 1 else 0) := by decide +kernel
theorem identityA (i j : Fin 1) : JJ i (fA j) = if i=j then 1 else 0 := by
  have h := congrArg (fun t : Nat => (t : K)) (identityANat i j)
  by_cases e : i=j <;> simpa [JJ,natRectMatrix,e] using h
theorem identityBNat : ∀ (i : Fin 5) (j : Fin 5), F i (fB j) = (if i=j then 1 else 0) := by decide +kernel
theorem identityB (i j : Fin 5) : FF i (fB j) = if i=j then 1 else 0 := by
  have h := congrArg (fun t : Nat => (t : K)) (identityBNat i j)
  by_cases e : i=j <;> simpa [FF,natRectMatrix,e] using h
theorem ontoA : Function.Surjective (A0.submatrix pA id).mulVec := by
  rw [pivotA]
  exact Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨_,IAinverse⟩
theorem ontoB : Function.Surjective (BT.submatrix pB id).mulVec := by
  rw [pivotB]
  exact Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨_,IBinverse⟩
theorem kernelA : ∀ x : Fin 20→K, JJ.mulVec x=0 → ∃ v, A0.mulVec v=x :=
  kernel_of_literal_pivots A0 JJ pA fA coverA annA identityA ontoA
theorem kernelB : ∀ x : Fin 25→K, FF.mulVec x=0 → ∃ v, BT.mulVec v=x :=
  kernel_of_literal_pivots BT FF pB fB coverB annB identityB ontoB
theorem ontoF : Function.Surjective FF.mulVec := onto_of_literal_free FF fB identityB
-- Actual full sender and receiver radial ranks, including fixed marks.
theorem senderRadialMod : Function.Surjective (natRectMatrix 1009 SNat).transpose.mulVec := by
  apply onto_of_selected_columns _ pS
  have e : ((natRectMatrix 1009 SNat).transpose.submatrix id pS) = (natZMatrix 1009 ISA).transpose := by
    rw [←pivotS]
    rfl
  rw [e]
  exact transpose_onto_of_right_inverse _ _ ISinverse
theorem receiverRadialMod : Function.Surjective BT.transpose.mulVec := by
  apply onto_of_selected_columns _ pB
  have e : (BT.transpose.submatrix id pB) = (natZMatrix 1009 IBA).transpose := by
    rw [←pivotB]
    rfl
  rw [e]
  exact transpose_onto_of_right_inverse _ _ IBinverse
end RectangularH3.FBOriginalV24.FBCertPair04

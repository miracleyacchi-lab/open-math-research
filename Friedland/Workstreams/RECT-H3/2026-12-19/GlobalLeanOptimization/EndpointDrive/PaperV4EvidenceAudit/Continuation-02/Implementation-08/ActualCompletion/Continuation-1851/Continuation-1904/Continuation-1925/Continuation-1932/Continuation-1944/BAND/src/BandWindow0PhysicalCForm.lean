import BandWindow0ActualInput
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
set_option maxRecDepth 1400
set_option maxHeartbeats 350000

/-- Generic notation for the literal 13-term rows, specialized below
to the checked thin axes and the already recorded pair basis. -/
def win0CSmallForm
    (X Y : Fin 13 → ZMod 1009)
    (N : Matrix (Fin 13 × Fin 13) (Fin 34) (ZMod 1009)) :
    Matrix (Fin 24) (Fin 34) (ZMod 1009) := fun r f =>
  match win0ArmIndex r with
  | .inl i => ∑ j : Fin 13, Y j * N (i.val,j) f
  | .inr j => ∑ i : Fin 13, X i * N (i,j.val) f

theorem win0_C_form (X Y : Fin 13 → ZMod 1009)
    (N : Matrix (Fin 13 × Fin 13) (Fin 34) (ZMod 1009)) :
    (retainedArmRows X Y * N).submatrix win0ArmIndex id = win0CSmallForm X Y N := by
  apply Matrix.ext
  intro r f
  calc
    _ = (retainedArmRows X Y).mulVec (fun p => N p f) (win0ArmIndex r) := by
      rw [Matrix.submatrix_apply,id_eq,Matrix.mul_apply,Matrix.mulVec_apply_eq_sum]
    _ = _ := by
      unfold win0CSmallForm
      cases win0ArmIndex r with
      | inl i => exact retainedArmRows_left X Y (fun p => N p f) i
      | inr j => exact retainedArmRows_right X Y (fun p => N p f) j



#print axioms win0_C_form
end RectangularH3.LowDeficit.BAND

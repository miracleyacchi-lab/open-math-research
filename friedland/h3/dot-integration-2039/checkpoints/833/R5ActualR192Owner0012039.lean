import R5ActualR192Owner0002039
import R5ActualR192Owner001PureRows2039
import R5Packedr192_owner001Projected2039
import R5Packedr192_owner001RREF2039
open Matrix
open RectangularH3.FBOriginalV24
namespace FACombo.R5.R5ActualR1922039
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨prime192⟩
def Owner001Selection : Fin 32↪Arm 13 21 := Owner000Selection
def Owner001Physical := ownerPhysicalUniform192 1 Owner000Sel Owner000Sel_ok
theorem Owner001Products : Owner001Physical*radialW=R5Packedr192_owner001Projected2039.data.result 32 81 1009 ∧
    R5Packedr192_owner001RREF2039.data.L 32 32 1009*(Owner001Physical*radialW)=R5Packedr192_owner001RREF2039.data.result 32 81 1009 := by
  apply ownerTwoProducts_uniform192 1 Owner000Sel Owner000Sel_ok R5Packedr192_owner001Projected2039.data R5Packedr192_owner001RREF2039.data
  · exact Owner001PureWidth
  · exact Owner001PureRead
  · rfl
  · rfl
  · exact R5Packedr192_owner001Projected2039.data_valid
  · exact R5Packedr192_owner001RREF2039.data_valid
theorem Owner001Projected : Owner001Physical*radialW=R5Packedr192_owner001Projected2039.data.result 32 81 1009 := Owner001Products.1
def Owner001Mix := R5Packedr192_owner001RREF2039.data.L 32 32 1009
def Owner001PaperA := R5Packedr192_owner001RREF2039.data.result 32 81 1009
theorem Owner001Mixed : Owner001Mix*(Owner001Physical*radialW)=Owner001PaperA := Owner001Products.2
#print axioms Owner001Products
#print axioms Owner001Projected
#print axioms Owner001Mixed
end
end FACombo.R5.R5ActualR1922039


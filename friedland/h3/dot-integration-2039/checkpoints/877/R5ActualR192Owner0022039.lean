import R5ActualR192Owner0002039
import R5ActualR192Owner002PureRows2039
import R5Packedr192_owner002Projected2039
import R5Packedr192_owner002RREF2039
open Matrix
open RectangularH3.FBOriginalV24
namespace FACombo.R5.R5ActualR1922039
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨prime192⟩
def Owner002Selection : Fin 32↪Arm 13 21 := Owner000Selection
def Owner002Physical := ownerPhysicalUniform192 2 Owner000Sel Owner000Sel_ok
theorem Owner002Products : Owner002Physical*radialW=R5Packedr192_owner002Projected2039.data.result 32 81 1009 ∧
    R5Packedr192_owner002RREF2039.data.L 32 32 1009*(Owner002Physical*radialW)=R5Packedr192_owner002RREF2039.data.result 32 81 1009 := by
  apply ownerTwoProducts_uniform192 2 Owner000Sel Owner000Sel_ok R5Packedr192_owner002Projected2039.data R5Packedr192_owner002RREF2039.data
  · exact Owner002PureWidth
  · exact Owner002PureRead
  · rfl
  · rfl
  · exact R5Packedr192_owner002Projected2039.data_valid
  · exact R5Packedr192_owner002RREF2039.data_valid
theorem Owner002Projected : Owner002Physical*radialW=R5Packedr192_owner002Projected2039.data.result 32 81 1009 := Owner002Products.1
def Owner002Mix := R5Packedr192_owner002RREF2039.data.L 32 32 1009
def Owner002PaperA := R5Packedr192_owner002RREF2039.data.result 32 81 1009
theorem Owner002Mixed : Owner002Mix*(Owner002Physical*radialW)=Owner002PaperA := Owner002Products.2
#print axioms Owner002Products
#print axioms Owner002Projected
#print axioms Owner002Mixed
end
end FACombo.R5.R5ActualR1922039


import R5ActualR192Owner0002039
import R5ActualR192Owner003PureRows2039
import R5Packedr192_owner003Projected2039
import R5Packedr192_owner003RREF2039
open Matrix
open RectangularH3.FBOriginalV24
namespace FACombo.R5.R5ActualR1922039
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨prime192⟩
def Owner003Selection : Fin 32↪Arm 13 21 := Owner000Selection
def Owner003Physical := ownerPhysicalUniform192 3 Owner000Sel Owner000Sel_ok
theorem Owner003Products : Owner003Physical*radialW=R5Packedr192_owner003Projected2039.data.result 32 81 1009 ∧
    R5Packedr192_owner003RREF2039.data.L 32 32 1009*(Owner003Physical*radialW)=R5Packedr192_owner003RREF2039.data.result 32 81 1009 := by
  apply ownerTwoProducts_uniform192 3 Owner000Sel Owner000Sel_ok R5Packedr192_owner003Projected2039.data R5Packedr192_owner003RREF2039.data
  · exact Owner003PureWidth
  · exact Owner003PureRead
  · rfl
  · rfl
  · exact R5Packedr192_owner003Projected2039.data_valid
  · exact R5Packedr192_owner003RREF2039.data_valid
theorem Owner003Projected : Owner003Physical*radialW=R5Packedr192_owner003Projected2039.data.result 32 81 1009 := Owner003Products.1
def Owner003Mix := R5Packedr192_owner003RREF2039.data.L 32 32 1009
def Owner003PaperA := R5Packedr192_owner003RREF2039.data.result 32 81 1009
theorem Owner003Mixed : Owner003Mix*(Owner003Physical*radialW)=Owner003PaperA := Owner003Products.2
#print axioms Owner003Products
#print axioms Owner003Projected
#print axioms Owner003Mixed
end
end FACombo.R5.R5ActualR1922039


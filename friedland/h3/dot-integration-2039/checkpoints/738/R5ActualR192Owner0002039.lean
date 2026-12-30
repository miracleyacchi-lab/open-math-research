import R5ActualR192OwnerUniform2039
import R5ActualR192Owner000PureChunkValid
import R5Packedr192_owner000Projected2039
import R5Packedr192_owner000RREF2039
open Matrix
open RectangularH3.FBOriginalV24
namespace FACombo.R5.R5ActualR1922039
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨prime192⟩
def Owner000Sel : IndexEmbeddingData2039 := ⟨Owner000SelForward,Owner000SelBackward⟩
theorem Owner000Sel_ok : Owner000Sel.valid 32 34 := ⟨Owner000SelBound,Owner000SelInverse⟩
def Owner000Selection : Fin 32↪Arm 13 21 := ownerSelectionUniform192 Owner000Sel Owner000Sel_ok
def Owner000Physical := ownerPhysicalUniform192 0 Owner000Sel Owner000Sel_ok
theorem Owner000LeftPack_eq : Owner000LeftPack=R5Packedr192_owner000Projected2039.data.left:=rfl
theorem Owner000Products : Owner000Physical*radialW=R5Packedr192_owner000Projected2039.data.result 32 81 1009 ∧
    R5Packedr192_owner000RREF2039.data.L 32 32 1009*(Owner000Physical*radialW)=R5Packedr192_owner000RREF2039.data.result 32 81 1009 := by
  apply ownerTwoProducts_uniform192 0 Owner000Sel Owner000Sel_ok R5Packedr192_owner000Projected2039.data R5Packedr192_owner000RREF2039.data
  · intro j
    rw [←Owner000LeftPack_eq]
    exact Owner000PureWidth j
  · intro j
    rw [←Owner000LeftPack_eq]
    exact Owner000PureRead j
  · rfl
  · rfl
  · exact R5Packedr192_owner000Projected2039.data_valid
  · exact R5Packedr192_owner000RREF2039.data_valid
theorem Owner000Projected : Owner000Physical*radialW=R5Packedr192_owner000Projected2039.data.result 32 81 1009 := Owner000Products.1
def Owner000Mix := R5Packedr192_owner000RREF2039.data.L 32 32 1009
def Owner000PaperA := R5Packedr192_owner000RREF2039.data.result 32 81 1009
theorem Owner000Mixed : Owner000Mix*(Owner000Physical*radialW)=Owner000PaperA := Owner000Products.2
#print axioms Owner000Projected
#print axioms Owner000Mixed
end
end FACombo.R5.R5ActualR1922039


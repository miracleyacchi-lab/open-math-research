import R5ActualR207Radial2039
import FAR5ActualArmTableDatR6MinBCMStageBlockRREFAssoc2039
import R5Packedr207_owner013Projected2039
import R5Packedr207_owner013DedicatedPaperA2039
open Matrix
open RectangularH3.FBOriginalV24
namespace FACombo.R5
namespace R5ActualR2072039
noncomputable section
local instance : Fact (Nat.Prime 1000003) := ⟨prime207⟩
def Owner013Sel : IndexEmbeddingData2039 := ⟨#[0,1,2,3,4,5,6,7,8,9,10,11,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32],#[0,1,2,3,4,5,6,7,8,9,10,11,0,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0]⟩
theorem Owner013Sel_ok : Owner013Sel.valid 32 34 := by decide +kernel
def Owner013Selection : Fin 32↪Arm 13 21 := (Owner013Sel.embedding 32 34 Owner013Sel_ok).trans (finSumFinEquiv.symm.toEmbedding)
def Owner013Physical:=selectedArmTable2039 radialChart (markData.active 13) Owner013Selection
theorem Owner013PhysicalRead : Owner013Physical=R5Packedr207_owner013Projected2039.data.L 32 132 1000003 := by
  apply actualZModMatrixRead2039
  · decide +kernel
  · decide +kernel
theorem Owner013WRead : radialW=R5Packedr207_owner013Projected2039.data.R 66 132 1000003 := by
  have he:Fpack=R5Packedr207_owner013Projected2039.data.right:=by decide +kernel
  unfold radialW PackedRectLiteral2039.R
  rw [he]
theorem Owner013Projected : Owner013Physical*radialW=R5Packedr207_owner013Projected2039.data.result 32 66 1000003 := by
  rw [Owner013PhysicalRead,Owner013WRead]
  exact R5Packedr207_owner013Projected2039.data_sound
def Owner013Mix := R5Packedr207_owner013DedicatedPaperA2039.data.L 32 32 1000003
def Owner013PaperA := R5Packedr207_owner013DedicatedPaperA2039.data.result 32 66 1000003
theorem Owner013MixRight : R5Packedr207_owner013DedicatedPaperA2039.data.R 66 32 1000003=R5Packedr207_owner013Projected2039.data.result 32 66 1000003 := by
  have he:R5Packedr207_owner013DedicatedPaperA2039.data.right=R5Packedr207_owner013Projected2039.data.rem:=by decide +kernel
  unfold PackedRectLiteral2039.R PackedRectLiteral2039.result
  rw [he]
theorem Owner013Mixed : Owner013Mix*(Owner013Physical*radialW)=Owner013PaperA := by
  rw [Owner013Projected,←Owner013MixRight]
  exact R5Packedr207_owner013DedicatedPaperA2039.data_sound
#print axioms Owner013Mixed
end
end R5ActualR2072039
end FACombo.R5


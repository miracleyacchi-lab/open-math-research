import R5ActualR207Radial2039
import FAR5ActualArmTableDatR6MinBCMStageBlockRREFAssoc2039
import R5Packedr207_owner001Projected2039
import R5Packedr207_owner001DedicatedPaperA2039
open Matrix
open RectangularH3.FBOriginalV24
namespace FACombo.R5
namespace R5ActualR2072039
noncomputable section
local instance : Fact (Nat.Prime 1000003) := ⟨prime207⟩
def Owner001Sel : IndexEmbeddingData2039 := ⟨#[0,1,2,3,4,5,6,7,8,9,10,11,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32],#[0,1,2,3,4,5,6,7,8,9,10,11,0,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0]⟩
theorem Owner001Sel_ok : Owner001Sel.valid 32 34 := by decide +kernel
def Owner001Selection : Fin 32↪Arm 13 21 := (Owner001Sel.embedding 32 34 Owner001Sel_ok).trans (finSumFinEquiv.symm.toEmbedding)
def Owner001Physical:=selectedArmTable2039 radialChart (markData.active 1) Owner001Selection
theorem Owner001PhysicalRead : Owner001Physical=R5Packedr207_owner001Projected2039.data.L 32 132 1000003 := by
  apply actualZModMatrixRead2039
  · decide +kernel
  · decide +kernel
theorem Owner001WRead : radialW=R5Packedr207_owner001Projected2039.data.R 66 132 1000003 := by
  have he:Fpack=R5Packedr207_owner001Projected2039.data.right:=by decide +kernel
  unfold radialW PackedRectLiteral2039.R
  rw [he]
theorem Owner001Projected : Owner001Physical*radialW=R5Packedr207_owner001Projected2039.data.result 32 66 1000003 := by
  rw [Owner001PhysicalRead,Owner001WRead]
  exact R5Packedr207_owner001Projected2039.data_sound
def Owner001Mix := R5Packedr207_owner001DedicatedPaperA2039.data.L 32 32 1000003
def Owner001PaperA := R5Packedr207_owner001DedicatedPaperA2039.data.result 32 66 1000003
theorem Owner001MixRight : R5Packedr207_owner001DedicatedPaperA2039.data.R 66 32 1000003=R5Packedr207_owner001Projected2039.data.result 32 66 1000003 := by
  have he:R5Packedr207_owner001DedicatedPaperA2039.data.right=R5Packedr207_owner001Projected2039.data.rem:=by decide +kernel
  unfold PackedRectLiteral2039.R PackedRectLiteral2039.result
  rw [he]
theorem Owner001Mixed : Owner001Mix*(Owner001Physical*radialW)=Owner001PaperA := by
  rw [Owner001Projected,←Owner001MixRight]
  exact R5Packedr207_owner001DedicatedPaperA2039.data_sound
#print axioms Owner001Mixed
end
end R5ActualR2072039
end FACombo.R5


import R5ActualR207Radial2039
import R5ActualR207Owner000PureValid2039
import FAR5ActualArmTableDatR6MinBCMStageBlockRREFAssoc2039
import FAR5ActualSelectedArmNatReadGenericV22039
import R5R207Owner000Bundle2039
open Matrix
open RectangularH3.FBOriginalV24
namespace FACombo.R5
namespace R5ActualR2072039
noncomputable section
local instance : Fact (Nat.Prime 1000003) := ⟨prime207⟩
def Owner000Sel : IndexEmbeddingData2039 := ⟨Owner000SelForward,Owner000SelBackward⟩
theorem Owner000Sel_ok : Owner000Sel.valid 32 34 := ⟨Owner000SelBound,Owner000SelInverse⟩
def Owner000Selection : Fin 32↪Arm 13 21 := (Owner000Sel.embedding 32 34 Owner000Sel_ok).trans ((finSumFinEquiv : (Fin 13 ⊕ Fin 21) ≃ Fin 34).symm.toEmbedding)
def Owner000Physical:=selectedArmTable2039 radialChart (markData.active 0) Owner000Selection
theorem Owner000Nat_eq :
    Owner000Physical=natRectMatrix 1000003 Owner000Nat := by
  let X : Nat→Nat:=fun i=>(Xrows[0]!)[i]!
  let Y : Nat→Nat:=fun j=>(Yrows[0]!)[j]!
  have selRead (i:Fin 32) : (finSumFinEquiv (Owner000Selection i)).val=Owner000SelForward[i.val]! := by
    let E : Fin 13⊕Fin 21≃Fin 34:=finSumFinEquiv
    change (E (E.symm (Owner000Sel.embedding 32 34 Owner000Sel_ok i))).val=(Owner000Sel.embedding 32 34 Owner000Sel_ok i).val
    exact congrArg (fun z : Fin 34 => z.val) (E.apply_symm_apply (Owner000Sel.embedding 32 34 Owner000Sel_ok i))
  exact active_selected_armNat_read2039 (p:=1000003) markData 0 X Y
    (fun _=>rfl) (fun _=>rfl) Owner000Selection
    (fun i=>Owner000SelForward[i.val]!)
    (fun j=>cellForward[j.val]!%13) (fun j=>cellForward[j.val]!/13)
    selRead (fun _=>rfl) (fun _=>rfl)

theorem Owner000LeftPack_eq : Owner000LeftPack=R5Packedr207_owner000Projected2039.data.left:=rfl

theorem Owner000PhysicalRead : Owner000Physical=R5Packedr207_owner000Projected2039.data.L 32 132 1000003 := by
  rw [Owner000Nat_eq]
  apply actualNatMatrixRead2039 (by decide)
  · intro i j
    exact Nat.mod_lt _ (by decide)
  · intro i
    rw [←Owner000LeftPack_eq]
    exact Owner000PureWidth i
  · intro i
    rw [←Owner000LeftPack_eq,←pureEncode_eq]
    exact Owner000PureRead i
theorem Owner000WRead : radialW=R5Packedr207_owner000Projected2039.data.R 66 132 1000003 := by
  have he:Fpack=R5Packedr207_owner000Projected2039.data.right:=rfl
  unfold radialW PackedRectLiteral2039.R
  rw [he]
theorem Owner000Projected : Owner000Physical*radialW=R5Packedr207_owner000Projected2039.data.result 32 66 1000003 := by
  rw [Owner000PhysicalRead,Owner000WRead]
  exact R5Packedr207_owner000Projected2039.data_sound
def Owner000Mix := R5Packedr207_owner000DedicatedPaperA2039.data.L 32 32 1000003
def Owner000PaperA := R5Packedr207_owner000DedicatedPaperA2039.data.result 32 66 1000003
theorem Owner000MixRight : R5Packedr207_owner000DedicatedPaperA2039.data.R 66 32 1000003=R5Packedr207_owner000Projected2039.data.result 32 66 1000003 := by
  have he:R5Packedr207_owner000DedicatedPaperA2039.data.right=R5Packedr207_owner000Projected2039.data.rem:=rfl
  unfold PackedRectLiteral2039.R PackedRectLiteral2039.result
  rw [he]
theorem Owner000Mixed : Owner000Mix*(Owner000Physical*radialW)=Owner000PaperA := by
  rw [Owner000Projected,←Owner000MixRight]
  exact R5Packedr207_owner000DedicatedPaperA2039.data_sound
#print axioms Owner000Mixed
end
end R5ActualR2072039
end FACombo.R5


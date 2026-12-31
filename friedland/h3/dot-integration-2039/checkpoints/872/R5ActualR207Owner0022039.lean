import R5ActualR207Owner0002039
import R5ActualR207Radial2039
import R5ActualR207Owner002PureValid2039
import FAR5ActualArmTableDatR6MinBCMStageBlockRREFAssoc2039
import FAR5ActualSelectedArmNatReadGenericV22039
import R5R207Owner002Bundle2039
open Matrix
open RectangularH3.FBOriginalV24
namespace FACombo.R5
namespace R5ActualR2072039
noncomputable section
local instance : Fact (Nat.Prime 1000003) := ⟨prime207⟩
def Owner002Selection : Fin 32↪Arm 13 21 := Owner000Selection
def Owner002Physical:=selectedArmTable2039 radialChart (markData.active 2) Owner002Selection
theorem Owner002Nat_eq :
    Owner002Physical=natRectMatrix 1000003 Owner002Nat := by
  let X : Nat→Nat:=fun i=>(Xrows[2]!)[i]!
  let Y : Nat→Nat:=fun j=>(Yrows[2]!)[j]!
  have selRead (i:Fin 32) : (finSumFinEquiv (Owner002Selection i)).val=Owner000SelForward[i.val]! := by
    let E : Fin 13⊕Fin 21≃Fin 34:=finSumFinEquiv
    change (E (E.symm (Owner000Sel.embedding 32 34 Owner000Sel_ok i))).val=(Owner000Sel.embedding 32 34 Owner000Sel_ok i).val
    exact congrArg (fun z : Fin 34 => z.val) (E.apply_symm_apply (Owner000Sel.embedding 32 34 Owner000Sel_ok i))
  exact active_selected_armNat_read2039 (p:=1000003) markData 2 X Y
    (fun _=>rfl) (fun _=>rfl) Owner002Selection
    (fun i=>Owner000SelForward[i.val]!)
    (fun j=>cellForward[j.val]!%13) (fun j=>cellForward[j.val]!/13)
    selRead (fun _=>rfl) (fun _=>rfl)

theorem Owner002LeftPack_eq : Owner002LeftPack=R5Packedr207_owner002Projected2039.data.left:=rfl

theorem Owner002PhysicalRead : Owner002Physical=R5Packedr207_owner002Projected2039.data.L 32 132 1000003 := by
  rw [Owner002Nat_eq]
  apply actualNatMatrixRead2039 (by decide)
  · intro i j
    exact Nat.mod_lt _ (by decide)
  · intro i
    rw [←Owner002LeftPack_eq]
    exact Owner002PureWidth i
  · intro i
    rw [←Owner002LeftPack_eq,←pureEncode_eq]
    exact Owner002PureRead i
theorem Owner002WRead : radialW=R5Packedr207_owner002Projected2039.data.R 66 132 1000003 := by
  have he:Fpack=R5Packedr207_owner002Projected2039.data.right:=rfl
  unfold radialW PackedRectLiteral2039.R
  rw [he]
theorem Owner002Projected : Owner002Physical*radialW=R5Packedr207_owner002Projected2039.data.result 32 66 1000003 := by
  rw [Owner002PhysicalRead,Owner002WRead]
  exact R5Packedr207_owner002Projected2039.data_sound
def Owner002Mix := R5Packedr207_owner002DedicatedPaperA2039.data.L 32 32 1000003
def Owner002PaperA := R5Packedr207_owner002DedicatedPaperA2039.data.result 32 66 1000003
theorem Owner002MixRight : R5Packedr207_owner002DedicatedPaperA2039.data.R 66 32 1000003=R5Packedr207_owner002Projected2039.data.result 32 66 1000003 := by
  have he:R5Packedr207_owner002DedicatedPaperA2039.data.right=R5Packedr207_owner002Projected2039.data.rem:=rfl
  unfold PackedRectLiteral2039.R PackedRectLiteral2039.result
  rw [he]
theorem Owner002Mixed : Owner002Mix*(Owner002Physical*radialW)=Owner002PaperA := by
  rw [Owner002Projected,←Owner002MixRight]
  exact R5Packedr207_owner002DedicatedPaperA2039.data_sound
#print axioms Owner002Mixed
end
end R5ActualR2072039
end FACombo.R5


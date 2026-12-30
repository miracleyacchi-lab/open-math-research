import R5ActualR207Owner0002039
import R5ActualR207Radial2039
import R5ActualR207Owner001PureValid2039
import FAR5ActualArmTableDatR6MinBCMStageBlockRREFAssoc2039
import FAR5ActualSelectedArmNatReadGenericV22039
import R5R207Owner001Bundle2039
open Matrix
open RectangularH3.FBOriginalV24
namespace FACombo.R5
namespace R5ActualR2072039
noncomputable section
local instance : Fact (Nat.Prime 1000003) := ⟨prime207⟩
def Owner001Selection : Fin 32↪Arm 13 21 := Owner000Selection
def Owner001Physical:=selectedArmTable2039 radialChart (markData.active 1) Owner001Selection
theorem Owner001Nat_eq :
    Owner001Physical=natRectMatrix 1000003 Owner001Nat := by
  let X : Nat→Nat:=fun i=>(Xrows[1]!)[i]!
  let Y : Nat→Nat:=fun j=>(Yrows[1]!)[j]!
  have selRead (i:Fin 32) : (finSumFinEquiv (Owner001Selection i)).val=Owner000SelForward[i.val]! := by
    let E : Fin 13⊕Fin 21≃Fin 34:=finSumFinEquiv
    change (E (E.symm (Owner000Sel.embedding 32 34 Owner000Sel_ok i))).val=(Owner000Sel.embedding 32 34 Owner000Sel_ok i).val
    exact congrArg (fun z : Fin 34 => z.val) (E.apply_symm_apply (Owner000Sel.embedding 32 34 Owner000Sel_ok i))
  exact active_selected_armNat_read2039 (p:=1000003) markData 1 X Y
    (fun _=>rfl) (fun _=>rfl) Owner001Selection
    (fun i=>Owner000SelForward[i.val]!)
    (fun j=>cellForward[j.val]!%13) (fun j=>cellForward[j.val]!/13)
    selRead (fun _=>rfl) (fun _=>rfl)

theorem Owner001LeftPack_eq : Owner001LeftPack=R5Packedr207_owner001Projected2039.data.left:=rfl

theorem Owner001PhysicalRead : Owner001Physical=R5Packedr207_owner001Projected2039.data.L 32 132 1000003 := by
  rw [Owner001Nat_eq]
  apply actualNatMatrixRead2039 (by decide)
  · intro i j
    exact Nat.mod_lt _ (by decide)
  · intro i
    rw [←Owner001LeftPack_eq]
    exact Owner001PureWidth i
  · intro i
    rw [←Owner001LeftPack_eq,←pureEncode_eq]
    exact Owner001PureRead i
theorem Owner001WRead : radialW=R5Packedr207_owner001Projected2039.data.R 66 132 1000003 := by
  have he:Fpack=R5Packedr207_owner001Projected2039.data.right:=rfl
  unfold radialW PackedRectLiteral2039.R
  rw [he]
theorem Owner001Projected : Owner001Physical*radialW=R5Packedr207_owner001Projected2039.data.result 32 66 1000003 := by
  rw [Owner001PhysicalRead,Owner001WRead]
  exact R5Packedr207_owner001Projected2039.data_sound
def Owner001Mix := R5Packedr207_owner001DedicatedPaperA2039.data.L 32 32 1000003
def Owner001PaperA := R5Packedr207_owner001DedicatedPaperA2039.data.result 32 66 1000003
theorem Owner001MixRight : R5Packedr207_owner001DedicatedPaperA2039.data.R 66 32 1000003=R5Packedr207_owner001Projected2039.data.result 32 66 1000003 := by
  have he:R5Packedr207_owner001DedicatedPaperA2039.data.right=R5Packedr207_owner001Projected2039.data.rem:=rfl
  unfold PackedRectLiteral2039.R PackedRectLiteral2039.result
  rw [he]
theorem Owner001Mixed : Owner001Mix*(Owner001Physical*radialW)=Owner001PaperA := by
  rw [Owner001Projected,←Owner001MixRight]
  exact R5Packedr207_owner001DedicatedPaperA2039.data_sound
#print axioms Owner001Mixed
end
end R5ActualR2072039
end FACombo.R5


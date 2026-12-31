import R5ActualR207Owner0002039
import R5ActualR207Radial2039
import R5ActualR207Owner003PureValid2039
import FAR5ActualArmTableDatR6MinBCMStageBlockRREFAssoc2039
import FAR5ActualSelectedArmNatReadGenericV22039
import R5R207Owner003Bundle2039
open Matrix
open RectangularH3.FBOriginalV24
namespace FACombo.R5
namespace R5ActualR2072039
noncomputable section
local instance : Fact (Nat.Prime 1000003) := ⟨prime207⟩
def Owner003Selection : Fin 32↪Arm 13 21 := Owner000Selection
def Owner003Physical:=selectedArmTable2039 radialChart (markData.active 3) Owner003Selection
theorem Owner003Nat_eq :
    Owner003Physical=natRectMatrix 1000003 Owner003Nat := by
  let X : Nat→Nat:=fun i=>(Xrows[3]!)[i]!
  let Y : Nat→Nat:=fun j=>(Yrows[3]!)[j]!
  have selRead (i:Fin 32) : (finSumFinEquiv (Owner003Selection i)).val=Owner000SelForward[i.val]! := by
    let E : Fin 13⊕Fin 21≃Fin 34:=finSumFinEquiv
    change (E (E.symm (Owner000Sel.embedding 32 34 Owner000Sel_ok i))).val=(Owner000Sel.embedding 32 34 Owner000Sel_ok i).val
    exact congrArg (fun z : Fin 34 => z.val) (E.apply_symm_apply (Owner000Sel.embedding 32 34 Owner000Sel_ok i))
  exact active_selected_armNat_read2039 (p:=1000003) markData 3 X Y
    (fun _=>rfl) (fun _=>rfl) Owner003Selection
    (fun i=>Owner000SelForward[i.val]!)
    (fun j=>cellForward[j.val]!%13) (fun j=>cellForward[j.val]!/13)
    selRead (fun _=>rfl) (fun _=>rfl)

theorem Owner003LeftPack_eq : Owner003LeftPack=R5Packedr207_owner003Projected2039.data.left:=rfl

theorem Owner003PhysicalRead : Owner003Physical=R5Packedr207_owner003Projected2039.data.L 32 132 1000003 := by
  rw [Owner003Nat_eq]
  apply actualNatMatrixRead2039 (by decide)
  · intro i j
    exact Nat.mod_lt _ (by decide)
  · intro i
    rw [←Owner003LeftPack_eq]
    exact Owner003PureWidth i
  · intro i
    rw [←Owner003LeftPack_eq,←pureEncode_eq]
    exact Owner003PureRead i
theorem Owner003WRead : radialW=R5Packedr207_owner003Projected2039.data.R 66 132 1000003 := by
  have he:Fpack=R5Packedr207_owner003Projected2039.data.right:=rfl
  unfold radialW PackedRectLiteral2039.R
  rw [he]
theorem Owner003Projected : Owner003Physical*radialW=R5Packedr207_owner003Projected2039.data.result 32 66 1000003 := by
  rw [Owner003PhysicalRead,Owner003WRead]
  exact R5Packedr207_owner003Projected2039.data_sound
def Owner003Mix := R5Packedr207_owner003DedicatedPaperA2039.data.L 32 32 1000003
def Owner003PaperA := R5Packedr207_owner003DedicatedPaperA2039.data.result 32 66 1000003
theorem Owner003MixRight : R5Packedr207_owner003DedicatedPaperA2039.data.R 66 32 1000003=R5Packedr207_owner003Projected2039.data.result 32 66 1000003 := by
  have he:R5Packedr207_owner003DedicatedPaperA2039.data.right=R5Packedr207_owner003Projected2039.data.rem:=rfl
  unfold PackedRectLiteral2039.R PackedRectLiteral2039.result
  rw [he]
theorem Owner003Mixed : Owner003Mix*(Owner003Physical*radialW)=Owner003PaperA := by
  rw [Owner003Projected,←Owner003MixRight]
  exact R5Packedr207_owner003DedicatedPaperA2039.data_sound
#print axioms Owner003Mixed
end
end R5ActualR2072039
end FACombo.R5


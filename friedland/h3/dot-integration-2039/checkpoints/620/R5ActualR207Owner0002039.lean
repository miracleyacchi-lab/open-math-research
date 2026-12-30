import R5ActualR207Radial2039
import R5ActualR207Owner000PureValid2039
import FAR5ActualArmTableDatR6MinBCMStageBlockRREFAssoc2039
import R5Packedr207_owner000Projected2039
import R5Packedr207_owner000DedicatedPaperA2039
open Matrix
open RectangularH3.FBOriginalV24
namespace FACombo.R5
namespace R5ActualR2072039
noncomputable section
local instance : Fact (Nat.Prime 1000003) := ⟨prime207⟩
def Owner000Sel : IndexEmbeddingData2039 := ⟨Owner000SelForward,Owner000SelBackward⟩
theorem Owner000Sel_ok : Owner000Sel.valid 32 34 := ⟨Owner000SelBound,Owner000SelInverse⟩
def Owner000Selection : Fin 32↪Arm 13 21 := (Owner000Sel.embedding 32 34 Owner000Sel_ok).trans (finSumFinEquiv.symm.toEmbedding)
def Owner000Physical:=selectedArmTable2039 radialChart (markData.active 0) Owner000Selection
theorem Owner000Nat_eq :
    Owner000Physical=natRectMatrix 1000003 Owner000Nat := by
  ext i j
  let c:=markData.cells (.inl j)
  have ha:c.2.val=cellForward[j.val]!%13:=rfl
  have hb:c.1.val=cellForward[j.val]!/13:=rfl
  let row:Fin 34:=Owner000Sel.embedding 32 34 Owner000Sel_ok i
  have hre : finSumFinEquiv (Owner000Selection i)=row :=
    finSumFinEquiv.apply_symm_apply row
  have hr : (finSumFinEquiv (Owner000Selection i)).val=Owner000SelForward[i.val]!:=
    congrArg Fin.val hre
  change armRows (castX (p:=1000003) markData.X) (castY (p:=1000003) markData.Y)
    (markData.active 0) (Owner000Selection i) c=((Owner000Nat i j:Nat):ZMod 1000003)
  cases h:Owner000Selection i with
  | inl u =>
    have hu:u.val=Owner000SelForward[i.val]!:=by rw [h] at hr;exact hr
    have hl:Owner000SelForward[i.val]!<13:=by rw [←hu];exact u.isLt
    change (if c.2=u then (markData.Y (markData.active 0) c.1:ZMod 1000003) else 0)=_
    by_cases e:c.2=u
    · have en:cellForward[j.val]!%13=Owner000SelForward[i.val]!:=by rw [←ha,←hu,e]
      rw [if_pos e,markData.activeY_read]
      simp [Owner000Nat,hl,en,ZMod.natCast_mod,markData,hb]
    · have en:cellForward[j.val]!%13≠Owner000SelForward[i.val]!:=by
        intro he
        apply e
        exact Fin.ext (ha.trans (he.trans hu.symm))
      rw [if_neg e]
      simp [Owner000Nat,hl,en]
  | inr v =>
    have hv:13+v.val=Owner000SelForward[i.val]!:=by rw [h] at hr;exact hr
    have hl:¬Owner000SelForward[i.val]!<13:=by omega
    have hsub:Owner000SelForward[i.val]!-13=v.val:=by omega
    change (if c.1=v then (markData.X (markData.active 0) c.2:ZMod 1000003) else 0)=_
    by_cases e:c.1=v
    · have en:cellForward[j.val]!/13=Owner000SelForward[i.val]!-13:=by rw [←hb,hsub,e]
      rw [if_pos e,markData.activeX_read]
      simp [Owner000Nat,hl,en,ZMod.natCast_mod,markData,ha]
    · have en:cellForward[j.val]!/13≠Owner000SelForward[i.val]!-13:=by
        intro he
        apply e
        exact Fin.ext (hb.trans (he.trans hsub))
      rw [if_neg e]
      simp [Owner000Nat,hl,en]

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

